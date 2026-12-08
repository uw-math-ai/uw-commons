#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

export LAKE_CONFIG="$PWD/scripts/lake-cache.toml"
export LAKE_RESTORE_ARTIFACTS=true

if (( $# == 0 )); then
  set -- UWCommons.lean
  if [[ -d UWCommons ]]; then
    mapfile -d '' -t sources < <(find UWCommons -type f -name '*.lean' -print0)
    set -- "$@" "${sources[@]}"
  fi
fi

lake build mathlib/cache
if ! roots=$(lake env lean --run scripts/CacheImports.lean "$@"); then
  printf '%s\n' "$roots" >&2
  exit 1
fi
mathlib_modules=()
needs_tauceti=false
needs_paperlib=false
while IFS= read -r name; do
  case "$name" in
    TauCeti) needs_tauceti=true ;;
    PaperLib) needs_paperlib=true ;;
    '') ;;
    *) mathlib_modules+=("$name") ;;
  esac
done <<< "$roots"

if (( ${#mathlib_modules[@]} > 0 )) &&
  ! lake build --no-build "${mathlib_modules[@]/#/+}"; then
  lake exe mathlib/cache get "${mathlib_modules[@]}" ||
    printf '%s\n' 'Mathlib cache fetch failed. Lake will build any missing artifacts from source.' >&2
fi

# Download only the index here. Lake fetches artifacts on demand for unchanged
# input hashes and falls back to building when the revision or artifact is absent.
fetch_index() {
  local package=$1 service=$2 repo=$3
  shift 3
  lake cache get --mappings-only --max-revs=1 \
    --package="$package" --service="$service" --repo="$repo" "$@"
}

if "$needs_tauceti" && ! fetch_index TauCeti tauceti TauCetiProject/TauCeti; then
  printf '%s\n' 'Tau Ceti cache unavailable. Lake will build missing artifacts from source.' >&2
fi

# Google publishes indexes at selected revisions. Reuse the published ancestor
# only when it belongs to the pinned checkout; Lake still checks every input hash.
paperlib_repo=google-deepmind/formal-papers
paperlib_cached_ancestor=91adefe6461210c45db016e24d90cbff62062886
if "$needs_paperlib" && ! fetch_index FormalPapers paperlib "$paperlib_repo" &&
  ! (git -C .lake/packages/FormalPapers merge-base --is-ancestor "$paperlib_cached_ancestor" HEAD &&
     fetch_index FormalPapers paperlib "$paperlib_repo" --rev="$paperlib_cached_ancestor"); then
  printf '%s\n' 'PaperLib cache unavailable. Lake will build missing artifacts from source.' >&2
fi
