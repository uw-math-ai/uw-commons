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
if ! roots=$(lake env lean --run scripts/MathlibImports.lean "$@"); then
  printf '%s\n' "$roots" >&2
  exit 1
fi
if [[ -n $roots ]]; then
  mapfile -t modules <<< "$roots"
  lake exe mathlib/cache get "${modules[@]}" ||
    printf '%s\n' 'Mathlib cache fetch failed. Lake will build any missing artifacts from source.' >&2
fi

# Download only the index here. Lake fetches artifacts on demand for unchanged
# input hashes and falls back to building when the revision or artifact is absent.
while read -r package service repo; do
  if ! lake cache get --mappings-only --max-revs=1 \
    --package="$package" --service="$service" --repo="$repo"; then
    printf 'No remote cache available for %s. Lake will use local artifacts or build from source.\n' "$package" >&2
  fi
done <<'PACKAGES'
TauCeti tauceti TauCetiProject/TauCeti
FormalPapers paperlib google-deepmind/formal-papers
PACKAGES
