# UW Commons

UW Commons is the [UW Math AI Lab](https://ai.math.uw.edu/)'s Lean 4 library for formalizing the mathematics developed at the University of Washington. Its scope spans research papers, books, lecture notes, and earlier UW formalization projects. The [UW mathematics bibliography](bibliography/) records the publications and other mathematical works in scope.

The [UWCommons/HuskyLib draft specification](SPECS.md) describes a proposed pilot in which students, mentors, and research agents work together on this library. [Try a local handoff](huskylib/README.md) to see how a second agent can pick up a task and a mentor can review the evidence. The [Discord moderator](huskylib/DISCORD.md) can take requests in a channel and bring the results back to the same conversation.

The [Stacks and Moduli demo and setup guide](huskylib/SIGNIN.md) shows how to try the board, register UW NetID sign-in and connect Codex or Claude.

## Build

Install [Lean with Elan](https://lean-lang.org/install/), clone the repository, then run these commands from its root.

```sh
export LAKE_CONFIG="$PWD/scripts/lake-cache.toml"
export LAKE_RESTORE_ARTIFACTS=true
scripts/cache.sh
lake build
```

Lake checks out the revisions in `lake-manifest.json` automatically. For one work, pass its Lean source paths to `scripts/cache.sh` and `lake build`. The cache script fetches Mathlib artifacts for the selected sources' imports and installs Tau Ceti and PaperLib cache mappings when available. For PaperLib revisions without a published index, the script tries a published ancestor. Lake reuses those artifacts only when their input hashes match. Lake builds missing artifacts from source. Lean Pool compiles the modules actually imported.

The direct dependencies are [Mathlib](https://github.com/leanprover-community/mathlib4), [Tau Ceti](https://github.com/TauCetiProject/TauCeti), [Lean Pool](https://github.com/LeanPool/lean-pool), and Google DeepMind's [PaperLib](https://github.com/google-deepmind/formal-papers) (the `FormalPapers` Lake package). All four are pinned on Lean 4.36.0.

## Contribute a work

See the [ordered roadmaps](roadmaps/) for formalization targets and [review criteria](REVIEWING.md) for how contributions are evaluated. The [Lean API documentation](https://uw-math-ai.github.io/uw-commons/) is generated from the library on `main`.

Put each work in its own directory under `UWCommons/`, for example `UWCommons/AuthorShortTitle/`. Cite the original source and identify the theorem, section, or page formalized. Use an arXiv ID, DOI, or stable source link where available. Record attribution and applicable licenses when porting existing code.

Import individual modules. Lake discovers modules under `UWCommons/` automatically, so leave `UWCommons.lean` free of re-exports. New files should start with `module`, and proofs should compile without `sorry`. PaperLib also contains statements backed by explicitly tagged axioms. Check `#print axioms` for results claimed as complete, especially when they rely on PaperLib.

## CI and cache

Pull requests, merge groups, and pushes to `main` run the same Lean checks. CI assigns every tracked module to a shard and builds its imports. Each work stays on the same shard at a given shard count. Shard 0 also checks real imports from all four dependencies. The **Build project** check reflects the result of every shard. Pull requests targeting `main` enter the squash merge queue after this check passes.

The workflow starts with one shard and adds shards as the library grows. Maintainers can set the `UW_COMMONS_CI_SHARDS` repository variable to an integer from 1 to 32. Superseded runs for an individual pull request are canceled. Successful builds on `main` populate the shared GitHub Actions caches for toolchains, dependency checkouts, and compiled artifacts. PRs and merge groups restore the caches and Lake revalidates build traces against their inputs.

Update `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` together when bumping upstream pins. Check that every dependency still builds under the same toolchain. Run `lake build DependencySmoke` to check the direct imports locally.
