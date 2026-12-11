# Working in UW Commons

- Use a branch or worktree for each assignment. Check existing issues and pull requests for the source or theorem before starting, and link any tracked assignment in the PR.
- Keep a contribution scoped to one paper, book section, or other coherent work under `UWCommons/<Work>/`. Cite the source and the exact result. Preserve attribution and licensing when importing existing work.
- Leave the root `UWCommons.lean` free of imports. Import the upstream modules needed for the proof. New Lean files start with `module`.
- Keep proofs free of `sorry`. If an upstream result uses an axiom beyond Lean's standard axioms, surface it with `#print axioms` in the PR before claiming the result is complete.
- Check your modules with `lake build path/to/File.lean`. First-run cache commands are in the README. CI checks every module, including downstream importers.
- Keep dependency and CI changes in separate PRs from mathematical contributions so changes to the shared baseline are easy to review.
- Use [roadmaps](roadmaps/) to choose and scope formalization targets. Follow the [review criteria](REVIEWING.md) and report which milestones the PR completes.
