# UW Commons roadmaps

The [formalization progress tracker](https://github.com/uw-math-ai/uw-commons/issues/656)
shows PRs, Lean CI, review results, and submission size. GitHub Actions refreshes
the issue daily at 16:23 UTC. Update `progress.toml` when assigning a new public
roadmap scope.

Each roadmap names a UW-linked source, the result to formalize, the milestones
that lead to it, and the evidence that completes each milestone. Maintainers
set the scope and approve changes to roadmaps and the review rubric. Automated contributors use intermediate milestones as
private checkpoints within a complete contribution. A PR must add at
least 1,000 Lean code lines and prove a complete significant theorem.
Plan for one or more complete papers per PR and an average of 50,000
added Lean code lines. Link the roadmap and include the source mapping,
prior art, proof commands, and attribution.

| Priority | Work | Current scope |
| --- | --- | --- |
| 1 | [Klee and Minty, simplex worst case](KleeMinty.md) | Normalized worst-case theorem, including the cube geometry and simplex correspondence |
| 2 | [Michael, continuous selections](MichaelSelections.md) | Remaining major results of *Continuous Selections I* |
| 3 | [Rockafellar, cyclic monotonicity](RockafellarCyclicMonotonicity.md) | Complete Banach-space subdifferential characterization |

Use Mathlib, Tau Ceti, Lean Pool, and PaperLib when they already provide a
result or prerequisite. Credit upstream coverage and group related, substantive results when a paper is largely covered upstream.
