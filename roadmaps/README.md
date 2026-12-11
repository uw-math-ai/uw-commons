# UW Commons roadmaps

Each roadmap names a UW-linked source, the result to formalize, the milestones
that lead to it, and the evidence that completes each milestone. Maintainers
set the scope and approve changes to roadmaps and the review rubric. Automated
contributors implement approved milestones one at a time. The implementation
PR links to its milestone and records prior art, source correspondence, the
build command, and any imported code or attribution.

| Priority | Work | Next milestone |
| --- | --- | --- |
| 1 | [Klee and Minty, simplex worst case](KleeMinty.md) | Construct the feasible endpoint points and prove distinctness in every dimension |
| 2 | [Michael, continuous selections](MichaelSelections.md) | Extend a selection prescribed on a closed subset |
| 3 | [Rockafellar, cyclic monotonicity](RockafellarCyclicMonotonicity.md) | Specialize the existing pairing theorem to a real normed space and its continuous dual |

Use Mathlib, Tau Ceti, Lean Pool, and PaperLib when they already provide a
result or prerequisite. A focused adapter is sufficient when a target already
exists upstream. A roadmap may defer a result until its dependencies land.
