# Michael, continuous selections

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics 63 (1956),
361–382, Theorem 3.2″. [Published paper](https://doi.org/10.2307/1969615).

The pinned [PaperLib selection module](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/ContinuousMap/ContinuousSelection.lean)
proves both the approximation lemma and the full selection theorem. It also
connects its predicate to Mathlib's `LowerHemicontinuous`. PaperLib has a
prescribed-selection version for compact domains in
[`MichaelSelection`](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/ContinuousMap/MichaelSelection.lean).

## 1. Extend a continuous selection prescribed on a closed subset

Use Mathlib's lower hemicontinuity predicate and the existing PaperLib
Banach-valued selection theorem. For a paracompact Hausdorff domain, a
closed subset, and a continuous selection on that subset, extend it to the
entire domain with agreement on the subset. Replace values on the closed
subset by prescribed singletons and prove lower hemicontinuity. Outside the
subset, use its open complement. Reuse a pinned result if it supplies the
same generality. The conclusion needs continuity, membership in every
original value, and equality to the prescribed map on the closed subset.

## 2. Continuous Selections I

The closed-subset extension in section 1 is available on the library
baseline. Compare the source's main selection and extension results,
including the equivalences in Theorem 3.2, against the pinned libraries.
Formalize complete remaining source results in one coherent contribution
and include the necessary implications and examples or applications from
the paper. Record which results are already available upstream, their
exact Lean statements, and which significant results the contribution
adds. Extend the approved related scope when upstream coverage leaves
less than 1,000 lines of necessary new Lean.
