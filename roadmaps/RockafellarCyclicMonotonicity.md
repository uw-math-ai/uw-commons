# Rockafellar, cyclic monotonicity

R. Tyrrell Rockafellar, *Characterization of the Subdifferentials of Convex
Functions*, Pacific Journal of Mathematics 17 (1966), 497–510, Theorem 1.
[Author's copy](https://sites.math.washington.edu/~rtr/papers/rtr010-CharSubdiffConvexFn.pdf).
The result leads to the treatment in his later UW work on convex analysis.

The pinned [Tau Ceti pairing-cost bridge](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/MeasureTheory/OptimalTransport/CTransform/Rockafellar.lean)
provides the abstract bilinear-pairing result. The pinned
[PaperLib Hilbert-space treatment](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Optimization/MonotoneOperator/MaximalCyclicMonotone.lean)
uses the inner product and covers maximality and uniqueness.

## 1. Real normed space and its continuous dual

Specialize Tau Ceti's existing result to the evaluation pairing of a real
normed space with its continuous dual. Relate the source's finite-cycle
inequality to the cost convention, show that the extended-real potential
is proper, convex and lower semicontinuous, and identify the subgradient
inequality with the one in the paper. State the characterization of a
relation contained in a subdifferential. Treat the empty relation explicitly
where a construction starts from a point in the graph. The Banach-space
maximality characterization is a later milestone.

## 2. Complete the subdifferential characterization

The containment result in section 1 is available on the library baseline.
Bundle the complete characterization of maximal cyclically monotone
relations on a real Banach space and its continuous dual with the
maximal-monotonicity result and the uniqueness of the potential up to an
additive constant. Compare statements and assumptions against the paper's
numbered theorems and map them to public Lean declarations. Reuse the
existing pairing theorem and Mathlib convex-analysis infrastructure.
