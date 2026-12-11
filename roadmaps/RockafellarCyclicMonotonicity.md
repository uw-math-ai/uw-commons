# Rockafellar, cyclic monotonicity

R. Tyrrell Rockafellar, *Characterization of the Subdifferentials of Convex
Functions*, Pacific Journal of Mathematics 17 (1966), 497–510, Theorem 1.
[Author's copy](https://sites.math.washington.edu/~rtr/papers/rtr010-CharSubdiffConvexFn.pdf).
The result leads to the treatment in his later UW work on convex analysis.

Match existing ordered extended real, subgradient and dual-space APIs.
Compare with Tau Ceti's Convex Analysis and Duality roadmap and check what
has landed at the pinned revisions. For the first implementation, formalize
the finite-cycle telescoping argument for the graph of a subdifferential
where the subgradient inequality holds. Then build the converse using the
supremum of finite path sums, checking properness and the extension
inequality. State explicitly which version of the subgradient and topology
the formal result covers.
