module

public import UWCommons.KleeMinty.ConvexGeometry.GeometricSimplex

/-! # Hamiltonian simplex paths

The reflected and normalized dictionary paths use the same certificate for
unambiguous simplex pivots visiting every vertex of a presented polytope.
-/

public section

open Set

namespace UWCommons.ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite ι]

/-- A Hamiltonian path of unambiguous simplex pivots on a full-dimensional
simple polytope. Each step has a positive nonbasic gradient strictly greater
than the gradient to every other neighbor, using the given facet variables. -/
structure HamiltonianSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop extends
    toGeometricSimplexPath : GeometricSimplexPath P objective facetVar path,
    SimplexPresentation P facetVar where
  polytope : P = convexHull K (range path)

/-- The visited points generate the polytope and are themselves extreme. -/
theorem HamiltonianSimplexPath.visits {length : ℕ} {P : Set E} {objective : E →ᵃ[K] K}
    {facetVar : ι → E →ᵃ[K] K} {path : Fin (length + 1) → E}
    (h : HamiltonianSimplexPath P objective facetVar path) : range path = P.extremePoints K := by
  refine Subset.antisymm (range_subset_iff.mpr h.vertices) ?_
  rw [h.polytope]
  exact extremePoints_convexHull_subset

end UWCommons.ConvexGeometry
