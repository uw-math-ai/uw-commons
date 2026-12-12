module

public import UWCommons.KleeMinty.SimplexPresentation
public import UWCommons.KleeMinty.SimplexPath
import Mathlib.Data.Fintype.Powerset

/-!
# Simplex paths with affine facet presentations

Active facet coordinates bound the number of visits. A strict simplex path
is Hamiltonian when it visits the vertices of a convex hull presentation.
-/

public section

open Set UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {length : ℕ} {P : Set E} {objective : E →ᵃ[K] K}
variable {facetVar : ι → E →ᵃ[K] K} {path : Fin (length + 1) → E}

/-- A simplex path cannot repeat the same set of vanishing variables. -/
theorem SimplexPath.injective_vanishingSets [Finite ι]
    (h : SimplexPath P objective facetVar path) (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    Function.Injective (fun i : Fin (length + 1) => {u | facetVar u (path i) = 0}) := by
  intro i j hij
  apply Function.Injective.of_comp h.increasing.injective
  symm
  apply eq_of_extreme_of_vanishing_subset hP (h.vertices i) (h.vertices j).1
  intro u hu
  change {u | facetVar u (path i) = 0} = {u | facetVar u (path j) = 0} at hij
  change u ∈ {u | facetVar u (path i) = 0} at hu
  change u ∈ {u | facetVar u (path j) = 0}
  rwa [← hij]

/-- A simplex path in a region with `m` affine inequalities visits at most
`2 ^ m` vertices, since their vanishing-inequality sets are distinct. -/
theorem SimplexPath.length_succ_le_two_pow
    {m : ℕ} {facetVar : Fin m → E →ᵃ[K] K}
    (h : SimplexPath P objective facetVar path) (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    length + 1 ≤ 2 ^ m := by
  classical
  simpa only [Fintype.card_fin, Fintype.card_set] using
    Fintype.card_le_of_injective _ (h.injective_vanishingSets hP)

section PresentedPaths

variable [Module.Finite K E] [Finite ι]

/-- A simplex path visits at most as many points as there are subsets of
facet labels of size equal to the ambient dimension. -/
theorem SimplexPath.length_succ_le_choose
    (h : SimplexPath P objective facetVar path) (hP : SimplexPresentation P facetVar) :
    length + 1 ≤ (Nat.card ι).choose (Module.finrank K E) := by
  obtain ⟨hfinite, hcard⟩ := hP.finite_extremePoints_and_ncard_le_choose
  exact (h.length_lt_ncard hfinite).trans_le hcard

/-- A Hamiltonian path of unambiguous simplex pivots on a full-dimensional
simple polytope. Each step has a positive nonbasic gradient strictly greater
than the gradient to every other neighbor, using the given facet variables. -/
structure HamiltonianSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop extends
    GeometricSimplexPath P objective facetVar path, SimplexPresentation P facetVar where
  polytope : P = convexHull K (range path)

/-- The strict maximum gradient certifies a unique entering choice at every step. -/
theorem HamiltonianSimplexPath.strict_step (h : HamiltonianSimplexPath P objective facetVar path)
    (i : Fin length) : IsStrictSimplexStep P objective facetVar (path i.castSucc) (path i.succ) :=
  h.step i

/-- Every extreme point belongs to the trajectory, since the visited points
generate the polytope and are themselves extreme. -/
theorem HamiltonianSimplexPath.visits (h : HamiltonianSimplexPath P objective facetVar path) :
    range path = P.extremePoints K := by
  refine Subset.antisymm (range_subset_iff.mpr h.vertices) ?_
  rw [h.polytope]
  exact extremePoints_convexHull_subset

end PresentedPaths

end UWCommons.KleeMinty
