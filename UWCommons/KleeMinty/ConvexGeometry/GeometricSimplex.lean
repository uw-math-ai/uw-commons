module

public import UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation
public import UWCommons.KleeMinty.ConvexGeometry.SimplexPath
import Mathlib.Data.Fintype.Powerset
import UWCommons.KleeMinty.ConvexGeometry.AffineInequalities

/-!
# Simplex paths with affine facet presentations

Active facet coordinates bound the number of visits. A strict simplex path
is Hamiltonian when it visits the vertices of a convex hull presentation.
-/

public section

open Set

namespace UWCommons.ConvexGeometry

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

/-- With one variable per facet, the quotient-based pivot rule in §7, pp. 171–172,
is exactly the comparison of the entering coefficients in the nonbasic expansion.
Use `(· ≤ ·)` for the simplex rule and `(· < ·)` for the unambiguous rule. -/
theorem SimplexPresentation.isSimplexStepWith_iff_coefficients [Fintype ι]
    (hP : SimplexPresentation P facetVar) {x z : E}
    (compare : K → K → Prop) {γ : {u : ι // facetVar u x = 0} → K}
    (hγ : ∀ p, objective p = objective x + ∑ u, γ u * facetVar u.val p) :
    IsSimplexStepWith compare P objective facetVar x z ↔
      ∃ s : {u : ι // facetVar u x = 0}, SegmentAdjacent K P x z ∧ 0 < facetVar s.val z ∧
        0 < γ s ∧ ∀ y, SegmentAdjacent K P x y → y ≠ z →
          ∀ u : {u : ι // facetVar u x = 0}, 0 < facetVar u.val y → compare (γ u) (γ s) := by
  have hcoeff {y : E} (hy : SegmentAdjacent K P x y)
      (u : {u : ι // facetVar u x = 0}) (hu : 0 < facetVar u.val y) :
      γ u = (objective y - objective x) / facetVar u.val y :=
    hP.nonbasicObjective_coeff_of_adjacent hy objective hγ u.property hu
  constructor
  · rintro ⟨_, s, hs, hz, hspos, hgain, hmax⟩
    refine ⟨⟨s, hs⟩, hz, hspos, (hcoeff hz ⟨s, hs⟩ hspos).symm ▸ hgain, ?_⟩
    intro y hy hne u hu
    rw [hcoeff hy u hu, hcoeff hz ⟨s, hs⟩ hspos]
    exact hmax y hy hne u.val ⟨u.property, hu⟩
  · rintro ⟨s, hz, hspos, hgain, hmax⟩
    refine ⟨fun _ hy => hP.existsUnique_enteringVariable hy, s.val, s.property, hz, hspos, ?_, ?_⟩
    · change 0 < (objective z - objective x) / facetVar s.val z
      rwa [← hcoeff hz s hspos]
    · intro y hy hne u hu
      change compare ((objective y - objective x) / facetVar u y)
        ((objective z - objective x) / facetVar s.val z)
      rw [← hcoeff hy ⟨u, hu.1⟩ hu.2, ← hcoeff hz s hspos]
      exact hmax y hy hne ⟨u, hu.1⟩ hu.2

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

/-- Every extreme point belongs to the trajectory, since the visited points
generate the polytope and are themselves extreme. -/
theorem HamiltonianSimplexPath.visits (h : HamiltonianSimplexPath P objective facetVar path) :
    range path = P.extremePoints K := by
  refine Subset.antisymm (range_subset_iff.mpr h.vertices) ?_
  rw [h.polytope]
  exact extremePoints_convexHull_subset

end PresentedPaths

end UWCommons.ConvexGeometry
