module

public import UWCommons.KleeMinty.ConvexGeometry.SimplexPath
public import Mathlib.SetTheory.Cardinal.Finite
import UWCommons.KleeMinty.ConvexGeometry.AffineInequalities
import Mathlib.Data.Fintype.Powerset

/-! # Bounds on simplex paths in regions defined by affine inequalities -/

public section

namespace UWCommons.ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E] [Finite ι]
variable {length : ℕ} {P : Set E} {objective : E →ᵃ[K] K}
variable {facetVar : ι → E →ᵃ[K] K} {path : Fin (length + 1) → E}
variable {compare : K → K → Prop}

/-- A simplex path cannot repeat the same set of vanishing variables. -/
theorem SimplexPathWith.injective_vanishingSets
    (h : SimplexPathWith compare P objective facetVar path)
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    Function.Injective (fun i : Fin (length + 1) => {u | facetVar u (path i) = 0}) := by
  intro i j hij
  exact h.increasing.injective (congrArg objective
    (injOn_vanishingSets hP (h.vertices i) (h.vertices j) hij))

/-- The number of vertices visited is at most the number of subsets of the
inequality labels. -/
theorem SimplexPathWith.length_succ_le_two_pow
    (h : SimplexPathWith compare P objective facetVar path)
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    length + 1 ≤ 2 ^ Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  simpa only [Fintype.card_fin, Fintype.card_set, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_injective _ (h.injective_vanishingSets hP)

end UWCommons.ConvexGeometry
