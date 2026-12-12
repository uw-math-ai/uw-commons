module

public import UWCommons.KleeMinty.Faces
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-!
# Scaled facet variables of the deformed cube

Each coordinate has two affine slacks. Scaling them by a positive weight
preserves the feasible region and its facets, while changing the denominator
used to compare simplex gradients.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

/-- Index the lower bounds first, then the upper bounds. -/
def facetIndex (n : ℕ) : (Fin n × Bool) ≃ Fin (n + n) :=
  (Equiv.prodComm (Fin n) Bool).trans ((Equiv.boolProdEquivSum (Fin n)).trans finSumFinEquiv)

@[simp] theorem facetIndex_false (i : Fin n) : facetIndex n (i, false) = Fin.castAdd n i := by unfold facetIndex; rfl

@[simp] theorem facetIndex_true (i : Fin n) : facetIndex n (i, true) = Fin.natAdd n i := by unfold facetIndex; rfl

/-- The affine facet slack in the units specified by the weight of its coordinate. -/
def scaledFacetVariable (ε : K) (w : Fin n → K) (u : Fin (n + n)) : (Fin n → K) →ᵃ[K] K :=
  let j := (facetIndex n).symm u
  w j.1 • constraintSlack ε j

theorem scaledFacetVariable_apply (w : Fin n → K) (j : Fin n × Bool) (x : Fin n → K) :
    scaledFacetVariable ε w (facetIndex n j) x = w j.1 * constraintSlack ε j x := by
  simp only [scaledFacetVariable, Equiv.symm_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem scaledFacetVariable_lower (w : Fin n → K) (i : Fin n) (x : Fin n → K) :
    scaledFacetVariable ε w (facetIndex n (i, false)) x = w i * (x i - lowerBound ε i x) := by
  rw [scaledFacetVariable_apply]
  simp

@[simp] theorem scaledFacetVariable_upper (w : Fin n → K) (i : Fin n) (x : Fin n → K) :
    scaledFacetVariable ε w (facetIndex n (i, true)) x = w i * (1 - lowerBound ε i x - x i) := by
  rw [scaledFacetVariable_apply]
  congr 1
  simp only [constraintSlack_apply, constraintNormal_true_apply, ite_true]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The bounds present the cube by nonnegativity in the scaled facet coordinates. -/
theorem forall_scaledFacetVariable_nonneg_iff (hw : ∀ i, 0 < w i) (x : Fin n → K) :
    (∀ u, 0 ≤ scaledFacetVariable ε w u x) ↔ x ∈ feasibleSet ε n := by
  rw [mem_feasibleSet, feasible_iff_bounds]
  refine ⟨fun h i => ⟨?_, ?_⟩, fun h u => ?_⟩
  · have hlo := h (facetIndex n (i, false))
    rw [scaledFacetVariable_lower] at hlo
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hlo (hw i))
  · have hhi := h (facetIndex n (i, true))
    rw [scaledFacetVariable_upper] at hhi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hhi (hw i))
  · obtain ⟨⟨i, b⟩, rfl⟩ := (facetIndex n).surjective u
    cases b
    · rw [scaledFacetVariable_lower]
      exact mul_nonneg (hw i).le (sub_nonneg.mpr (h i).1)
    · rw [scaledFacetVariable_upper]
      exact mul_nonneg (hw i).le (sub_nonneg.mpr (h i).2)

theorem scaledFacetVariable_eq_zero_iff (hw : ∀ i, 0 < w i) (x : Fin n → K) (i : Fin n) (b : Bool) :
    scaledFacetVariable ε w (facetIndex n (i, b)) x = 0 ↔
      x i = if b then 1 - lowerBound ε i x else lowerBound ε i x := by
  cases b
  · rw [scaledFacetVariable_lower]
    simp [(hw i).ne', sub_eq_zero]
  · rw [scaledFacetVariable_upper]
    simp only [mul_eq_zero, (hw i).ne', false_or, sub_eq_zero, ite_true]
    exact eq_comm

/-- The scaled variable vanishes at an endpoint vertex precisely on its chosen bound. -/
theorem scaledFacetVariable_endpointPoint_eq_zero_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    scaledFacetVariable ε w (facetIndex n (i, b)) (endpointPointOver ε a) = 0 ↔ a i = b := by
  rw [scaledFacetVariable_eq_zero_iff hw, ← mem_activeSet_iff_bound]
  exact tight_endpointPoint_iff hε₀ hε a i b

/-- Intersecting the zero set of a scaled variable with the cube gives its bound face. -/
theorem scaledFacetVariable_zero_face (hw : ∀ i, 0 < w i) (j : Fin n × Bool) :
    {x ∈ feasibleSet ε n | scaledFacetVariable ε w (facetIndex n j) x = 0} = singleBoundFace ε j := by
  rcases j with ⟨i, b⟩
  ext x
  rw [mem_ofPred_eq, mem_singleBoundFace_iff, scaledFacetVariable_eq_zero_iff hw]

/-- Every geometric facet is the zero set on the cube of exactly one scaled variable. -/
theorem isFacet_iff_existsUnique_scaledFacetVariable (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) {F : Set (Fin n → K)} :
    IsFacet ε F ↔ ∃! u, F = {x ∈ feasibleSet ε n | scaledFacetVariable ε w u x = 0} := by
  rw [isFacet_iff_singleBoundFace hε₀ hε]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨facetIndex n j, (scaledFacetVariable_zero_face hw j).symm, ?_⟩
    intro u hu
    obtain ⟨k, rfl⟩ := (facetIndex n).surjective u
    rw [scaledFacetVariable_zero_face hw k] at hu
    exact congrArg (facetIndex n) (singleBoundFace_injective hε₀ hε hu.symm)
  · rintro ⟨u, hF, _⟩
    obtain ⟨j, rfl⟩ := (facetIndex n).surjective u
    exact ⟨j, hF.trans (scaledFacetVariable_zero_face hw j)⟩

end UWCommons.KleeMinty.DeformedCube
