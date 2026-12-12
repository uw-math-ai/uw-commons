module

public import UWCommons.KleeMinty.EndpointGeometry
public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.FacetIndex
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

theorem scaledFacetVariable_eq_zero_iff (x : Fin n → K) (i : Fin n) (b : Bool) (hw : w i ≠ 0) :
    scaledFacetVariable ε w (facetIndex n (i, b)) x = 0 ↔
      x i = if b then 1 - lowerBound ε i x else lowerBound ε i x := by
  cases b
  · rw [scaledFacetVariable_lower]
    simp [hw, sub_eq_zero]
  · rw [scaledFacetVariable_upper]
    simp only [mul_eq_zero, hw, false_or, sub_eq_zero, ite_true]
    exact eq_comm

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

/-- The facet variable released by a choice flip evaluates at the new vertex
to the interval width times the weight of that coordinate. -/
theorem scaledFacetVariable_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) :
    scaledFacetVariable ε w (facetIndex n (i, a i)) (endpointPointOver ε (Function.update a i (!a i))) =
      w i * |endpointPointOver ε (Function.update a i (!a i)) i - endpointPointOver ε a i| := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε (Function.update a i (!a i))
  have hbound : lowerBound ε i y = lowerBound ε i x := lowerBound_endpointPoint_update a i (!a i)
  have hx : x i = if a i then 1 - lowerBound ε i x else lowerBound ε i x :=
    endpointPoint_eq_bound a i
  have hy : y i = if Function.update a i (!a i) i then 1 - lowerBound ε i y else lowerBound ε i y :=
    endpointPoint_eq_bound (Function.update a i (!a i)) i
  have hwidth := lowerBound_lt_upperBound hε₀ hε (endpointPoint_feasible_of_lt_half hε₀ hε a) i
  change scaledFacetVariable ε w (facetIndex n (i, a i)) y = w i * |y i - x i|
  rw [Function.update_self, hbound] at hy
  cases h : a i
  · simp only [h, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hx hy
    rw [scaledFacetVariable_lower, hbound, ← hx, abs_of_pos (sub_pos.mpr (by
      rw [hx, hy]
      exact hwidth))]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hx hy
    rw [scaledFacetVariable_upper, hbound, ← hx, abs_sub_comm, abs_of_pos (sub_pos.mpr (by
      rw [hx, hy]
      exact hwidth))]

/-- The scaled variable vanishes at an endpoint vertex precisely on its chosen bound. -/
theorem scaledFacetVariable_endpointPoint_eq_zero_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) (b : Bool) (hw : w i ≠ 0) :
    scaledFacetVariable ε w (facetIndex n (i, b)) (endpointPointOver ε a) = 0 ↔ a i = b := by
  rw [scaledFacetVariable_eq_zero_iff _ _ _ hw, ← mem_activeSet_iff_bound]
  exact tight_endpointPoint_iff hε₀ hε a i b

private theorem scaledFacetVariable_flipChoice_pos (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin n → Bool) (i : Fin n) :
    0 < scaledFacetVariable ε w (facetIndex n (i, a i)) (endpointPointOver ε (Function.update a i (!a i))) := by
  let y := endpointPointOver ε (Function.update a i (!a i))
  have hnonneg := (forall_scaledFacetVariable_nonneg_iff hw y).mpr
    (endpointPoint_feasible_of_lt_half hε₀ hε (Function.update a i (!a i))) (facetIndex n (i, a i))
  refine hnonneg.lt_of_ne fun h => ?_
  have := (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε (Function.update a i (!a i)) i (a i) (hw i).ne').mp h.symm
  exact Bool.not_ne_self (a i) (by simpa only [Function.update_self] using this)

/-- Flipping choice `i` makes just one previously zero facet variable positive,
the one belonging to the bound selected at `i` before the flip. -/
theorem scaledFacetVariable_entering_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin n → Bool) (i : Fin n) (u : Fin (n + n)) :
    (scaledFacetVariable ε w u (endpointPointOver ε a) = 0 ∧
      0 < scaledFacetVariable ε w u (endpointPointOver ε (Function.update a i (!a i)))) ↔
      u = facetIndex n (i, a i) := by
  constructor
  · obtain ⟨⟨j, b⟩, rfl⟩ := (facetIndex n).surjective u
    rintro ⟨hzero, hpos⟩
    obtain rfl : a j = b := (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε a j b (hw j).ne').mp hzero
    have hji : j = i := by
      by_contra hne
      apply hpos.ne'
      exact (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε _ j (a j) (hw j).ne').mpr
        (Function.update_of_ne hne _ _)
    subst j
    rfl
  · rintro rfl
    exact ⟨(scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε a i (a i) (hw i).ne').mpr rfl,
      scaledFacetVariable_flipChoice_pos hε₀ hε hw a i⟩

omit [IsStrictOrderedRing K] in
/-- Intersecting the zero set of a scaled variable with the cube gives its bound face. -/
theorem scaledFacetVariable_zero_face (j : Fin n × Bool) (hw : w j.1 ≠ 0) :
    {x ∈ feasibleSet ε n | scaledFacetVariable ε w (facetIndex n j) x = 0} = singleBoundFace ε j := by
  rcases j with ⟨i, b⟩
  ext x
  rw [mem_ofPred_eq, mem_singleBoundFace_iff, scaledFacetVariable_eq_zero_iff _ _ _ hw]

/-- Every geometric facet is the zero set on the cube of exactly one scaled variable. -/
theorem isFacet_iff_existsUnique_scaledFacetVariable (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, w i ≠ 0) {F : Set (Fin n → K)} :
    IsFacet ε F ↔ ∃! u, F = {x ∈ feasibleSet ε n | scaledFacetVariable ε w u x = 0} := by
  rw [isFacet_iff_singleBoundFace hε₀ hε]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨facetIndex n j, (scaledFacetVariable_zero_face j (hw j.1)).symm, ?_⟩
    intro u hu
    obtain ⟨k, rfl⟩ := (facetIndex n).surjective u
    rw [scaledFacetVariable_zero_face k (hw k.1)] at hu
    exact congrArg (facetIndex n) (singleBoundFace_injective hε₀ hε hu.symm)
  · rintro ⟨u, hF, _⟩
    obtain ⟨j, rfl⟩ := (facetIndex n).surjective u
    exact ⟨j, hF.trans (scaledFacetVariable_zero_face j (hw j.1))⟩

end UWCommons.KleeMinty.DeformedCube
