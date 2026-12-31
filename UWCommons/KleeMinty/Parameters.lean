module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.Convex
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Coordinates inside the successive intervals

A parameter in the unit interval specifies the fraction of the width from the
lower end of a coordinate interval. Successive interpolation gives a bijection
from the ordinary cube onto the deformed cube, with an inverse that
recovers the fractions. Endpoints and strict interior parameters identify all
tight constraints. This parametrization is useful for describing faces and is
independent of the linear change from Chvátal's program.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

open AffineMap

private theorem intervalInterpolation_mem_iff {l t : K} (hl : l < 1 - l) :
    lineMap l (1 - l) t ∈ Icc l (1 - l) ↔ t ∈ Icc 0 1 := by
  rw [← segment_eq_Icc hl.le, segment_eq_image_lineMap]
  exact (lineMap_injective K hl.ne).mem_set_image

/-- Make each coordinate the indicated fraction of the way across its interval. -/
@[expose] def parameterPoint (ε : K) : {n : ℕ} → (Fin n → K) → Fin n → K
  | 0, _ => Fin.elim0
  | _ + 1, t => Fin.induction (t 0) fun i x =>
    lineMap (lowerEndpointOver ε x) (upperEndpointOver ε x) (t i.succ)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem parameterPoint_zero (t : Fin (n + 1) → K) : parameterPoint ε t 0 = t 0 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem parameterPoint_succ (t : Fin (n + 1) → K) (i : Fin n) :
    parameterPoint ε t i.succ =
      lineMap (lowerEndpointOver ε (parameterPoint ε t i.castSucc))
        (upperEndpointOver ε (parameterPoint ε t i.castSucc)) (t i.succ) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The interpolation recurrence in the uniform coordinate API. -/
theorem parameterPoint_eq_interpolation (t : Fin n → K) (i : Fin n) :
    parameterPoint ε t i = lineMap (lowerBound ε i (parameterPoint ε t)) (1 - lowerBound ε i (parameterPoint ε t)) (t i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.cases with
    | zero => simp [lineMap_apply_ring']
    | succ i => rw [lowerBound_succ, parameterPoint_succ, upperEndpointOver]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eq_parameterPoint_of_eq_interpolation {x t : Fin n → K}
    (h : ∀ i, x i = lineMap (lowerBound ε i x) (1 - lowerBound ε i x) (t i)) :
    x = parameterPoint ε t := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => simpa [lineMap_apply_ring'] using h 0
    | succ i ih =>
      calc
        x i.succ = lineMap (lowerBound ε i.succ x) (1 - lowerBound ε i.succ x) (t i.succ) := h _
        _ = parameterPoint ε t i.succ := by rw [lowerBound_succ, ih, parameterPoint_succ, upperEndpointOver]

private theorem parameterPoint_mem_succ_interval (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin (n + 1) → K} (i : Fin n) (hi : t i.succ ∈ Icc 0 1)
    (hprev : parameterPoint ε t i.castSucc ∈ Icc 0 1) :
    parameterPoint ε t i.succ ∈
      Icc (lowerEndpointOver ε (parameterPoint ε t i.castSucc))
        (upperEndpointOver ε (parameterPoint ε t i.castSucc)) := by
  rw [parameterPoint_succ]
  unfold upperEndpointOver
  exact (intervalInterpolation_mem_iff
    (lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε hprev)).mpr hi

private theorem parameterPoint_mem_unitInterval (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin (n + 1) → K} (ht : ∀ i, t i ∈ Icc 0 1) (i : Fin (n + 1)) :
    parameterPoint ε t i ∈ Icc 0 1 :=
  mem_unitInterval_of_succ_bounds hε₀ (x := parameterPoint ε t) (ht 0)
    (fun j => parameterPoint_mem_succ_interval hε₀ hε j (ht j.succ)) i

/-- Every parameter point in the ordinary unit cube produces a feasible deformed point. -/
theorem feasible_parameterPoint (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin n → K} (ht : ∀ i, t i ∈ Icc 0 1) : FeasibleOver ε (parameterPoint ε t) := by
  cases n with
  | zero => exact feasibleOver_zero _ _
  | succ n =>
    apply (feasibleOver_succ_iff ε).mpr
    exact ⟨by simpa only [parameterPoint_zero] using ht 0, fun i =>
      parameterPoint_mem_succ_interval hε₀ hε i (ht i.succ)
        (parameterPoint_mem_unitInterval hε₀ hε ht i.castSucc)⟩

/-- The fraction of the interval width between the lower bound and the coordinate. -/
@[expose] def intervalParameter (ε : K) (x : Fin n → K) (i : Fin n) : K :=
  (x i - lowerBound ε i x) / ((1 - lowerBound ε i x) - lowerBound ε i x)

private theorem interpolation_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → K} (hx : FeasibleOver ε x) (i : Fin n) :
    lineMap (lowerBound ε i x) (1 - lowerBound ε i x) (intervalParameter ε x i) = x i := by
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  rw [lineMap_apply_ring', intervalParameter, div_mul_cancel₀ _ hw.ne', sub_add_cancel]

theorem intervalParameter_mem_Icc (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → K} (hx : FeasibleOver ε x) (i : Fin n) :
    intervalParameter ε x i ∈ Icc 0 1 := by
  apply (intervalInterpolation_mem_iff (lowerBound_lt_upperBound hε₀ hε hx i)).mp
  rw [interpolation_intervalParameter hε₀ hε hx]
  exact (feasible_iff_bounds.mp hx) i

/-- The recovered fractions reconstruct every feasible point. -/
theorem parameterPoint_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → K} (hx : FeasibleOver ε x) :
    parameterPoint ε (intervalParameter ε x) = x :=
  (eq_parameterPoint_of_eq_interpolation fun i => (interpolation_intervalParameter hε₀ hε hx i).symm).symm

/-- The fraction of the width recovers the supplied parameter of a feasible point. -/
theorem intervalParameter_parameterPoint (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {t : Fin n → K}
    (hx : FeasibleOver ε (parameterPoint ε t)) :
    intervalParameter ε (parameterPoint ε t) = t := by
  funext i
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  have hi := parameterPoint_eq_interpolation (ε := ε) t i
  rw [lineMap_apply_ring'] at hi
  rw [intervalParameter, sub_eq_iff_eq_add.mpr hi,
    mul_div_cancel_right₀ _ hw.ne']

/-- Successive interpolation is a bijection between the two feasible regions. -/
def parameterEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Icc (0 : Fin n → K) 1 ≃ feasibleSet ε n where
  toFun t := ⟨parameterPoint ε t.1, feasible_parameterPoint hε₀ hε (fun i => ⟨t.2.1 i, t.2.2 i⟩)⟩
  invFun x := ⟨intervalParameter ε x.1,
    ⟨fun i => (intervalParameter_mem_Icc hε₀ hε x.2 i).1,
      fun i => (intervalParameter_mem_Icc hε₀ hε x.2 i).2⟩⟩
  left_inv t := Subtype.ext (intervalParameter_parameterPoint hε₀ hε
    (feasible_parameterPoint hε₀ hε (fun i => ⟨t.2.1 i, t.2.2 i⟩)))
  right_inv x := Subtype.ext (parameterPoint_intervalParameter hε₀ hε x.2)

@[simp] theorem parameterEquiv_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (t : Icc (0 : Fin n → K) 1) :
    ((parameterEquiv hε₀ hε n t) : Fin n → K) = parameterPoint ε t := by
  unfold parameterEquiv
  rfl

@[simp] theorem parameterEquiv_symm_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (x : feasibleSet ε n) :
    (((parameterEquiv hε₀ hε n).symm x) : Fin n → K) = intervalParameter ε x := by
  unfold parameterEquiv
  rfl

/-- The bijection from the ordinary cube changes each coordinate by at most
`ε`, uniformly in dimension. -/
theorem abs_parameterPoint_sub_le (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin n → K} (ht : ∀ i, t i ∈ Icc 0 1) (i : Fin n) :
    |parameterPoint ε t i - t i| ≤ ε := by
  have hfeas := feasible_parameterPoint hε₀ hε ht
  have hbound : lowerBound ε i (parameterPoint ε t) ∈ Icc 0 ε := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      cases i using Fin.cases with
      | zero => simpa only [lowerBound_zero] using (show (0 : K) ∈ Icc 0 ε from ⟨le_rfl, hε₀⟩)
      | succ j =>
        rw [lowerBound_succ, lowerEndpointOver]
        have hprev := hfeas.mem_unitInterval_of_nonneg hε₀ j.castSucc
        exact ⟨mul_nonneg hε₀ hprev.1,
          (mul_le_mul_of_nonneg_left hprev.2 hε₀).trans_eq (mul_one ε)⟩
  rw [parameterPoint_eq_interpolation, lineMap_apply_ring', abs_le]
  have h₀ := mul_nonneg hbound.1 (ht i).1
  have h₁ := mul_nonneg hbound.1 (sub_nonneg.mpr (ht i).2)
  exact ⟨by linarith [hbound.2], by linarith [hbound.2]⟩

/-- The fraction of the interval width used by this development's successive
interpolation. Fractions zero and one select the lower and upper endpoints
of the normalized successive intervals. -/
@[expose] def endpointParameter (b : Bool) : K := if b then 1 else 0

/-- The active bounds of a feasible point are precisely its endpoint parameters. -/
theorem mem_activeSet_iff_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → K} (hx : FeasibleOver ε x) (i : Fin n) (b : Bool) :
    (i, b) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ↔
      intervalParameter ε x i = endpointParameter b := by
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  rw [mem_activeSet_iff_bound, intervalParameter, div_eq_iff hw.ne']
  cases b <;> simp [endpointParameter, sub_eq_zero, sub_left_inj]

/-- Active bounds of an interpolated point can be read directly from its parameters. -/
theorem mem_activeSet_parameterPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin n → K} (ht : ∀ i, t i ∈ Icc 0 1) (i : Fin n) (b : Bool) :
    (i, b) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold (parameterPoint ε t) ↔
      t i = endpointParameter b := by
  have hx := feasible_parameterPoint hε₀ hε ht
  rw [mem_activeSet_iff_intervalParameter hε₀ hε hx, intervalParameter_parameterPoint hε₀ hε hx]

end UWCommons.KleeMinty.DeformedCube
