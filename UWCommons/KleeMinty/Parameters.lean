module

public import UWCommons.KleeMinty.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinates inside the successive intervals

A parameter in the unit interval specifies the fraction of the width from the
lower end of a coordinate interval. Successive interpolation gives a bijection
from the ordinary cube onto the deformed cube, with a rational inverse that
recovers the fractions. Endpoints and strict interior parameters identify all
tight constraints. This parametrization is useful for describing faces and is
independent of the linear change from Chvátal's program.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- Interpolate between the lower bound `l` and the upper bound `1 - l`. -/
@[expose] def intervalInterpolation (l t : ℚ) : ℚ := l + t * ((1 - l) - l)

@[simp] theorem intervalInterpolation_zero (l : ℚ) : intervalInterpolation l 0 = l := by
  simp [intervalInterpolation]

@[simp] theorem intervalInterpolation_one (l : ℚ) : intervalInterpolation l 1 = 1 - l := by
  simp [intervalInterpolation]

@[simp] theorem intervalInterpolation_half (l : ℚ) : intervalInterpolation l (1 / 2) = 1 / 2 := by
  unfold intervalInterpolation
  ring

private theorem intervalInterpolation_mem_iff {l t : ℚ} (hl : l < 1 - l) :
    intervalInterpolation l t ∈ Icc l (1 - l) ↔ t ∈ Icc 0 1 := by
  unfold intervalInterpolation
  let w := (1 - l) - l
  have hw : 0 < w := sub_pos.mpr hl
  change l ≤ l + t * w ∧ l + t * w ≤ 1 - l ↔ 0 ≤ t ∧ t ≤ 1
  rw [le_add_iff_nonneg_right, ← le_sub_iff_add_le']
  exact ⟨fun h => ⟨nonneg_of_mul_nonneg_left h.1 hw,
      (mul_le_mul_iff_right₀ hw).mp (by simpa only [mul_one, mul_comm w t] using h.2)⟩,
    fun h => ⟨mul_nonneg h.1 hw.le,
      by simpa only [mul_one, mul_comm w t] using (mul_le_mul_iff_right₀ hw).mpr h.2⟩⟩

/-- Make each coordinate the indicated fraction of the way across its interval. -/
@[expose] def parameterPoint (ε : ℚ) : {n : ℕ} → (Fin n → ℚ) → Fin n → ℚ
  | 0, _ => Fin.elim0
  | _ + 1, t => Fin.induction (t 0) fun i x =>
    intervalInterpolation (lowerEndpoint ε x) (t i.succ)

@[simp] theorem parameterPoint_zero (t : Fin (n + 1) → ℚ) : parameterPoint ε t 0 = t 0 := rfl

theorem parameterPoint_succ (t : Fin (n + 1) → ℚ) (i : Fin n) :
    parameterPoint ε t i.succ =
      intervalInterpolation (lowerEndpoint ε (parameterPoint ε t i.castSucc)) (t i.succ) := rfl

/-- The interpolation recurrence in the uniform coordinate API. -/
theorem parameterPoint_eq_interpolation (t : Fin n → ℚ) (i : Fin n) :
    parameterPoint ε t i = intervalInterpolation (lowerBound ε i (parameterPoint ε t)) (t i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.cases with
    | zero => simp [intervalInterpolation]
    | succ i => rw [lowerBound_succ, parameterPoint_succ]

private theorem eq_parameterPoint_of_eq_interpolation {x t : Fin n → ℚ}
    (h : ∀ i, x i = intervalInterpolation (lowerBound ε i x) (t i)) :
    x = parameterPoint ε t := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => simpa [intervalInterpolation] using h 0
    | succ i ih =>
      calc
        x i.succ = intervalInterpolation (lowerBound ε i.succ x) (t i.succ) := h _
        _ = parameterPoint ε t i.succ := by rw [lowerBound_succ, ih, ← parameterPoint_succ]

private theorem parameterPoint_mem_succ_interval (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin (n + 1) → ℚ} (i : Fin n) (hi : t i.succ ∈ Icc 0 1)
    (hprev : parameterPoint ε t i.castSucc ∈ Icc 0 1) :
    parameterPoint ε t i.succ ∈
      Icc (lowerEndpoint ε (parameterPoint ε t i.castSucc))
        (upperEndpoint ε (parameterPoint ε t i.castSucc)) := by
  rw [parameterPoint_succ]
  exact (intervalInterpolation_mem_iff
    (lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε hprev)).mpr hi

private theorem parameterPoint_mem_unitInterval (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin (n + 1) → ℚ} (ht : ∀ i, t i ∈ Icc 0 1) (i : Fin (n + 1)) :
    parameterPoint ε t i ∈ Icc 0 1 := by
  induction i using Fin.induction with
  | zero => simpa only [parameterPoint_zero] using ht 0
  | succ i ih =>
    obtain ⟨hlo, hhi⟩ := parameterPoint_mem_succ_interval hε₀ hε i (ht i.succ) ih
    have hl : 0 ≤ lowerEndpoint ε (parameterPoint ε t i.castSucc) := mul_nonneg hε₀ ih.1
    exact ⟨hl.trans hlo, hhi.trans (sub_le_self 1 hl)⟩

/-- Every parameter point in the ordinary unit cube produces a feasible deformed point. -/
theorem feasible_parameterPoint (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin n → ℚ} (ht : ∀ i, t i ∈ Icc 0 1) : Feasible ε (parameterPoint ε t) := by
  cases n with
  | zero => exact feasible_zero _ _
  | succ n =>
    apply (feasible_succ_iff ε).mpr
    exact ⟨by simpa only [parameterPoint_zero] using ht 0, fun i =>
      parameterPoint_mem_succ_interval hε₀ hε i (ht i.succ)
        (parameterPoint_mem_unitInterval hε₀ hε ht i.castSucc)⟩

/-- The fraction of the interval width between the lower bound and the coordinate. -/
@[expose] def intervalParameter (ε : ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  (x i - lowerBound ε i x) / ((1 - lowerBound ε i x) - lowerBound ε i x)

private theorem interpolation_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) (i : Fin n) :
    intervalInterpolation (lowerBound ε i x) (intervalParameter ε x i) = x i := by
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  rw [intervalInterpolation, intervalParameter, div_mul_cancel₀ _ hw.ne', add_sub_cancel]

theorem intervalParameter_mem_Icc (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) (i : Fin n) :
    intervalParameter ε x i ∈ Icc 0 1 := by
  apply (intervalInterpolation_mem_iff (lowerBound_lt_upperBound hε₀ hε hx i)).mp
  rw [interpolation_intervalParameter hε₀ hε hx]
  exact (feasible_iff_bounds.mp hx) i

/-- The recovered fractions reconstruct every feasible point. -/
theorem parameterPoint_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) :
    parameterPoint ε (intervalParameter ε x) = x :=
  (eq_parameterPoint_of_eq_interpolation fun i => (interpolation_intervalParameter hε₀ hε hx i).symm).symm

/-- The fraction of the width recovers the supplied parameter of a feasible point. -/
theorem intervalParameter_parameterPoint (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {t : Fin n → ℚ}
    (hx : Feasible ε (parameterPoint ε t)) :
    intervalParameter ε (parameterPoint ε t) = t := by
  funext i
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  have hi := parameterPoint_eq_interpolation (ε := ε) t i
  unfold intervalInterpolation at hi
  rw [intervalParameter, sub_eq_iff_eq_add.mpr (by rw [add_comm, ← hi]),
    mul_div_cancel_right₀ _ hw.ne']

/-- Successive interpolation is a bijection between the two feasible regions. -/
def parameterEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    {t : Fin n → ℚ // ∀ i, t i ∈ Icc 0 1} ≃ feasibleSet ε n where
  toFun t := ⟨parameterPoint ε t.1, feasible_parameterPoint hε₀ hε t.2⟩
  invFun x := ⟨intervalParameter ε x.1, intervalParameter_mem_Icc hε₀ hε x.2⟩
  left_inv t := Subtype.ext (intervalParameter_parameterPoint hε₀ hε
    (feasible_parameterPoint hε₀ hε t.2))
  right_inv x := Subtype.ext (parameterPoint_intervalParameter hε₀ hε x.2)

/-- The value of the interpolation parameter selecting an endpoint. -/
@[expose] def endpointParameter (b : Bool) : ℚ := if b then 1 else 0

/-- The active bounds of a feasible point are precisely its endpoint parameters. -/
theorem mem_activeSet_iff_intervalParameter (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) (i : Fin n) (b : Bool) :
    (i, b) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ↔
      intervalParameter ε x i = endpointParameter b := by
  have hw := sub_pos.mpr (lowerBound_lt_upperBound hε₀ hε hx i)
  rw [mem_activeSet_iff_bound, intervalParameter, div_eq_iff hw.ne']
  cases b <;> simp [endpointParameter, sub_eq_zero, sub_left_inj]

/-- Active bounds of an interpolated point can be read directly from its parameters. -/
theorem mem_activeSet_parameterPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {t : Fin n → ℚ} (ht : ∀ i, t i ∈ Icc 0 1) (i : Fin n) (b : Bool) :
    (i, b) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold (parameterPoint ε t) ↔
      t i = endpointParameter b := by
  have hx := feasible_parameterPoint hε₀ hε ht
  rw [mem_activeSet_iff_intervalParameter hε₀ hε hx, intervalParameter_parameterPoint hε₀ hε hx]

end UWCommons.KleeMinty.DeformedCube
