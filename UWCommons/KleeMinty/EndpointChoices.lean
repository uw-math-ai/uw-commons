module

public import UWCommons.KleeMinty.Bounds
public import Mathlib.Logic.Function.Basic

/-! # Prefix dependence of endpoint choices -/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} {ε : K} {n : ℕ}

/-- The value at a coordinate depends only on the choices through that coordinate. -/
theorem endpointPoint_eq_of_choices_agree [Ring K] {a b : Fin n → Bool} {i : Fin n}
    (h : ∀ j ≤ i, a j = b j) : endpointPointOver ε a i = endpointPointOver ε b i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => rw [endpointPointOver_zero, endpointPointOver_zero, h 0 le_rfl]
    | succ j ih =>
      rw [endpointPointOver_succ, endpointPointOver_succ, h j.succ le_rfl,
        ih (fun k hk => h k (hk.trans Fin.castSucc_lt_succ.le))]

/-- Changing an endpoint choice preserves the interval at that coordinate. -/
theorem lowerBound_endpointPoint_update [Field K] (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    lowerBound ε i (endpointPointOver ε (Function.update a i b)) =
      lowerBound ε i (endpointPointOver ε a) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simp only [lowerBound_zero]
    | succ j =>
      rw [lowerBound_succ, lowerBound_succ,
        endpointPoint_eq_of_choices_agree (fun k hk =>
          Function.update_of_ne (hk.trans_lt Fin.castSucc_lt_succ).ne b a)]

end UWCommons.KleeMinty.DeformedCube
