module

public import UWCommons.KleeMinty.Bounds
public import Mathlib.Logic.Function.Basic

/-! # Updating endpoint choices -/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} {ε : K} {n : ℕ}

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
