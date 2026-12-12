module

public import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.Nat.Find

/-! # Lowest zero bit of a binary index -/

public section

namespace UWCommons.KleeMinty

/-- If incrementing `N` stays within `n` bits, some bit below `n` is zero.
Its least such bit is the last one affected by the carry. -/
theorem exists_lowest_zero_bit {N n : ℕ} (hN : N + 1 < 2 ^ n) :
    ∃ i < n, N.testBit i = false ∧ ∀ j < i, N.testBit j = true := by
  have hex : ∃ i, i < n ∧ N.testBit i = false := by
    by_contra! hall
    have hcarry := Nat.testBit_add_one_eq_ite_forall N n
    rw [ite_eq_left (fun i hi => Bool.eq_true_of_not_eq_false (hall i hi)),
      Nat.testBit_lt_two_pow hN, Nat.testBit_lt_two_pow (Nat.lt_of_succ_lt hN)] at hcarry
    contradiction
  have hi := Nat.find_spec hex
  refine ⟨Nat.find hex, hi.1, hi.2, fun j hj => ?_⟩
  exact Bool.eq_true_of_not_eq_false fun h => Nat.find_min hex hj ⟨hj.trans hi.1, h⟩

end UWCommons.KleeMinty
