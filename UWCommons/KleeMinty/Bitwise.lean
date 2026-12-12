module

public import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry

/-! # Binary increment as a mask -/

public section

namespace UWCommons.KleeMinty

/-- Adding one flips all bits through the least zero bit, leaving the higher bits fixed. -/
theorem add_one_eq_xor_mask_of_lowest_zero {N i : ℕ} (hi : N.testBit i = false)
    (hfirst : ∀ j < i, N.testBit j = true) : N + 1 = N ^^^ (2 ^ (i + 1) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_add_one_of_lowest hi hfirst, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hj : j ≤ i <;> simp [hj, show j < i + 1 ↔ j ≤ i from Nat.lt_succ_iff]

end UWCommons.KleeMinty
