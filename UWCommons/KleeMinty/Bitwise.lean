/-
The least-witness argument for `exists_lowest_zero_bit` is adapted from Cslib Frontier.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Nat.Bitwise
import Init.Omega
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.Nat.Find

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

/-- If incrementing `N` stays within `n` bits, there is a least zero bit below `n`.
The least-witness argument follows Samuel Schlesinger's private `exists_lowest_zero`
in Cslib Frontier's `Algorithms.Lean.Simplex.KleeMinty` (Apache 2.0).
Here the existence argument uses Frontier's carry lemma. -/
private theorem exists_lowest_zero_bit {N n : ℕ} (hN : N + 1 < 2 ^ n) :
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

/-- Each index other than the last has a lowest zero bit in the dimension. -/
theorem exists_lowest_zero {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ i : Fin n, N.testBit i = false ∧ ∀ j < (i : ℕ), N.testBit j = true := by
  obtain ⟨i, hi, hbit, hfirst⟩ := exists_lowest_zero_bit (n := n) (N := N) (by omega)
  exact ⟨⟨i, hi⟩, hbit, hfirst⟩

end UWCommons.KleeMinty
