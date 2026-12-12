/-
The least-witness argument for `exists_lowest_zero_bit` is adapted from Cslib Frontier.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Analysis.Holder.HilbertCurve.GrayCode
public import PaperLib.Combinatorics.Words.GrayCode
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Rev
import UWCommons.KleeMinty.Bitwise

/-! # Binary-reflected Gray choices and the lowest zero bit -/

public section

open BooleanFunction

open PaperLib.Coding PaperLib.Nat

namespace UWCommons.KleeMinty


variable {n : ℕ}

/-- The binary-reflected Gray code as a sequence of endpoint choices. -/
@[expose] def reflectedChoices (n N : ℕ) (i : Fin n) : Bool :=
  (grayCode N).testBit i

private theorem reflectedChoices_xor_mask (N : ℕ) (i : Fin n) :
    reflectedChoices n (N ^^^ (2 ^ (i.val + 1) - 1)) = flipCoord i (reflectedChoices n N) := by
  funext j
  have hmask := grayCode_two_pow_sub_one (d := i.val + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hmask
  change (grayCode (N ^^^ (2 ^ (i.val + 1) - 1))).testBit j = _
  rw [grayCode_xor, hmask, Nat.testBit_xor]
  obtain rfl | hji := eq_or_ne j i
  · simp [reflectedChoices]
  · rw [Nat.testBit_two_pow_of_ne (Fin.val_ne_of_ne hji).symm,
      Bool.xor_false, flipCoord_of_ne _ hji]
    rfl

/-- The reflected index of the neighbor that flips coordinate `i` is obtained by
complementing all binary index bits through `i`. It is later in the order
exactly when bit `i` of the starting index is zero. -/
theorem exists_reflectedChoices_flipChoice (N : Fin (2 ^ n)) (i : Fin n) :
    ∃ M : Fin (2 ^ n), reflectedChoices n M = flipCoord i (reflectedChoices n N) ∧
      (N < M ↔ N.val.testBit i = false) := by
  have hmask : 2 ^ (i.val + 1) - 1 < 2 ^ n := by
    have hle : (2 : ℕ) ^ (i.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) i.isLt
    have hpos := Nat.two_pow_pos (i.val + 1)
    omega
  let M : Fin (2 ^ n) := ⟨N.val ^^^ (2 ^ (i.val + 1) - 1), Nat.xor_lt_two_pow N.isLt hmask⟩
  refine ⟨M, reflectedChoices_xor_mask N i, ?_⟩
  have hbit : M.val.testBit i = !N.val.testBit i := by
    simp [M, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hagree (j : ℕ) (hj : i.val < j) : N.val.testBit j = M.val.testBit j := by
    simp [M, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show ¬j < i.val + 1 by omega]
  cases h : N.val.testBit i
  · rw [h, Bool.not_false] at hbit
    exact iff_of_true (Nat.lt_of_testBit i h hbit hagree) rfl
  · rw [h, Bool.not_true] at hbit
    exact iff_of_false (not_lt_of_gt (Nat.lt_of_testBit i hbit h fun j hj => (hagree j hj).symm))
      Bool.false_ne_true.symm

/-- Incrementing the index flips the endpoint at its lowest zero bit. -/
theorem reflectedChoices_succ_of_lowest_zero {N : ℕ} {i : Fin n} (hi : N.testBit i = false)
    (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    reflectedChoices n (N + 1) = flipCoord i (reflectedChoices n N) := by
  rw [add_one_eq_xor_mask_of_lowest_zero hi hfirst, reflectedChoices_xor_mask]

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
theorem exists_lowest_zero {N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ i : Fin n, N.testBit i = false ∧ ∀ j < (i : ℕ), N.testBit j = true := by
  obtain ⟨i, hi, hbit, hfirst⟩ := exists_lowest_zero_bit (n := n) (N := N) (by omega)
  exact ⟨⟨i, hi⟩, hbit, hfirst⟩

/-- Reversal flips the last choice of the reflected Gray code. -/
theorem reflectedChoices_reverse {N : ℕ} (hN : N < 2 ^ (n + 1)) :
    reflectedChoices (n + 1) (2 ^ (n + 1) - 1 - N) =
      flipCoord (Fin.last n) (reflectedChoices (n + 1) N) := by
  funext i
  rw [reflectedChoices, grayCode_two_pow_sub_one_sub (Nat.succ_pos n) hN,
    Nat.succ_sub_one, Nat.testBit_xor]
  induction i using Fin.lastCases with
  | last => simp [reflectedChoices]
  | cast i =>
    rw [flipCoord_of_ne _ i.castSucc_ne_last, reflectedChoices, Fin.val_castSucc,
      Nat.testBit_two_pow_of_ne i.isLt.ne', Bool.xor_false]

/-- The dictionary bits read from low to high are PaperLib's reflected words in
reverse coordinate order. -/
theorem reflectedChoices_eq_binaryReflectedGrayCode (i : Fin (2 ^ n)) (j : Fin n) :
    boolEquivZModTwo (reflectedChoices n i j) = binaryReflectedGrayCode n i j.rev := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    by_cases hi : (i : ℕ) < 2 ^ n
    · rw [binaryReflectedGrayCode_succ_lt hi]
      induction j using Fin.lastCases with
      | last =>
        simp [reflectedChoices, testBit_grayCode, Nat.testBit_lt_two_pow hi,
          Nat.testBit_lt_two_pow i.isLt]
      | cast j =>
        rw [Fin.rev_castSucc, Fin.cons_succ]
        exact ih ⟨i, hi⟩ j
    · have hge := Nat.le_of_not_gt hi
      rw [binaryReflectedGrayCode_succ_ge hge]
      induction j using Fin.lastCases with
      | last =>
        simp [reflectedChoices, testBit_grayCode,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge i.isLt,
          Nat.testBit_lt_two_pow i.isLt]
      | cast j =>
        rw [Fin.rev_castSucc, Fin.cons_succ]
        have h := congrFun (reflectedChoices_reverse i.isLt) j.castSucc
        rw [flipCoord_of_ne _ j.castSucc_ne_last] at h
        rw [← h]
        have hlt : 2 ^ (n + 1) - 1 - (i : ℕ) < 2 ^ n := by
          have := Nat.two_pow_pos n
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
          omega
        exact ih ⟨_, hlt⟩ j

/-- At a lower-half index, the new endpoint choice is lower. -/
theorem choices_last_lower_half {N : ℕ} (hN : N < 2 ^ n) :
    reflectedChoices (n + 1) N (Fin.last n) = false := by
  have hN' := hN.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
  apply boolEquivZModTwo.injective
  rw [reflectedChoices_eq_binaryReflectedGrayCode (⟨N, hN'⟩ : Fin (2 ^ (n + 1))),
    binaryReflectedGrayCode_succ_lt hN, Fin.rev_last, Fin.cons_zero, boolEquivZModTwo_false]

/-- At an upper-half index, the new endpoint choice is upper. -/
theorem choices_last_upper_half {N : ℕ} (hlo : 2 ^ n ≤ N) (hhi : N < 2 ^ (n + 1)) :
    reflectedChoices (n + 1) N (Fin.last n) = true := by
  apply boolEquivZModTwo.injective
  rw [reflectedChoices_eq_binaryReflectedGrayCode (⟨N, hhi⟩ : Fin (2 ^ (n + 1))),
    binaryReflectedGrayCode_succ_ge hlo, Fin.rev_last, Fin.cons_zero, boolEquivZModTwo_true]

/-- The finite Gray code enumerates all endpoint choices. -/
theorem reflectedChoices_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (2 ^ n) => reflectedChoices n i) := by
  let encode : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
    (Equiv.piCongrLeft' (fun _ : Fin n => Bool) Fin.revPerm).trans
      (Equiv.piCongrRight fun _ => boolEquivZModTwo)
  apply (encode.bijective.of_comp_iff' _).mp
  convert binaryReflectedGrayCode_bijective n using 1
  funext i j
  change boolEquivZModTwo (reflectedChoices n i j.rev) = _
  rw [reflectedChoices_eq_binaryReflectedGrayCode, Fin.rev_rev]

end UWCommons.KleeMinty
