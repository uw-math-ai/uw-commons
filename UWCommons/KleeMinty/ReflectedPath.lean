module

public import UWCommons.KleeMinty.Graph
public import UWCommons.KleeMinty.Objective
public import PaperLib.Analysis.Holder.HilbertCurve.GrayCode
public import PaperLib.Combinatorics.Words.GrayCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The reflected path on the normalized cube

The path in dimension `n + 1` follows the old path in forward order on the
lower face, then in reverse order on the upper face. The appended coordinate
is `ε` times the preceding one in the first half and one minus that quantity
in the second half.

The endpoint choices are the bits of PaperLib's binary-reflected Gray code.
For every `0 < ε < 1/2` the resulting vertices form a Hamiltonian
path with strictly increasing final coordinate.
-/

public section

open Set
open PaperLib.Coding
open PaperLib.Nat

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {ε : K} {n : ℕ}

private theorem lowerEndpoint_lt_upperEndpoint_of_two (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : K} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    lowerEndpointOver ε a < upperEndpointOver ε b := by
  have ha' : ε * a ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hε₀
  have hb' : ε * b ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hε₀
  change ε * a < 1 - ε * b
  linarith

/-- The binary-reflected Gray code as a sequence of endpoint choices. -/
@[expose] def reflectedChoices (n N : ℕ) (i : Fin n) : Bool :=
  (grayCode N).testBit i

private theorem reflectedChoices_xor_mask (N : ℕ) (i : Fin n) :
    reflectedChoices n (N ^^^ (2 ^ (i.val + 1) - 1)) = flipChoice (reflectedChoices n N) i := by
  funext j
  have hmask := grayCode_two_pow_sub_one (d := i.val + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hmask
  change (grayCode (N ^^^ (2 ^ (i.val + 1) - 1))).testBit j = _
  rw [grayCode_xor, hmask, Nat.testBit_xor]
  obtain rfl | hji := eq_or_ne j i
  · simp [reflectedChoices]
  · rw [Nat.testBit_two_pow_of_ne (Fin.val_ne_of_ne hji).symm,
      Bool.xor_false, flipChoice_of_ne _ hji]
    rfl

/-- The reflected index of the neighbor that flips coordinate `i` is obtained by
complementing all binary index bits through `i`. It is later in the order
exactly when bit `i` of the starting index is zero. -/
theorem exists_reflectedChoices_flipChoice (N : Fin (2 ^ n)) (i : Fin n) :
    ∃ M : Fin (2 ^ n), reflectedChoices n M = flipChoice (reflectedChoices n N) i ∧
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
    reflectedChoices n (N + 1) = flipChoice (reflectedChoices n N) i := by
  rw [← reflectedChoices_xor_mask]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_add_one_of_lowest hi hfirst, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hj : j ≤ i.val <;> simp [hj, show j < i.val + 1 ↔ j ≤ i.val from Nat.lt_succ_iff]

/-- Each index other than the last has a lowest zero bit in the dimension. -/
theorem exists_lowest_zero {N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ i : Fin n, N.testBit i = false ∧ ∀ j < (i : ℕ), N.testBit j = true := by
  have hzero : ∃ j, j < n ∧ N.testBit j = false := by
    by_contra! h
    have heq : N = 2 ^ n - 1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hj : j < n
      · simp [hj, Bool.eq_true_of_not_eq_false (h j hj)]
      · have hlt : N < 2 ^ j :=
          (hN.trans_le (Nat.sub_le _ _)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
        simp [hj, Nat.testBit_lt_two_pow hlt]
    omega
  have hj := Nat.find_spec hzero
  refine ⟨⟨Nat.find hzero, hj.1⟩, hj.2, fun j hj' => ?_⟩
  exact Bool.eq_true_of_not_eq_false fun h => Nat.find_min hzero hj' ⟨hj'.trans hj.1, h⟩

/-- The vertex in the reflected order at index `N`, with arbitrary deformation parameter. -/
@[expose] def reflectedVertex (ε : K) (n N : ℕ) : Fin n → K :=
  endpointPointOver ε (reflectedChoices n N)

/-- Reversal flips the last choice of the reflected Gray code. -/
theorem reflectedChoices_reverse {N : ℕ} (hN : N < 2 ^ (n + 1)) :
    reflectedChoices (n + 1) (2 ^ (n + 1) - 1 - N) =
      flipChoice (reflectedChoices (n + 1) N) (Fin.last n) := by
  funext i
  rw [reflectedChoices, grayCode_two_pow_sub_one_sub (Nat.succ_pos n) hN,
    Nat.succ_sub_one, Nat.testBit_xor]
  induction i using Fin.lastCases with
  | last => simp [reflectedChoices]
  | cast i =>
    rw [flipChoice_of_ne _ i.castSucc_ne_last, reflectedChoices, Fin.val_castSucc,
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
        rw [flipChoice_of_ne _ j.castSucc_ne_last] at h
        rw [← h]
        have hlt : 2 ^ (n + 1) - 1 - (i : ℕ) < 2 ^ n := by
          have := Nat.two_pow_pos n
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
          omega
        exact ih ⟨_, hlt⟩ j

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

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reversing the reflected order is the last-coordinate reflection. -/
theorem reflectedVertex_reverse {N : ℕ} (hN : N < 2 ^ (n + 1)) :
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1 - N) =
      reflectLast (reflectedVertex ε (n + 1) N) := by
  rw [reflectedVertex, reflectedChoices_reverse hN, reflectedVertex, reflectLast_endpointPoint]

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

private theorem choices_castSucc_upper_half {N : ℕ} (hN : N < 2 ^ (n + 1)) (i : Fin n) :
    reflectedChoices (n + 1) N i.castSucc = reflectedChoices n (2 ^ (n + 1) - (N + 1)) i := by
  have h := congrFun (reflectedChoices_reverse hN) i.castSucc
  rw [flipChoice_of_ne _ i.castSucc_ne_last] at h
  rw [Nat.add_comm N 1, ← Nat.sub_sub, ← h]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In the lower half of the reflected path the prefix is the previous path in forward order. -/
theorem reflectedVertex_lower_half_castSucc (N : ℕ) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc = reflectedVertex ε n N i := by
  rw [reflectedVertex, reflectedVertex, endpointPoint_castSucc]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In the upper half the prefix is the previous path in reverse order. -/
theorem reflectedVertex_upper_half_castSucc {N : ℕ} (hN : N < 2 ^ (n + 1)) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc =
      reflectedVertex ε n (2 ^ (n + 1) - (N + 1)) i := by
  have h : reflectedChoices (n + 1) N ∘ Fin.castSucc =
      reflectedChoices n (2 ^ (n + 1) - (N + 1)) := funext (choices_castSucc_upper_half hN)
  rw [reflectedVertex, reflectedVertex, endpointPoint_castSucc, h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The appended lower-half coordinate is the previous final coordinate multiplied by `ε`. -/
theorem reflectedVertex_lower_half_last {N : ℕ} (hN : N < 2 ^ (n + 1)) :
    reflectedVertex ε (n + 2) N (Fin.last (n + 1)) =
      ε * reflectedVertex ε (n + 1) N (Fin.last n) := by
  rw [reflectedVertex, ← Fin.succ_last, endpointPointOver_succ, Fin.succ_last,
    choices_last_lower_half hN, ite_eq_right Bool.false_ne_true, lowerEndpointOver, ← reflectedVertex,
    reflectedVertex_lower_half_castSucc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The appended upper-half coordinate is one minus `ε` times the final coordinate
of the reflected prefix. -/
theorem reflectedVertex_upper_half_last {N : ℕ} (hlo : 2 ^ (n + 1) ≤ N) (hhi : N < 2 ^ (n + 2)) :
    reflectedVertex ε (n + 2) N (Fin.last (n + 1)) =
      1 - ε * reflectedVertex ε (n + 1) (2 ^ (n + 2) - (N + 1)) (Fin.last n) := by
  rw [reflectedVertex, ← Fin.succ_last, endpointPointOver_succ, Fin.succ_last,
    choices_last_upper_half hlo hhi, ite_eq_left rfl, upperEndpointOver, lowerEndpointOver, ← reflectedVertex,
    reflectedVertex_upper_half_castSucc hhi]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The reflected vertex at index zero is the origin in every dimension. -/
theorem reflectedVertex_zero (ε : K) (n : ℕ) : reflectedVertex ε n 0 = 0 := by
  symm
  apply eq_endpointPoint_of_eq_bound
  intro i
  simp [reflectedChoices]

/-- Every geometric vertex is covered by the reflected sequence. -/
theorem mem_extremePoints_iff_reflectedVertex (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → K} :
    x ∈ (feasibleSet ε n).extremePoints K ↔ ∃ i : Fin (2 ^ n), reflectedVertex ε n i = x := by
  rw [mem_extremePoints_iff hε₀ hε]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, hi⟩ => ⟨reflectedChoices n i, hi⟩⟩
  obtain ⟨i, hi⟩ := (reflectedChoices_bijective n).2 a
  exact ⟨i, (congrArg (endpointPointOver ε) hi).trans ha⟩

theorem reflectedVertex_injective (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Function.Injective (fun i : Fin (2 ^ n) => reflectedVertex ε n i) := by
  intro a b h
  exact (reflectedChoices_bijective n).1 (endpointPoint_injective_of_lt_half hε₀ hε n h)

/-- Consecutive reflected vertices are joined by a geometric edge for every allowed deformation. -/
theorem adjacent_reflectedVertex_succ (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {N : ℕ}
    (hN : N < 2 ^ n - 1) : Adjacent ε (reflectedVertex ε n N) (reflectedVertex ε n (N + 1)) := by
  have hs : N + 1 < 2 ^ n := by omega
  have hxor := grayCode_xor_grayCode_succ N
  let j := padicValNat 2 (N + 1)
  have hx : grayCode N ^^^ grayCode (N + 1) = 2 ^ j := hxor
  have hj : j < n := by
    have hb := Nat.xor_lt_two_pow (grayCode_lt_two_pow_iff.mpr (Nat.lt_of_succ_lt hs))
      (grayCode_lt_two_pow_iff.mpr hs)
    rw [hx] at hb
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hb
  apply (adjacent_endpointPoint_iff hε₀ hε _ _).mpr
  refine ⟨⟨j, hj⟩, ?_, fun i hi => testBit_grayCode_eq_succ_of_ne hx (Fin.val_ne_of_ne hi)⟩
  change (grayCode N).testBit j ≠ (grayCode (N + 1)).testBit j
  rw [testBit_grayCode_succ_at_step hx]
  cases (grayCode N).testBit j <;> decide

/-- The last coordinate strictly increases along the entire reflected path. -/
theorem reflectedVertex_last_strictMono (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    StrictMono (fun i : Fin (2 ^ (n + 1)) => reflectedVertex ε (n + 1) i (Fin.last n)) := by
  induction n with
  | zero =>
    intro a b hab
    have ha : (a : ℕ) = 0 := by have := b.isLt; omega
    have hb : (b : ℕ) = 1 := by have := b.isLt; omega
    change reflectedVertex ε 1 (a : ℕ) 0 < reflectedVertex ε 1 (b : ℕ) 0
    have hchoice : reflectedChoices 1 1 0 = true := by
      rw [reflectedChoices, grayCode_one]
      decide
    rw [ha, hb, reflectedVertex_zero, Pi.zero_apply, reflectedVertex, endpointPointOver_zero, hchoice]
    exact zero_lt_one
  | succ n ih =>
    intro a b hab
    have hab' : (a : ℕ) < b := hab
    have ha := a.isLt
    have hb := b.isLt
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow_succ' _ _
    change reflectedVertex ε (n + 2) a (Fin.last (n + 1)) <
      reflectedVertex ε (n + 2) b (Fin.last (n + 1))
    by_cases hlo : (b : ℕ) < 2 ^ (n + 1)
    · have hal := hab'.trans hlo
      rw [reflectedVertex_lower_half_last hal, reflectedVertex_lower_half_last hlo]
      exact mul_lt_mul_of_pos_left (ih (a := ⟨a, hal⟩) (b := ⟨b, hlo⟩) hab') hε₀
    · have hbl : 2 ^ (n + 1) ≤ (b : ℕ) := Nat.le_of_not_gt hlo
      rw [reflectedVertex_upper_half_last hbl hb]
      by_cases hal : (a : ℕ) < 2 ^ (n + 1)
      · rw [reflectedVertex_lower_half_last hal]
        exact lowerEndpoint_lt_upperEndpoint_of_two hε₀.le hε
          (endpointPoint_mem_unitInterval_of_lt_half hε₀.le hε _ _)
          (endpointPoint_mem_unitInterval_of_lt_half hε₀.le hε _ _)
      · have hau : 2 ^ (n + 1) ≤ (a : ℕ) := Nat.le_of_not_gt hal
        rw [reflectedVertex_upper_half_last hau ha]
        let i : Fin (2 ^ (n + 1)) := ⟨2 ^ (n + 2) - ((b : ℕ) + 1), by omega⟩
        let j : Fin (2 ^ (n + 1)) := ⟨2 ^ (n + 2) - ((a : ℕ) + 1), by omega⟩
        have hij : i < j := by change (i : ℕ) < (j : ℕ); dsimp [i, j]; omega
        exact sub_lt_sub_left (mul_lt_mul_of_pos_left (ih hij) hε₀) 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The last point of the reflected enumeration is the final unit vector for every deformation. -/
theorem reflectedVertex_terminal (ε : K) (n : ℕ) :
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  funext i
  cases n with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    have hchoice : reflectedChoices 1 1 0 = true := by
      exact choices_last_upper_half (n := 0) (by decide) (by decide)
    rw [hi, ← show Fin.last 0 = 0 from rfl, lastUnit_last]
    simp only [reflectedVertex, show Fin.last 0 = 0 from rfl, endpointPointOver_zero,
      show (2 : ℕ) ^ (0 + 1) - 1 = 1 from rfl, hchoice, ↓reduceIte]
  | succ n =>
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow_succ' _ _
    have hp := Nat.two_pow_pos (n + 1)
    have hlo : 2 ^ (n + 1) ≤ 2 ^ (n + 2) - 1 := by omega
    have hhi : 2 ^ (n + 2) - 1 < 2 ^ (n + 2) := by omega
    have hreflect : 2 ^ (n + 2) - (2 ^ (n + 2) - 1 + 1) = 0 := by omega
    induction i using Fin.lastCases with
    | last =>
      rw [reflectedVertex_upper_half_last hlo hhi, hreflect, reflectedVertex_zero, lastUnit_last]
      simp
    | cast i =>
      rw [reflectedVertex_upper_half_castSucc hhi, hreflect, reflectedVertex_zero,
        lastUnit_eq_zero_of_ne_last i.castSucc_ne_last, Pi.zero_apply]

/-- **Reflected path on the deformed cube.** In each positive dimension and for every
`0 < ε < 1/2`, the listed points form an increasing edge path from the origin to
the last unit vector and visit every vertex once. -/
theorem reflected_hamiltonian_path (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    (∀ x : Fin (n + 1) → K, x ∈ (feasibleSet ε (n + 1)).extremePoints K ↔
      ∃! k : Fin (2 ^ (n + 1)), reflectedVertex ε (n + 1) k = x) ∧
    (∀ k < 2 ^ (n + 1) - 1,
      Adjacent ε (reflectedVertex ε (n + 1) k) (reflectedVertex ε (n + 1) (k + 1))) ∧
    StrictMono (fun i : Fin (2 ^ (n + 1)) => reflectedVertex ε (n + 1) i (Fin.last n)) ∧
    reflectedVertex ε (n + 1) 0 = 0 ∧
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  refine ⟨?_, fun _ hk => adjacent_reflectedVertex_succ hε₀.le hε hk,
    reflectedVertex_last_strictMono hε₀ hε n, reflectedVertex_zero ε (n + 1),
    reflectedVertex_terminal ε n⟩
  intro x
  rw [mem_extremePoints_iff_reflectedVertex hε₀.le hε]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi, fun j hj => reflectedVertex_injective hε₀.le hε _ (hj.trans hi.symm)⟩,
    ExistsUnique.exists⟩

/-- The Gray-code indices parametrize the geometric vertices of the cube. -/
noncomputable def reflectedVertexEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Fin (2 ^ n) ≃ (feasibleSet ε n).extremePoints K :=
  (Equiv.ofBijective _ (reflectedChoices_bijective n)).trans (endpointVertexEquiv hε₀ hε)

@[simp] theorem reflectedVertexEquiv_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (i : Fin (2 ^ n)) :
    (reflectedVertexEquiv hε₀ hε n i).val = reflectedVertex ε n i := by
  simp [reflectedVertexEquiv, reflectedVertex]

/-- The maximum length of an increasing edge
path on this deformed cube, allowing any linear objective, is `2 ^ d - 1`. -/
theorem isGreatest_increasingEdgePath_length (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    IsGreatest {k : ℕ | ∃ (objective : (Fin (n + 1) → K) →ₗ[K] K)
        (p : Fin (k + 1) → Fin (n + 1) → K), IncreasingEdgePath ε objective p}
      (2 ^ (n + 1) - 1) := by
  have hcount : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  refine ⟨⟨LinearMap.proj (Fin.last n), fun i => reflectedVertex ε (n + 1) i, ?_⟩, ?_⟩
  · refine ⟨fun i => (mem_extremePoints_iff_reflectedVertex hε₀.le hε).mpr
      ⟨Fin.cast hcount i, rfl⟩, ?_, ?_⟩
    · intro i j hij
      change reflectedVertex ε (n + 1) i (Fin.last n) < reflectedVertex ε (n + 1) j (Fin.last n)
      have hcast : Fin.cast hcount i < Fin.cast hcount j := hij
      exact reflectedVertex_last_strictMono hε₀ hε n (a := Fin.cast hcount i)
        (b := Fin.cast hcount j) hcast
    · intro i
      change Adjacent ε (reflectedVertex ε (n + 1) i) (reflectedVertex ε (n + 1) (i.val + 1))
      exact adjacent_reflectedVertex_succ hε₀.le hε i.isLt
  · rintro k ⟨_, _, hp⟩
    exact hp.length_le hε₀.le hε

end UWCommons.KleeMinty
