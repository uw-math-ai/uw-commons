module

public import UWCommons.KleeMinty.Graph
public import UWCommons.KleeMinty.Objective
public import PaperLib.Analysis.Holder.HilbertCurve.GrayCode
public import PaperLib.Combinatorics.Words.GrayCode
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The reflected path in the original cube construction

Klee and Minty, *How Good Is the Simplex Algorithm?*, §4, pp. 162–164,
describe the path in dimension `n + 1` by writing the old path in forward order
on the lower face, then in reverse order on the upper face. The appended
coordinate is `ε` times the preceding one in the first half, and one minus
that quantity in the second half. The paper gives the two- and three-dimensional
tables on p. 163.

The endpoint choices are the bits of PaperLib's binary-reflected Gray code.
For every rational `0 < ε < 1/2` the resulting vertices form a Hamiltonian
path with strictly increasing final coordinate.
-/

public section

open Set
open PaperLib.Coding
open PaperLib.Nat

namespace UWCommons.KleeMinty

open DeformedCube

variable {ε : ℚ} {n : ℕ}

/-- Reflect the last coordinate in its interval's midpoint, leaving the prefix fixed. -/
@[expose] def reflectLast (x : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  Fin.lastCases (1 - x (Fin.last n)) (x ∘ Fin.castSucc)

@[simp] theorem reflectLast_last (x : Fin (n + 1) → ℚ) :
    reflectLast x (Fin.last n) = 1 - x (Fin.last n) := Fin.lastCases_last ..

@[simp] theorem reflectLast_castSucc (x : Fin (n + 1) → ℚ) (i : Fin n) :
    reflectLast x i.castSucc = x i.castSucc := Fin.lastCases_castSucc ..

theorem reflectLast_apply_of_ne (x : Fin (n + 1) → ℚ) {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) : reflectLast x i = x i := by
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j => exact reflectLast_castSucc x j

theorem reflectLast_involutive (n : ℕ) : Function.Involutive (reflectLast (n := n)) := by
  intro x
  funext i
  induction i using Fin.lastCases <;> simp

@[simp] theorem lowerBound_reflectLast (x : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    lowerBound ε i (reflectLast x) = lowerBound ε i x := by
  induction i using Fin.cases <;> simp

/-- Reflecting the last coordinate interchanges the last two endpoints. -/
theorem reflectLast_endpointPoint (a : Fin (n + 1) → Bool) :
    reflectLast (endpointPoint ε a) = endpointPoint ε (flipChoice a (Fin.last n)) := by
  apply eq_endpointPoint_of_eq_bound
  intro i
  rw [lowerBound_reflectLast]
  have h := endpointPoint_eq_bound (ε := ε) a i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [reflectLast_last, flipChoice_same, h]
    cases a (Fin.last n) <;> simp
  · rw [reflectLast_apply_of_ne _ hi, flipChoice_of_ne a hi, h]

/-- The last-coordinate reflection preserves the geometric edges of the cube. -/
theorem DeformedCube.Adjacent.reflectLast (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x y : Fin (n + 1) → ℚ}
    (h : Adjacent ε x y) : Adjacent ε (reflectLast x) (reflectLast y) := by
  obtain ⟨a, b, rfl, rfl, i, hi, hsame⟩ := (adjacent_iff_exists_choices hε₀ hε).mp h
  rw [reflectLast_endpointPoint, reflectLast_endpointPoint, adjacent_endpointPoint_iff hε₀ hε]
  have heq (j : Fin (n + 1)) : flipChoice a (Fin.last n) j = flipChoice b (Fin.last n) j ↔
      a j = b j := by
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp
    · simp only [flipChoice_of_ne _ hj]
  exact ⟨i, hi ∘ (heq i).mp, fun j hj => (heq j).mpr (hsame j hj)⟩

private theorem lowerEndpoint_lt_upperEndpoint_of_two (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : ℚ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    lowerEndpoint ε a < upperEndpoint ε b := by
  have ha' : ε * a ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hε₀
  have hb' : ε * b ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hε₀
  change ε * a < 1 - ε * b
  linarith

/-- The binary-reflected Gray code as a sequence of endpoint choices. -/
@[expose] def reflectedChoices (n N : ℕ) (i : Fin n) : Bool :=
  (grayCode N).testBit i

/-- The vertex in the reflected order at index `N`, with arbitrary rational deformation. -/
@[expose] def reflectedVertex (ε : ℚ) (n N : ℕ) : Fin n → ℚ :=
  endpointPoint ε (reflectedChoices n N)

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

/-- In the lower half of the reflected path the prefix is the previous path in forward order. -/
theorem reflectedVertex_lower_half_castSucc (N : ℕ) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc = reflectedVertex ε n N i := by
  rw [reflectedVertex, reflectedVertex, endpointPoint_castSucc]
  rfl

/-- In the upper half the prefix is the previous path in reverse order. -/
theorem reflectedVertex_upper_half_castSucc {N : ℕ} (hN : N < 2 ^ (n + 1)) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc =
      reflectedVertex ε n (2 ^ (n + 1) - (N + 1)) i := by
  have h : reflectedChoices (n + 1) N ∘ Fin.castSucc =
      reflectedChoices n (2 ^ (n + 1) - (N + 1)) := funext (choices_castSucc_upper_half hN)
  rw [reflectedVertex, reflectedVertex, endpointPoint_castSucc, h]

/-- The appended lower-half coordinate is the previous final coordinate multiplied by `ε`. -/
theorem reflectedVertex_lower_half_last {N : ℕ} (hN : N < 2 ^ (n + 1)) :
    reflectedVertex ε (n + 2) N (Fin.last (n + 1)) =
      ε * reflectedVertex ε (n + 1) N (Fin.last n) := by
  rw [reflectedVertex, ← Fin.succ_last, endpointPoint_succ, Fin.succ_last,
    choices_last_lower_half hN, ite_eq_right Bool.false_ne_true, lowerEndpoint, ← reflectedVertex,
    reflectedVertex_lower_half_castSucc]

/-- The appended upper-half coordinate is one minus `ε` times the final coordinate
of the reflected prefix. -/
theorem reflectedVertex_upper_half_last {N : ℕ} (hlo : 2 ^ (n + 1) ≤ N) (hhi : N < 2 ^ (n + 2)) :
    reflectedVertex ε (n + 2) N (Fin.last (n + 1)) =
      1 - ε * reflectedVertex ε (n + 1) (2 ^ (n + 2) - (N + 1)) (Fin.last n) := by
  rw [reflectedVertex, ← Fin.succ_last, endpointPoint_succ, Fin.succ_last,
    choices_last_upper_half hlo hhi, ite_eq_left rfl, upperEndpoint, lowerEndpoint, ← reflectedVertex,
    reflectedVertex_upper_half_castSucc hhi]

/-- The reflected vertex at index zero is the origin in every dimension. -/
theorem reflectedVertex_zero (ε : ℚ) (n : ℕ) : reflectedVertex ε n 0 = 0 := by
  symm
  apply eq_endpointPoint_of_eq_bound
  intro i
  simp [reflectedChoices]

/-- Every geometric vertex is covered by the reflected sequence. -/
theorem mem_extremePoints_iff_reflectedVertex (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → ℚ} :
    x ∈ (feasibleSet ε n).extremePoints ℚ ↔ ∃ i : Fin (2 ^ n), reflectedVertex ε n i = x := by
  rw [mem_extremePoints_iff hε₀ hε]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, hi⟩ => ⟨reflectedChoices n i, hi⟩⟩
  obtain ⟨i, hi⟩ := (reflectedChoices_bijective n).2 a
  exact ⟨i, (congrArg (endpointPoint ε) hi).trans ha⟩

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
    rw [ha, hb, reflectedVertex_zero, Pi.zero_apply, reflectedVertex, endpointPoint_zero, hchoice]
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

/-- The last point of the reflected path is the final unit vector. -/
theorem reflectedVertex_terminal (hε : 0 < ε) (hε' : ε < 1 / 2) (n : ℕ) :
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  have hx := endpointPoint_feasible_of_lt_half hε.le hε'
    (reflectedChoices (n + 1) (2 ^ (n + 1) - 1))
  apply (last_eq_one_iff hε hx).mp
  change reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1
  cases n with
  | zero =>
    have hchoice : reflectedChoices 1 1 0 = true := by
      exact choices_last_upper_half (n := 0) (by decide) (by decide)
    simp only [reflectedVertex, show Fin.last 0 = 0 from rfl, endpointPoint_zero,
      show (2 : ℕ) ^ (0 + 1) - 1 = 1 from rfl, hchoice, ↓reduceIte]
  | succ n =>
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow_succ' _ _
    have hp := Nat.two_pow_pos (n + 1)
    have hlo : 2 ^ (n + 1) ≤ 2 ^ (n + 2) - 1 := by omega
    have hhi : 2 ^ (n + 2) - 1 < 2 ^ (n + 2) := by omega
    rw [reflectedVertex_upper_half_last hlo hhi,
      show 2 ^ (n + 2) - (2 ^ (n + 2) - 1 + 1) = 0 by omega, reflectedVertex_zero]
    simp

/-- **Klee–Minty, §4, cube case.** In each positive dimension and for every rational
`0 < ε < 1/2`, the listed points form an increasing edge path from the origin to
the last unit vector and visit every vertex once. -/
theorem reflected_hamiltonian_path (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    (∀ x : Fin (n + 1) → ℚ, x ∈ (feasibleSet ε (n + 1)).extremePoints ℚ ↔
      ∃! k : Fin (2 ^ (n + 1)), reflectedVertex ε (n + 1) k = x) ∧
    (∀ k < 2 ^ (n + 1) - 1,
      Adjacent ε (reflectedVertex ε (n + 1) k) (reflectedVertex ε (n + 1) (k + 1))) ∧
    StrictMono (fun i : Fin (2 ^ (n + 1)) => reflectedVertex ε (n + 1) i (Fin.last n)) ∧
    reflectedVertex ε (n + 1) 0 = 0 ∧
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  refine ⟨?_, fun _ hk => adjacent_reflectedVertex_succ hε₀.le hε hk,
    reflectedVertex_last_strictMono hε₀ hε n, reflectedVertex_zero ε (n + 1),
    reflectedVertex_terminal hε₀ hε n⟩
  intro x
  rw [mem_extremePoints_iff_reflectedVertex hε₀.le hε]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi, fun j hj => reflectedVertex_injective hε₀.le hε _ (hj.trans hi.symm)⟩,
    ExistsUnique.exists⟩

/-- The Gray-code indices parametrize the geometric vertices of the cube. -/
noncomputable def reflectedVertexEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Fin (2 ^ n) ≃ (feasibleSet ε n).extremePoints ℚ := by
  let f (k : Fin (2 ^ n)) : (feasibleSet ε n).extremePoints ℚ :=
    ⟨reflectedVertex ε n k, (mem_extremePoints_iff_reflectedVertex hε₀ hε).mpr ⟨k, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun i j h => reflectedVertex_injective hε₀ hε n (congrArg Subtype.val h), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := (mem_extremePoints_iff_reflectedVertex hε₀ hε).mp hx
  exact ⟨k, Subtype.ext hk⟩

/-- A path as in Klee and Minty, §2, whose vertices strictly increase the
objective. The length counts edges, so a vertex alone has length zero. -/
def IncreasingEdgePath (ε : ℚ) (objective : (Fin n → ℚ) →ₗ[ℚ] ℚ) {k : ℕ}
    (p : Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ i, p i ∈ (feasibleSet ε n).extremePoints ℚ) ∧
    StrictMono (fun i => objective (p i)) ∧
    ∀ i : Fin k, Adjacent ε (p i.castSucc) (p i.succ)

/-- Strict improvement makes the vertex map injective, so an increasing edge
path has at most one edge fewer than the cube has vertices. -/
theorem IncreasingEdgePath.length_le (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {objective : (Fin n → ℚ) →ₗ[ℚ] ℚ} {k : ℕ} {p : Fin (k + 1) → Fin n → ℚ}
    (hp : IncreasingEdgePath ε objective p) : k ≤ 2 ^ n - 1 := by
  let q (i : Fin (k + 1)) := (reflectedVertexEquiv hε₀ hε n).symm ⟨p i, hp.1 i⟩
  have hq : Function.Injective q := by
    intro i j h
    apply hp.2.1.injective
    apply congrArg objective
    exact congrArg Subtype.val ((reflectedVertexEquiv hε₀ hε n).symm.injective h)
  have hcard := Fintype.card_le_of_injective q hq
  simp only [Fintype.card_fin] at hcard
  omega

/-- Klee and Minty, §4, pp. 162–164. The maximum length of an increasing edge
path on this deformed cube, allowing any linear objective, is `2 ^ d - 1`. -/
theorem isGreatest_increasingEdgePath_length (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    IsGreatest {k : ℕ | ∃ (objective : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ)
        (p : Fin (k + 1) → Fin (n + 1) → ℚ), IncreasingEdgePath ε objective p}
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
