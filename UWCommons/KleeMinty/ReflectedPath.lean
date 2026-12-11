module

public import UWCommons.KleeMinty.Simplex
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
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

This module verifies that recursion for the endpoint choices encoded by
Cslib Frontier's dictionary index. For every rational `0 < ε < 1/2` the
result is a Hamiltonian path of strictly increasing final coordinate.
At `ε = 1/10` its points are exactly the projected Dantzig iterates.
-/

public section

open Set
open Cslib.Algorithms.Lean.Simplex.KleeMinty (flipped)

namespace UWCommons.KleeMinty

open DeformedCube

variable {ε δ : ℚ} {n : ℕ}

private theorem endpointPoint_castSucc (a : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPoint ε a i.castSucc = endpointPoint ε (a ∘ Fin.castSucc) i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, endpointPoint_zero, endpointPoint_zero]
      rfl
    | succ i ih =>
      rw [Fin.castSucc_succ, endpointPoint_succ, endpointPoint_succ]
      simp only [Function.comp_apply, Fin.castSucc_succ, ih]

private theorem lowerEndpoint_lt_upperEndpoint_of_two (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : ℚ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    lowerEndpoint ε a < upperEndpoint ε b := by
  have ha' : ε * a ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hε₀
  have hb' : ε * b ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hε₀
  change ε * a < 1 - ε * b
  linarith

/-- For endpoint points the strict order at a given coordinate is independent of the positive
deformation parameter. The lower branch preserves the preceding order, and the upper branch
reverses it. -/
theorem endpointPoint_lt_iff_of_deformation
    (hε₀ : 0 < ε) (hε : ε < 1 / 2) (hδ₀ : 0 < δ) (hδ : δ < 1 / 2)
    (a b : Fin n → Bool) (i : Fin n) :
    endpointPoint ε a i < endpointPoint ε b i ↔ endpointPoint δ a i < endpointPoint δ b i := by
  have step {η : ℚ} (hη₀ : 0 < η) (hη : η < 1 / 2) {m : ℕ} (a b : Fin (m + 1) → Bool)
      (j : Fin m) (ha : a j.succ = false) (hb : b j.succ = true) :
      endpointPoint η a j.succ < endpointPoint η b j.succ := by
    rw [endpointPoint_succ, endpointPoint_succ, ha, hb, ite_eq_right Bool.false_ne_true,
      ite_eq_left rfl]
    exact lowerEndpoint_lt_upperEndpoint_of_two hη₀.le hη
      (endpointPoint_mem_unitInterval_of_lt_half hη₀.le hη a j.castSucc)
      (endpointPoint_mem_unitInterval_of_lt_half hη₀.le hη b j.castSucc)
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction generalizing a b with
    | zero => simp only [endpointPoint_zero]
    | succ i ih =>
      rcases ha : a i.succ with _ | _ <;> rcases hb : b i.succ with _ | _
      · simpa only [endpointPoint_succ, ha, hb, Bool.false_eq_true, ite_false,
          lowerEndpoint, mul_lt_mul_iff_of_pos_left hε₀, mul_lt_mul_iff_of_pos_left hδ₀] using ih a b
      · exact iff_of_true (step hε₀ hε a b i ha hb) (step hδ₀ hδ a b i ha hb)
      · exact iff_of_false (step hε₀ hε b a i hb ha).not_gt (step hδ₀ hδ b a i hb ha).not_gt
      · simpa only [endpointPoint_succ, ha, hb, ↓reduceIte, upperEndpoint, lowerEndpoint,
          sub_lt_sub_iff_left, mul_lt_mul_iff_of_pos_left hε₀, mul_lt_mul_iff_of_pos_left hδ₀] using ih b a

/-- The vertex in the reflected order at index `N`, with arbitrary rational deformation. -/
def reflectedVertex (ε : ℚ) (n N : ℕ) : Fin n → ℚ :=
  endpointPoint ε (Chvatal.choices n N)

/-- At a lower-half index, the new endpoint choice is lower. -/
theorem choices_last_lower_half {N : ℕ} (hN : N < 2 ^ n) :
    Chvatal.choices (n + 1) N (Fin.last n) = false := by
  have hN' := hN.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
  simp [Chvatal.choices, flipped, Nat.testBit_lt_two_pow hN, Nat.testBit_lt_two_pow hN']

/-- At an upper-half index, the new endpoint choice is upper. -/
theorem choices_last_upper_half {N : ℕ} (hlo : 2 ^ n ≤ N) (hhi : N < 2 ^ (n + 1)) :
    Chvatal.choices (n + 1) N (Fin.last n) = true := by
  simp [Chvatal.choices, flipped, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo hhi,
    Nat.testBit_lt_two_pow hhi]

private theorem choices_castSucc_upper_half {N : ℕ} (hN : N < 2 ^ (n + 1)) (i : Fin n) :
    Chvatal.choices (n + 1) N i.castSucc = Chvatal.choices n (2 ^ (n + 1) - (N + 1)) i := by
  simp only [Chvatal.choices, flipped, Fin.val_castSucc, Nat.testBit_two_pow_sub_succ hN,
    show (i : ℕ) < n + 1 by omega, show (i : ℕ) + 1 < n + 1 by omega, decide_true, Bool.true_and]
  cases N.testBit i <;> cases N.testBit (i + 1) <;> rfl

/-- In the lower half of the reflected path the prefix is the previous path in forward order. -/
theorem reflectedVertex_lower_half_castSucc (N : ℕ) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc = reflectedVertex ε n N i := by
  rw [reflectedVertex, reflectedVertex, endpointPoint_castSucc]
  rfl

/-- In the upper half the prefix is the previous path in reverse order. -/
theorem reflectedVertex_upper_half_castSucc {N : ℕ} (hN : N < 2 ^ (n + 1)) (i : Fin n) :
    reflectedVertex ε (n + 1) N i.castSucc =
      reflectedVertex ε n (2 ^ (n + 1) - (N + 1)) i := by
  have h : Chvatal.choices (n + 1) N ∘ Fin.castSucc =
      Chvatal.choices n (2 ^ (n + 1) - (N + 1)) := funext (choices_castSucc_upper_half hN)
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

/-- At the Chvátal deformation, the reflected order is the normalized dictionary order. -/
theorem reflectedVertex_eq_dantzig_vertex {N : ℕ} (hN : N < 2 ^ n) :
    reflectedVertex (1 / 10) n N = Chvatal.vertex n N :=
  (Chvatal.vertex_eq_endpointPoint hN).symm

/-- The reflected vertex at index zero is the origin in every dimension. -/
theorem reflectedVertex_zero (ε : ℚ) (n : ℕ) : reflectedVertex ε n 0 = 0 := by
  symm
  apply eq_endpointPoint_of_eq_bound
  intro i
  simp [Chvatal.choices, flipped]

/-- Every geometric vertex is covered by the reflected sequence. -/
theorem mem_extremePoints_iff_reflectedVertex (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → ℚ} :
    x ∈ (feasibleSet ε n).extremePoints ℚ ↔ ∃ i : Fin (2 ^ n), reflectedVertex ε n i = x := by
  rw [mem_extremePoints_iff hε₀ hε]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, hi⟩ => ⟨Chvatal.choices n i, hi⟩⟩
  obtain ⟨i, hi⟩ := (Chvatal.choices_bijective n).2 a
  exact ⟨i, (congrArg (endpointPoint ε) hi).trans ha⟩

theorem reflectedVertex_injective (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Function.Injective (fun i : Fin (2 ^ n) => reflectedVertex ε n i) := by
  intro a b h
  exact (Chvatal.choices_bijective n).1 (endpointPoint_injective_of_lt_half hε₀ hε n h)

/-- Consecutive reflected vertices are joined by a geometric edge for every allowed deformation. -/
theorem adjacent_reflectedVertex_succ (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {N : ℕ}
    (hN : N < 2 ^ n - 1) : Adjacent ε (reflectedVertex ε n N) (reflectedVertex ε n (N + 1)) := by
  obtain ⟨r, s, _, hp, _⟩ := Chvatal.dantzigStep_edge hN
  have htenth₀ : (0 : ℚ) ≤ 1 / 10 := by norm_num
  have htenth : (1 / 10 : ℚ) < 1 / 2 := by norm_num
  have hedge := Chvatal.adjacency_of_dantzigStep hN hp
  rw [← reflectedVertex_eq_dantzig_vertex (by omega : N < 2 ^ n),
    ← reflectedVertex_eq_dantzig_vertex (by omega : N + 1 < 2 ^ n)] at hedge
  exact (adjacent_endpointPoint_iff hε₀ hε _ _).mpr
    ((adjacent_endpointPoint_iff htenth₀ htenth _ _).mp hedge)

/-- The last coordinate strictly increases along the entire reflected path. -/
theorem reflectedVertex_last_strictMono (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    StrictMono (fun i : Fin (2 ^ (n + 1)) => reflectedVertex ε (n + 1) i (Fin.last n)) := by
  intro a b hab
  apply (endpointPoint_lt_iff_of_deformation hε₀ hε (by norm_num : (0 : ℚ) < 1 / 10)
    (by norm_num) (Chvatal.choices (n + 1) a) (Chvatal.choices (n + 1) b) (Fin.last n)).mpr
  change reflectedVertex (1 / 10) (n + 1) a (Fin.last n) < reflectedVertex (1 / 10) (n + 1) b (Fin.last n)
  rw [reflectedVertex_eq_dantzig_vertex a.isLt, reflectedVertex_eq_dantzig_vertex b.isLt]
  exact Chvatal.vertex_last_lt_of_lt hab b.isLt

/-- The last point of the reflected path is the final unit vector. -/
theorem reflectedVertex_terminal (hε : 0 < ε) (hε' : ε < 1 / 2) (n : ℕ) :
    reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  have hx := endpointPoint_feasible_of_lt_half hε.le hε'
    (Chvatal.choices (n + 1) (2 ^ (n + 1) - 1))
  apply (last_eq_one_iff hε hx).mp
  change reflectedVertex ε (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1
  cases n with
  | zero =>
    have hchoice : Chvatal.choices 1 1 0 = true := by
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

end UWCommons.KleeMinty
