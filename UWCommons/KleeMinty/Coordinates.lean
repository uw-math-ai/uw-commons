module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.Normalization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Normalizing Chvátal's Klee–Minty linear program

The lower triangular linear equivalence in this module identifies Chvátal's
formulation (*Linear Programming*, Chapter 4) with the normalized deformed cube at
`ε = 1 / 10`. It takes a weighted prefix sum and divides the coordinate at index
`i` by `100 ^ i`. Both the original variables and the upper-row slacks become
positive multiples of the distances in the coordinate inequalities. The cost
becomes a positive multiple of the last coordinate.

The program data are imported from Samuel Schlesinger's Cslib Frontier development
(Apache 2.0). The geometry is that of the normalized construction associated with
Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*, in
*Inequalities III* (1972), pp. 159–175.
-/

public section

open Finset Matrix Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n : ℕ}

/-- The deformation parameter in Chvátal's normalized coordinates is positive. -/
theorem tenth_pos : (0 : K) < 1 / 10 := by norm_num

/-- The Chvátal deformation parameter is nonnegative. -/
theorem tenth_nonneg : (0 : K) ≤ 1 / 10 := tenth_pos.le

/-- The Chvátal deformation parameter is below the endpoint separation threshold. -/
theorem tenth_lt_half : (1 / 10 : K) < 1 / 2 := by norm_num

/-- Chvátal's original variables in normalized coordinates are scaled lower-bound slacks. -/
theorem original_eq_scale_mul_lowerSlack (x : Fin n → K) (i : Fin n) :
    x i = scale i * (normalize x i - lowerBound (1 / 10) i (normalize x)) := by
  exact (congrFun (denormalize_normalize x) i).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem kleeMintyMatrix_mulVec_eq (x : Fin n → K) (i : Fin n) :
    (kleeMintyMatrix n *ᵥ x) i = x i + 2 * ∑ j ∈ Iio i, 10 ^ ((i : ℕ) - j) * x j := by
  simp only [mulVec, dotProduct, kleeMintyMatrix, Matrix.of_apply]
  have hterm (j : Fin n) :
      (if (j : ℕ) < i then (2 : K) * 10 ^ ((i : ℕ) - j)
        else if (j : ℕ) = i then 1 else 0) * x j =
      (if j ∈ Iio i then 2 * (10 ^ ((i : ℕ) - j) * x j) else 0) + (if j = i then x j else 0) := by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [mem_Iio, h, h.ne, Fin.lt_def.mp h, mul_assoc]
    · simp
    · simp [mem_Iio, h.not_gt, h.ne', (Fin.lt_def.mp h).not_gt, (Fin.lt_def.mp h).ne']
  simp only [hterm, sum_add_distrib, sum_ite_mem, univ_inter, sum_ite_eq', mem_univ,
    ite_true, ← mul_sum]
  exact add_comm _ _

/-- A matrix row is the current accumulated coordinate plus its contribution
from the preceding accumulated coordinate. -/
theorem kleeMintyMatrix_mulVec_normalize (x : Fin n → K) (i : Fin n) :
    (kleeMintyMatrix n *ᵥ x) i =
      scale i * (normalize x i + lowerBound (1 / 10) i (normalize x)) := by
  rw [kleeMintyMatrix_mulVec_eq, mul_add, scale_mul_normalize, weightedPrefix,
    Iic_eq_cons_Iio, sum_cons, Nat.sub_self, pow_zero, one_mul]
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.cases with
    | zero =>
      rw [show Iio (0 : Fin (n + 1)) = ∅ from Iio_bot]
      simp
    | succ i =>
      have hp := weightedPrefix_succ x i
      rw [weightedPrefix, Iic_eq_cons_Iio, sum_cons, Nat.sub_self, pow_zero, one_mul] at hp
      rw [add_left_cancel hp, lowerBound_succ, lowerEndpointOver,
        ← scale_mul_normalize x i.castSucc, Fin.val_succ, scale_succ]
      simp only [Fin.val_castSucc]
      ring

/-- A row slack in Chvátal's linear program is the scaled upper-bound slack. -/
theorem rowSlack_eq_scale_mul_upperSlack (x : Fin n → K) (i : Fin n) :
    kleeMintyRhs n i - (kleeMintyMatrix n *ᵥ x) i =
      scale i * (1 - lowerBound (1 / 10) i (normalize x) - normalize x i) := by
  rw [kleeMintyMatrix_mulVec_normalize]
  change scale i - _ = _
  ring

/-- The feasible region of the imported Klee–Minty matrix program over an ordered field. -/
@[expose] def chvatalFeasibleSet (n : ℕ) : Set (Fin n → K) :=
  {x | 0 ≤ x ∧ kleeMintyMatrix n *ᵥ x ≤ kleeMintyRhs n}

/-- Feasibility in the matrix program is equivalent to the normalized interval constraints. -/
theorem chvatalFeasible_iff (x : Fin n → K) :
    x ∈ chvatalFeasibleSet n ↔ FeasibleOver (1 / 10) (normalize x) := by
  rw [feasible_iff_bounds]
  constructor
  · rintro ⟨hx, hAx⟩ i
    have hlo := hx i
    have hhi := sub_nonneg.mpr (hAx i)
    rw [Pi.zero_apply, original_eq_scale_mul_lowerSlack (i := i) x] at hlo
    rw [rowSlack_eq_scale_mul_upperSlack] at hhi
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hlo (scale_pos i)),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hhi (scale_pos i))⟩
  · intro h
    constructor
    · intro i
      rw [Pi.zero_apply, original_eq_scale_mul_lowerSlack (i := i) x]
      exact mul_nonneg (scale_pos i).le (sub_nonneg.mpr (h i).1)
    · intro i
      apply sub_nonneg.mp
      rw [rowSlack_eq_scale_mul_upperSlack]
      exact mul_nonneg (scale_pos i).le (sub_nonneg.mpr (h i).2)

/-- The linear equivalence maps the entire matrix feasible region onto the normalized cube. -/
theorem normalization_image_feasibleSet :
    normalization (K := K) n '' chvatalFeasibleSet n = feasibleSet (1 / 10) n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (chvatalFeasible_iff x).mp hx
  · intro hy
    refine ⟨denormalize y, (chvatalFeasible_iff _).mpr ?_, normalize_denormalize y⟩
    simpa only [normalize_denormalize, mem_feasibleSet] using hy

/-- The imported objective in dimension `n + 1` is `100 ^ n` times the last normalized coordinate. -/
theorem kleeMintyObj_eq_scale_mul_last (x : Fin (n + 1) → K) :
    kleeMintyObj (n + 1) ⬝ᵥ x = scale n * normalize x (Fin.last n) := by
  calc
    kleeMintyObj (n + 1) ⬝ᵥ x = weightedPrefix x (Fin.last n) := by
      have h : Iic (Fin.last n) = univ := Fin.top_eq_last n ▸ Iic_top
      simp [dotProduct, kleeMintyObj, weightedPrefix, h]
    _ = scale n * normalize x (Fin.last n) := (scale_mul_normalize x (Fin.last n)).symm

end UWCommons.KleeMinty.Chvatal
