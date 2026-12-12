module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

/-- The dilation at the zero-based coordinate `i`. -/
@[expose] def scale (i : ℕ) : K := 100 ^ i

theorem scale_pos (i : ℕ) : 0 < (scale i : K) := by
  exact pow_pos (by norm_num : (0 : K) < 100) i

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem scale_zero : (scale 0 : K) = 1 := pow_zero _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scale_succ (i : ℕ) : (scale (i + 1) : K) = 100 * scale i := by
  rw [scale, pow_succ', ← scale]

/-- The accumulated coordinate before division by the coordinate scale. -/
@[expose] def weightedPrefix (x : Fin n → K) (i : Fin n) : K :=
  ∑ j ∈ Iic i, 10 ^ ((i : ℕ) - j) * x j

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem weightedPrefix_zero (x : Fin (n + 1) → K) :
    weightedPrefix x 0 = x 0 := by
  rw [weightedPrefix, Iic_eq_cons_Iio, sum_cons,
    show Iio (0 : Fin (n + 1)) = ∅ from Iio_bot]
  simp

private theorem Iio_succ_eq_Iic_castSucc (i : Fin n) : Iio i.succ = Iic i.castSucc := by
  rw [← Fin.orderSucc_castSucc, Iio_succ_eq_Iic_of_not_isMax]
  exact not_isMax_iff.mpr ⟨Fin.last n, Fin.castSucc_lt_last i⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weightedPrefix_succ (x : Fin (n + 1) → K) (i : Fin n) :
    weightedPrefix x i.succ = x i.succ + 10 * weightedPrefix x i.castSucc := by
  rw [weightedPrefix, Iic_eq_cons_Iio, sum_cons, Nat.sub_self, pow_zero, one_mul,
    Iio_succ_eq_Iic_castSucc, weightedPrefix, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hji : (j : ℕ) ≤ i := by
    exact (show j ≤ i.castSucc from mem_Iic.mp hj)
  rw [show (i.succ : ℕ) - j = (i.castSucc : ℕ) - j + 1 by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega, pow_succ']
  exact mul_assoc _ _ _

/-- The coordinate formula transforming Chvátal points into the normalized model. -/
@[expose] def normalize (x : Fin n → K) (i : Fin n) : K :=
  weightedPrefix x i / scale i

/-- The inverse triangular formula, subtracting the previous accumulated coordinate. -/
@[expose] def denormalize (y : Fin n → K) (i : Fin n) : K :=
  scale i * (y i - lowerBound (1 / 10) i y)

theorem scale_mul_normalize (x : Fin n → K) (i : Fin n) :
    scale i * normalize x i = weightedPrefix x i := by
  rw [normalize, mul_div_cancel₀ _ (scale_pos i).ne']

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem normalize_zero (x : Fin (n + 1) → K) : normalize x 0 = x 0 := by
  simp [normalize]

/-- At the successor coordinate, the previous normalized coordinate enters with factor `1/10`. -/
theorem normalize_succ (x : Fin (n + 1) → K) (i : Fin n) :
    normalize x i.succ = x i.succ / scale i.succ + (1 / 10) * normalize x i.castSucc := by
  have hi := scale_pos (K := K) i
  simp only [normalize, weightedPrefix_succ, Fin.val_succ, scale_succ, Fin.val_castSucc]
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem denormalize_zero (y : Fin (n + 1) → K) : denormalize y 0 = y 0 := by
  simp [denormalize]

/-- At positive indices the inverse is the two-term difference of rescaled coordinates. -/
theorem denormalize_succ (y : Fin (n + 1) → K) (i : Fin n) :
    denormalize y i.succ = scale i.succ * y i.succ - 10 * scale i * y i.castSucc := by
  simp only [denormalize, lowerBound_succ, lowerEndpointOver, Fin.val_succ, scale_succ]
  ring

@[simp] theorem denormalize_normalize (x : Fin n → K) : denormalize (normalize x) = x := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [denormalize, lowerBound_succ, lowerEndpointOver, normalize_succ, add_sub_cancel_right,
        mul_div_cancel₀ _ (scale_pos i.succ).ne']

@[simp] theorem normalize_denormalize (y : Fin n → K) : normalize (denormalize y) = y := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [normalize_succ, ih, denormalize, mul_div_cancel_left₀ _ (scale_pos i.succ).ne',
        lowerBound_succ, lowerEndpointOver, sub_add_cancel]

/-- The normalization acts by a linear equivalence on the entire ambient space. -/
@[expose] def normalization (n : ℕ) : (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun := normalize
  invFun := denormalize
  left_inv := denormalize_normalize
  right_inv := normalize_denormalize
  map_add' x y := by
    funext i
    simp only [normalize, weightedPrefix, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' a x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, normalize, weightedPrefix]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _

@[simp] theorem normalization_apply (x : Fin n → K) : normalization n x = normalize x := rfl

@[simp] theorem normalization_symm_apply (y : Fin n → K) :
    (normalization n).symm y = denormalize y := rfl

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
