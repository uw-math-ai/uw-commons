module

public import Mathlib.Order.Interval.Finset.Fin
public import UWCommons.KleeMinty.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Triangular normalization of Chvátal coordinates

The linear equivalence takes the prefix sum with weights `10 ^ (i - j)` at
index `i`, then divides by `100 ^ i`. Its inverse subtracts one tenth of the
previous normalized coordinate before multiplying by `100 ^ i`. These formulas
apply throughout the ambient space.
-/

public section

open Finset

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K]

open DeformedCube

variable {n : ℕ}

/-- The dilation at the zero-based coordinate `i`. -/
@[expose] def scale (i : ℕ) : K := 100 ^ i

variable [LinearOrder K] [IsStrictOrderedRing K] in
theorem scale_pos (i : ℕ) : 0 < (scale i : K) := by
  exact pow_pos (by norm_num : (0 : K) < 100) i

@[simp] theorem scale_zero : (scale 0 : K) = 1 := pow_zero _

theorem scale_succ (i : ℕ) : (scale (i + 1) : K) = 100 * scale i := by
  rw [scale, pow_succ', ← scale]

/-- The accumulated coordinate before division by the coordinate scale. -/
@[expose] def weightedPrefix (x : Fin n → K) (i : Fin n) : K :=
  ∑ j ∈ Iic i, 10 ^ ((i : ℕ) - j) * x j

@[simp] theorem weightedPrefix_zero (x : Fin (n + 1) → K) :
    weightedPrefix x 0 = x 0 := by
  rw [weightedPrefix, Iic_eq_cons_Iio, sum_cons,
    show Iio (0 : Fin (n + 1)) = ∅ from Iio_bot]
  simp

private theorem Iio_succ_eq_Iic_castSucc (i : Fin n) : Iio i.succ = Iic i.castSucc := by
  rw [← Fin.orderSucc_castSucc, Iio_succ_eq_Iic_of_not_isMax]
  exact not_isMax_iff.mpr ⟨Fin.last n, Fin.castSucc_lt_last i⟩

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

/-- The triangular formula subtracting the previous accumulated coordinate.
It inverts `normalize` under `[CharZero K]`, which makes every scale `100 ^ i` nonzero. -/
@[expose] def denormalize (y : Fin n → K) (i : Fin n) : K :=
  scale i * (y i - lowerBound (1 / 10) i y)

variable [CharZero K]

/-- The coordinate scale is invertible in a field of characteristic zero. -/
theorem scale_ne_zero (i : ℕ) : (scale i : K) ≠ 0 :=
  pow_ne_zero i (by norm_num)

theorem scale_mul_normalize (x : Fin n → K) (i : Fin n) :
    scale i * normalize x i = weightedPrefix x i := by
  rw [normalize, mul_div_cancel₀ _ (scale_ne_zero i)]

omit [CharZero K] in
@[simp] theorem normalize_zero (x : Fin (n + 1) → K) : normalize x 0 = x 0 := by
  simp [normalize]

/-- At the successor coordinate, the previous normalized coordinate enters with factor `1/10`. -/
theorem normalize_succ (x : Fin (n + 1) → K) (i : Fin n) :
    normalize x i.succ = x i.succ / scale i.succ + (1 / 10) * normalize x i.castSucc := by
  simp only [normalize, weightedPrefix_succ, Fin.val_succ, scale_succ, Fin.val_castSucc]
  field_simp [scale_ne_zero i]
  ring

omit [CharZero K] in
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
        mul_div_cancel₀ _ (scale_ne_zero i.succ)]

@[simp] theorem normalize_denormalize (y : Fin n → K) : normalize (denormalize y) = y := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [normalize_succ, ih, denormalize, mul_div_cancel_left₀ _ (scale_ne_zero i.succ),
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

end UWCommons.KleeMinty.Chvatal
