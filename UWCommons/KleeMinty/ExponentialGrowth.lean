module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Bornology

/-! # Exponential domination of polynomial bounds -/

public section

open Filter Asymptotics

namespace UWCommons

private theorem eventually_lt_two_pow_sub_one_of_isLittleO {budget : ℕ → ℝ}
    (h : budget =o[atTop] fun n => (2 : ℝ) ^ n) :
    ∀ᶠ n : ℕ in atTop, budget n < ((2 ^ n - 1 : ℕ) : ℝ) := by
  filter_upwards [h.bound (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 2] with n hn htwo
  rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow : (4 : ℝ) ≤ 2 ^ n := by
    calc
      (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) htwo
  rw [Real.norm_eq_abs (budget n), Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)] at hn
  linarith [le_abs_self (budget n)]

/-- Every real polynomial at the natural numbers is eventually below `2 ^ n - 1`. -/
theorem eventually_polynomial_lt_two_pow_sub_one (p : Polynomial ℝ) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hpoly : (fun n : ℕ => p.eval (n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ p.natDegree :=
    (p.isBigO_cobounded_pow_natDegree.mono IsOrderBornology.atTop_le_cobounded).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact eventually_lt_two_pow_sub_one_of_isLittleO
    (hpoly.trans_isLittleO (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p.natDegree
      (show (1 : ℝ) < 2 by norm_num)))

end UWCommons
