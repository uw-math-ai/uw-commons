module

public import UWCommons.KleeMinty.RealSimplex
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import UWCommons.KleeMinty.FuelBound
import Mathlib.Tactic.NormNum

/-!
# Growth of a simplex-height bound linear in the number of facets

Klee and Minty's consequence of (36), p. 175, for a bound
`Ξ(n - m, n) ≤ γ m * n`. The witness comes from the diagonal class
with `n = 2 * m`.
-/

public section

open Filter

namespace UWCommons.KleeMinty

/-- The diagonal case of the coefficient bound discussed in §8, p. 175.
If `Ξ(n - m, n) ≤ γ m * n`, equation (36) forces
`γ m ≥ (2 ^ m - 1) / (2 * m)` for every `m ≥ 2`. -/
theorem simplexHeight_factor_lower_bound (γ : ℕ → ℝ)
    (hγ : ∀ m n : ℕ, 0 < m → m + 1 < n → (realSimplexHeight (n - m) n : ℝ) ≤ γ m * n)
    {m : ℕ} (hm : 2 ≤ m) : ((2 ^ m - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ γ m := by
  have hheight : ((2 ^ m - 1 : ℕ) : ℝ) ≤ realSimplexHeight m (2 * m) := by
    exact_mod_cast two_pow_sub_one_le_realSimplexHeight m (by omega)
  have hbound := hγ m (2 * m) (by omega) (by omega)
  rw [show 2 * m - m = m by omega, Nat.cast_mul, Nat.cast_ofNat] at hbound
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (div_le_iff₀ (mul_pos (by norm_num) hmpos)).mpr (hheight.trans hbound)

/-- The polynomial consequence of the diagonal bound. A coefficient `γ` in a
bound linear in the standard-form variable count at fixed row count eventually
exceeds every real polynomial in the row count. -/
theorem eventually_polynomial_lt_simplexHeight_factor (γ : ℕ → ℝ)
    (hγ : ∀ m n : ℕ, 0 < m → m + 1 < n → (realSimplexHeight (n - m) n : ℝ) ≤ γ m * n)
    (p : Polynomial ℝ) : ∀ᶠ m : ℕ in atTop, p.eval (m : ℝ) < γ m := by
  filter_upwards [eventually_polynomial_lt_pivot_count (p * (2 * Polynomial.X)),
    eventually_ge_atTop 2] with m hp hm
  apply lt_of_lt_of_le _ (simplexHeight_factor_lower_bound γ hγ hm)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (lt_div_iff₀ (mul_pos (by norm_num) hmpos)).mpr
  exact (show p.eval (m : ℝ) * (2 * (m : ℝ)) < ((2 ^ m - 1 : ℕ) : ℝ) from by
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
      hp)

end UWCommons.KleeMinty
