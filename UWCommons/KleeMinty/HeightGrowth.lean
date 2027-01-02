module

public import UWCommons.KleeMinty.RealSimplexBounds
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import UWCommons.KleeMinty.ExponentialGrowth
import Mathlib.Tactic.NormNum
import Init.Omega

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Growth of a simplex-height bound linear in the number of facets

Klee and Minty's consequence of (36), p. 175, for a bound
`Ξ(n - m, n) ≤ γ m * n` for all `n > m + 1`. In their discussion
`m` counts standard-form equality rows and `n` counts nonnegative variables.
At `n = 2 * m` and `m ≥ 2`, (36) forces the coefficient of any such bound
to be at least `(2 ^ m - 1) / (2 * m)`. Every polynomial coefficient
therefore fails on the diagonal for all sufficiently large `m`.
-/

public section

open Filter UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty

private theorem diagonal_simplexHeight_lower_bound {m : ℕ} (hm : 0 < m) :
    ((2 ^ m - 1 : ℕ) : ℝ) ≤ realSimplexHeight m (2 * m) := by
  exact_mod_cast two_pow_sub_one_le_realSimplexHeight m hm

private theorem diagonal_simplexHeight_upper_bound {γ : ℕ → ℝ} {m : ℕ}
    (hγ : (realSimplexHeight (2 * m - m) (2 * m) : ℝ) ≤ γ m * ((2 * m : ℕ) : ℝ)) :
    (realSimplexHeight m (2 * m) : ℝ) ≤ γ m * (2 * (m : ℝ)) := by
  simpa only [show 2 * m - m = m by omega, Nat.cast_mul, Nat.cast_ofNat] using hγ

/-- The diagonal case of the coefficient bound discussed in §8, p. 175.
If `Ξ(n - m, n) ≤ γ m * n`, equation (36) forces
`γ m ≥ (2 ^ m - 1) / (2 * m)` for every `m ≥ 2`. -/
theorem simplexHeight_factor_lower_bound (γ : ℕ → ℝ)
    (hγ : ∀ m n : ℕ, 2 ≤ m → m + 1 < n → (realSimplexHeight (n - m) n : ℝ) ≤ γ m * n)
    {m : ℕ} (hm : 2 ≤ m) : ((2 ^ m - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ γ m := by
  have hheight := diagonal_simplexHeight_lower_bound (m := m) (by omega)
  have hbound := diagonal_simplexHeight_upper_bound (hγ m (2 * m) hm (by omega))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (div_le_iff₀ (mul_pos (by norm_num) hmpos)).mpr (hheight.trans hbound)

/-- Every polynomial coefficient fails on the diagonal classes even for
the symmetric rule, which requires strict choices in both directions.
The lower bound is witnessed by runs between global extrema. -/
theorem eventually_polynomial_fails_diagonal_symmetricSimplexHeight_bound (p : Polynomial ℝ) :
    ∀ᶠ m : ℕ in atTop,
      p.eval (m : ℝ) * (2 * (m : ℝ)) < (realSymmetricSimplexHeight m (2 * m) : ℝ) := by
  filter_upwards [eventually_polynomial_lt_two_pow_sub_one (p * (2 * Polynomial.X)),
    eventually_ge_atTop 1] with m hp hm
  have hheight : ((2 ^ m - 1 : ℕ) : ℝ) ≤ realSymmetricSimplexHeight m (2 * m) := by
    exact_mod_cast two_pow_sub_one_le_realSymmetricSimplexHeight m (by omega)
  exact (by simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
    hp : p.eval (m : ℝ) * (2 * (m : ℝ)) < ((2 ^ m - 1 : ℕ) : ℝ)).trans_le hheight

/-- Every polynomial coefficient fails on the diagonal classes, for all
sufficiently large row counts. The simplex height allows ties, and the
symmetric cube witness gives the same obstruction with strict choices. -/
theorem eventually_polynomial_fails_diagonal_simplexHeight_bound (p : Polynomial ℝ) :
    ∀ᶠ m : ℕ in atTop,
      p.eval (m : ℝ) * (2 * (m : ℝ)) < (realSimplexHeight m (2 * m) : ℝ) := by
  filter_upwards [eventually_polynomial_fails_diagonal_symmetricSimplexHeight_bound p] with m hm
  exact hm.trans_le (by exact_mod_cast realSymmetricSimplexHeight_le_realSimplexHeight (d := m))

/-- The worst-case bound discussed in §8, p. 175, cannot hold with a
polynomial coefficient in the row count. The counterexamples already occur
when the number of standard-form variables is twice the number of rows. -/
theorem not_polynomial_simplexHeight_bound (p : Polynomial ℝ) :
    ¬ ∀ m n : ℕ, 2 ≤ m → m + 1 < n →
      (realSimplexHeight (n - m) n : ℝ) ≤ p.eval (m : ℝ) * (n : ℝ) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_polynomial_fails_diagonal_simplexHeight_bound p)
  let m := max N 2
  have hm : 2 ≤ m := le_max_right _ _
  have hdiag := diagonal_simplexHeight_upper_bound (γ := fun k => p.eval (k : ℝ))
    (m := m) (h m (2 * m) hm (by omega))
  exact (hN m (le_max_left _ _)).not_ge hdiag

/-- If a coefficient `γ` gives the proposed bound linear in the standard-form
variable count at fixed row count, it eventually exceeds every real
polynomial in the row count. The stated height allows ties. Bounding the
symmetric height instead yields the same conclusion by
`eventually_polynomial_fails_diagonal_symmetricSimplexHeight_bound`. -/
theorem eventually_polynomial_lt_simplexHeight_factor (γ : ℕ → ℝ)
    (hγ : ∀ m n : ℕ, 2 ≤ m → m + 1 < n → (realSimplexHeight (n - m) n : ℝ) ≤ γ m * n)
    (p : Polynomial ℝ) : ∀ᶠ m : ℕ in atTop, p.eval (m : ℝ) < γ m := by
  filter_upwards [eventually_polynomial_fails_diagonal_simplexHeight_bound p,
    eventually_ge_atTop 2] with m hp hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbound := diagonal_simplexHeight_upper_bound (hγ m (2 * m) hm (by omega))
  exact (mul_lt_mul_iff_left₀ (mul_pos (by norm_num) hmpos)).mp (hp.trans_le hbound)

end UWCommons.KleeMinty
