module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import UWCommons.KleeMinty.DictionaryBasis
public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial pivot budgets for the Klee–Minty cube

The cube witness from Klee and Minty, §8, equation (36), has one original
variable and one row per coordinate. With slacks included it has twice as many
variables as rows. The exponential run therefore exceeds every polynomial
budget in the dimension, hence every polynomial budget in these row and
variable counts along this family.
-/

public section

open Filter Asymptotics Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

private theorem eventually_lt_pivot_count (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d < 2 ^ n - 1 := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (show (1 : ℝ) < 2 by norm_num)).const_mul_left (C : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.def (show (0 : ℝ) < 1 / 8 by norm_num))
  refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
  have hb := hN (n + 1) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ] at hb
  have hreal : (4 : ℝ) * (C * ((n : ℝ) + 1) ^ d) ≤ 2 ^ n := by
    push_cast at hb
    linarith only [hb]
  have hnat : 4 * (C * (n + 1) ^ d) ≤ 2 ^ n := by exact_mod_cast hreal
  have ht := Nat.one_lt_two_pow (n := n) (by omega)
  omega

/-- Every polynomial pivot budget is exhausted in all sufficiently large dimensions. -/
theorem eventually_polynomial_fuel_exhausted (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f ≤ C * (n + 1) ^ d,
      (initialDictionary n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  filter_upwards [eventually_lt_pivot_count C d] with n hn f hf
  exact (dantzigRun_kleeMinty n f).trans (ite_eq_left (hf.trans_lt hn))

/-- For any natural coefficient and exponent, some positive-dimensional cube
exhausts every pivot budget up to that monomial in the dimension plus one. -/
theorem polynomial_fuel_exhausted (C d : ℕ) :
    ∃ n > 0, ∀ f ≤ C * (n + 1) ^ d,
      (initialDictionary n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_polynomial_fuel_exhausted C d)
  exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩

end UWCommons.KleeMinty
