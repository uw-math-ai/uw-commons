module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import UWCommons.KleeMinty.DictionaryBasis
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial pivot budgets for the Klee–Minty cube

The cube witness from Klee and Minty, §8, equation (36), has one original
variable and one row per coordinate. With slacks included it has twice as many
variables as rows. The exponential run therefore exceeds every polynomial
budget in the dimension, hence every polynomial budget in these row and
variable counts along this family. The proof combines Mathlib's bound of a
power by an exponential with Cslib Frontier's `dantzigRun_kleeMinty`.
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

/-- Any real polynomial in the number of rows and the number of variables
(including slacks) underestimates the exact pivot count on some positive-dimensional
Chvátal cube. Every natural budget it allows is exhausted on that instance. -/
theorem bivariate_polynomial_fuel_exhausted (p : MvPolynomial (Fin 2) ℝ) :
    ∃ n : ℕ, 0 < n ∧
      let budget := p.eval ![(n : ℝ), 2 * (n : ℝ)]
      budget < ((2 ^ n - 1 : ℕ) : ℝ) ∧
        ∀ f : ℕ, (f : ℝ) ≤ budget →
          (initialDictionary n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  classical
  let A : ℝ := ∑ m ∈ p.support, |p.coeff m|
  let C : ℕ := 2 ^ p.totalDegree * Nat.ceil A
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_pivot_count C p.totalDegree)
  let n := N + 1
  let size : Fin 2 → ℝ := ![(n : ℝ), 2 * (n : ℝ)]
  let M : ℝ := 2 * ((n : ℝ) + 1)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hsize (i : Fin 2) : 0 ≤ size i ∧ size i ≤ M := by
    fin_cases i <;> dsimp [size, M] <;> constructor <;> linarith
  have hbound : p.eval size ≤ (C : ℝ) * ((n : ℝ) + 1) ^ p.totalDegree := by
    rw [MvPolynomial.eval_eq]
    calc
      _ ≤ ∑ m ∈ p.support, |p.coeff m| * M ^ p.totalDegree := by
        apply Finset.sum_le_sum
        intro m hm
        have hprod : (∏ i ∈ m.support, size i ^ m i) ≤ M ^ p.totalDegree := by
          calc
            _ ≤ ∏ i ∈ m.support, M ^ m i := Finset.prod_le_prod₀
              (fun i _ => pow_nonneg (hsize i).1 _)
              (fun i _ => pow_le_pow_left₀ (hsize i).1 (hsize i).2 _)
            _ = M ^ (m.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ _ := pow_le_pow_right₀ hM (MvPolynomial.le_totalDegree hm)
        have hnonneg := Finset.prod_nonneg (s := m.support)
          (fun i _ => pow_nonneg (hsize i).1 (m i))
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) hnonneg).trans
          (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
      _ = A * M ^ p.totalDegree := (Finset.sum_mul ..).symm
      _ ≤ (C : ℝ) * ((n : ℝ) + 1) ^ p.totalDegree := by
        have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil A)
          (pow_nonneg (zero_le_one.trans hM) p.totalDegree)
        simpa only [C, M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc,
          mul_left_comm] using hceil
  have hcount : (C : ℝ) * ((n : ℝ) + 1) ^ p.totalDegree < ((2 ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hN n (Nat.le_succ N)
  have hbudget := hbound.trans_lt hcount
  refine ⟨n, Nat.succ_pos N, hbudget, fun f hf => ?_⟩
  have hlt : f < 2 ^ n - 1 := by exact_mod_cast hf.trans_lt hbudget
  exact (dantzigRun_kleeMinty n f).trans (ite_eq_left hlt)

end UWCommons.KleeMinty
