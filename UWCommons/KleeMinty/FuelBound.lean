module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import UWCommons.KleeMinty.ChvatalDictionary
import UWCommons.KleeMinty.ExponentialGrowth
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. The exact run equation is supplied
by cslib-frontier's `dantzigRun_kleeMinty`; the polynomial-budget corollary is
proved here. -/

/-!
# Polynomial pivot budgets for the Klee–Minty cube

Chvátal’s presentation of the Klee–Minty example has one inequality row per
coordinate and twice as many variables as rows in standard form. The variables
are the original coordinates and one slack per row. Mathlib’s exponential growth
bound and Cslib Frontier’s
`dantzigRun_kleeMinty` give eventual exhaustion of any polynomial pivot budget
in these two counts along the cube family. This gives the polynomial-budget
consequence of (36) in Klee and Minty's *How Good Is the Simplex Algorithm?*,
§1, p. 159, and §8, pp. 174–175 ([source scan][KleeMinty]).

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Filter Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

open Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem eventually_lt_pivot_count (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d < 2 ^ n - 1 := by
  let p : Polynomial ℝ := Polynomial.C (C : ℝ) * (Polynomial.X + 1) ^ d
  filter_upwards [eventually_polynomial_lt_two_pow_sub_one p] with n hn
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hn
  exact_mod_cast hn

/-- Every pivot budget bounded by `C * (n + 1) ^ d` is exhausted in sufficiently
large dimensions `n`. For real polynomials in the row and variable counts,
see `eventually_bivariate_polynomial_fuel_exhausted`. -/
theorem eventually_polynomial_fuel_exhausted (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f ≤ C * (n + 1) ^ d,
      dictionaryRun (initialDictionary (K := K) n) f = .outOfFuel (Chvatal.indexedDictionary n f) := by
  filter_upwards [eventually_lt_pivot_count C d] with n hn f hf
  exact (dantzigRun_kleeMinty n f).trans (ite_eq_left (hf.trans_lt hn))

/-- For any natural coefficient and exponent, some positive-dimensional cube
exhausts every pivot budget up to that monomial in the dimension plus one. -/
theorem polynomial_fuel_exhausted (C d : ℕ) :
    ∃ n > 0, ∀ f ≤ C * (n + 1) ^ d,
      dictionaryRun (initialDictionary (K := K) n) f = .outOfFuel (Chvatal.indexedDictionary n f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_polynomial_fuel_exhausted (K := K) C d)
  exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩

private theorem eval_sizePolynomial (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 2 * Polynomial.X] p).eval x =
      p.eval ![x, 2 * x] := by
  change Polynomial.evalRingHom x (MvPolynomial.eval₂Hom Polynomial.C _ p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hf : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  have hg : (fun i : Fin 2 => Polynomial.evalRingHom x (![Polynomial.X, 2 * Polynomial.X] i)) =
      ![x, 2 * x] := by
    funext i
    fin_cases i <;> simp
  rw [hf, hg]
  rfl

/-- Every real polynomial in the row and variable counts underestimates the
exact pivot count in all sufficiently large dimensions. -/
theorem eventually_bivariate_polynomial_fuel_exhausted (p : MvPolynomial (Fin 2) ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let budget := p.eval ![(n : ℝ), 2 * (n : ℝ)]
      budget < ((2 ^ n - 1 : ℕ) : ℝ) ∧
        ∀ f : ℕ, (f : ℝ) ≤ budget →
          dictionaryRun (initialDictionary (K := K) n) f = .outOfFuel (Chvatal.indexedDictionary n f) := by
  let q := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 2 * Polynomial.X] p
  filter_upwards [eventually_polynomial_lt_two_pow_sub_one q] with n hn
  rw [eval_sizePolynomial] at hn
  refine ⟨hn, fun f hf => ?_⟩
  have hlt : f < 2 ^ n - 1 := by exact_mod_cast hf.trans_lt hn
  exact (dantzigRun_kleeMinty n f).trans (ite_eq_left hlt)

/-- Any real polynomial in the number of rows and the number of variables
(including slacks) underestimates the exact pivot count on some positive-dimensional
Chvátal cube. Every natural budget it allows is exhausted on that instance. -/
theorem bivariate_polynomial_fuel_exhausted (p : MvPolynomial (Fin 2) ℝ) :
    ∃ n : ℕ, 0 < n ∧
      let budget := p.eval ![(n : ℝ), 2 * (n : ℝ)]
      budget < ((2 ^ n - 1 : ℕ) : ℝ) ∧
        ∀ f : ℕ, (f : ℝ) ≤ budget →
          dictionaryRun (initialDictionary (K := K) n) f = .outOfFuel (Chvatal.indexedDictionary n f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_bivariate_polynomial_fuel_exhausted (K := K) p)
  exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩

end UWCommons.KleeMinty
