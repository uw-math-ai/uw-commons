module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import UWCommons.KleeMinty.ChvatalDictionary
public import UWCommons.KleeMinty.RealSimplex
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Bornology

/-!
# Polynomial pivot budgets for the Klee–Minty cube

Chvátal’s presentation of the Klee–Minty example has one inequality row per
coordinate and twice as many variables as rows in standard form. The variables
are the original coordinates and one slack per row. Mathlib’s exponential growth
bound and Cslib Frontier’s
`dantzigRun_kleeMinty` give eventual exhaustion of any polynomial pivot budget
in these two counts along the cube family. This gives the polynomial-budget
consequence of (36) in Klee and Minty's *How Good Is the Simplex Algorithm?*,
§8, pp. 174–175 ([source scan][KleeMinty]). The class-height result below
uses the diagonal `n = 2 * m` in the paper's proposed bound
`Ξ(n - m, n) ≤ γ(m) * n`.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Filter Asymptotics Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

open Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem eventually_lt_pivot_count_of_isLittleO {budget : ℕ → ℝ}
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

private theorem eventually_lt_pivot_count (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d < 2 ^ n - 1 := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (show (1 : ℝ) < 2 by norm_num)).const_mul_left (C : ℝ)
  have hshift : (fun n : ℕ => (C : ℝ) * ((n : ℝ) + 1) ^ d) =o[atTop]
      fun n => (2 : ℝ) ^ n := by
    have hs := (h.comp_tendsto (tendsto_add_atTop_nat 1)).const_mul_right
      (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    change (fun n : ℕ => (C : ℝ) * (↑(n + 1) : ℝ) ^ d) =o[atTop]
      (fun n : ℕ => (1 / 2 : ℝ) * 2 ^ (n + 1)) at hs
    have hexp (n : ℕ) : (1 / 2 : ℝ) * 2 ^ (n + 1) = 2 ^ n := by rw [pow_succ]; ring
    simpa only [Nat.cast_add, Nat.cast_one, hexp] using hs
  filter_upwards [eventually_lt_pivot_count_of_isLittleO hshift] with n hn
  exact_mod_cast hn

/-- Every polynomial pivot budget is exhausted in all sufficiently large dimensions. -/
theorem eventually_polynomial_fuel_exhausted (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f ≤ C * (n + 1) ^ d,
      (initialDictionary (K := K) n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  filter_upwards [eventually_lt_pivot_count C d] with n hn f hf
  exact (dantzigRun_kleeMinty n f).trans (ite_eq_left (hf.trans_lt hn))

/-- For any natural coefficient and exponent, some positive-dimensional cube
exhausts every pivot budget up to that monomial in the dimension plus one. -/
theorem polynomial_fuel_exhausted (C d : ℕ) :
    ∃ n > 0, ∀ f ≤ C * (n + 1) ^ d,
      (initialDictionary (K := K) n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_polynomial_fuel_exhausted (K := K) C d)
  exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩

/-- Every real polynomial in the dimension is eventually below the cube's pivot count. -/
theorem eventually_polynomial_lt_pivot_count (p : Polynomial ℝ) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hpoly : (fun n : ℕ => p.eval (n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ p.natDegree :=
    (p.isBigO_cobounded_pow_natDegree.mono IsOrderBornology.atTop_le_cobounded).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact eventually_lt_pivot_count_of_isLittleO
    (hpoly.trans_isLittleO (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p.natDegree
      (show (1 : ℝ) < 2 by norm_num)))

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
          (initialDictionary (K := K) n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  let q := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 2 * Polynomial.X] p
  filter_upwards [eventually_polynomial_lt_pivot_count q] with n hn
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
          (initialDictionary (K := K) n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_bivariate_polynomial_fuel_exhausted (K := K) p)
  exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩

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
