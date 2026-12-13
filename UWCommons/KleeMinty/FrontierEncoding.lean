module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import Mathlib.Tactic.NormNum

/-!
# Encoding equations for the pinned Frontier simplex module

Samuel Schlesinger's Cslib Frontier development is licensed under Apache 2.0.
At revision `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`, Frontier's public
dictionary lemmas state coefficients and basis membership in terms of
encoding definitions whose bodies are unexposed. This module uses a local
`import all` to unfold only those public definitions (`flipped`, `var`,
`pair`, `cost`, and `bitSign`). Its exported results use the public
dictionary API, so downstream modules can import them normally.

`Chvatal.vertexDictionary` and `Chvatal.initialDictionary` are UW Commons
names defined in `ChvatalDictionary` with normal public imports. The former
abbreviates Frontier's `KleeMinty.dict`. The latter applies Frontier's
`slackDictionary` to its public Klee–Minty matrix, bounds, and objective.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

private theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u := by
  cases u using Fin.addCases with
  | left i => rw [variablePair_castAdd, pair, Fin.append_left, id]
  | right i => rw [variablePair_natAdd, pair, Fin.append_right, id]

/-- Frontier's explicit reduced cost differs from the indicated power of ten
by two signs. Its variable pair is the corresponding normalized coordinate. -/
theorem abs_objCoeff_eq_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n N : ℕ} {u : Fin (n + n)} (hu : u ∉ (dict n N : Dictionary (Fin (n + n)) K).basis) :
    |(dict n N : Dictionary (Fin (n + n)) K).objCoeff u| = 10 ^ (n - 1 - (variablePair u : ℕ)) := by
  have hu' := fun h => hu (mem_dict_basis.mpr h)
  have hsign (k : ℕ) : |(bitSign N k : K)| = 1 := by
    rw [bitSign]
    split <;> simp
  rw [dict_objCoeff hu', frontier_pair_eq, cost, abs_mul, abs_mul, hsign, hsign,
    mul_one, mul_one, abs_of_nonneg (pow_nonneg (by norm_num : (0 : K) ≤ 10) _)]

end UWCommons.KleeMinty.Chvatal
