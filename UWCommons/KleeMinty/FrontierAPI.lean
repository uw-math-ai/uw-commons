module

public import UWCommons.KleeMinty.FrontierAdapter
public import UWCommons.KleeMinty.FacetIndex
import Mathlib.Tactic.NormNum

/-!
# Stable equations for the pinned Frontier simplex module

Samuel Schlesinger's Cslib Frontier development is licensed under Apache 2.0.
At revision `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`, Frontier's public
dictionary lemmas state coefficients and basis membership in terms of
encoding definitions whose bodies are unexposed. `FrontierAdapter` unfolds
those definitions once and exports stable equations. This module adds the
reduced-cost magnitude theorem. Downstream modules import `FrontierEncoding`
and use only these public APIs.

`Chvatal.vertexDictionary` and `Chvatal.initialDictionary` are UW Commons
names defined in `ChvatalDictionary` with normal public imports. The former
abbreviates Frontier's `KleeMinty.dict`. The latter applies Frontier's
`slackDictionary` to its public Klee–Minty matrix, bounds, and objective.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-- Frontier's explicit reduced cost differs from the indicated power of ten
by two signs. Its variable pair is the corresponding normalized coordinate. -/
theorem abs_objCoeff_eq_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n N : ℕ} {u : Fin (n + n)} (hu : u ∉ (dict n N : Dictionary (Fin (n + n)) K).basis) :
    |(dict n N : Dictionary (Fin (n + n)) K).objCoeff u| = 10 ^ (n - 1 - (variablePair u : ℕ)) := by
  have hu' := fun h => hu (mem_dict_basis.mpr h)
  rw [dict_objCoeff hu', frontier_pair_eq, frontier_cost_eq, abs_mul, abs_mul,
    frontier_bitSign_abs_eq_one, frontier_bitSign_abs_eq_one,
    mul_one, mul_one, abs_of_nonneg (pow_nonneg (by norm_num : (0 : K) ≤ 10) _)]

end UWCommons.KleeMinty.Chvatal
