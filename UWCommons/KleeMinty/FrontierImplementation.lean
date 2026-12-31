module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import Mathlib.Tactic.NormNum

/-!
# Implementation equations for the pinned Frontier Klee–Minty module

This implementation shim is the only place where UW Commons unfolds the
`@[expose]` definitions of the pinned Cslib Frontier implementation. The
public `FrontierAdapter` module exports the named equations below and keeps
this implementation import out of downstream geometry modules. Cslib Frontier
is Samuel Schlesinger's Apache 2.0 contribution at revision
`3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`.
The broad `import all` is deliberately confined to this five-equation shim
because the upstream module does not expose these definition bodies to an
ordinary import.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

theorem frontier_flipped_eq_impl (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

theorem frontier_var_eq_impl {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

theorem frontier_pair_eq_impl {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u := by
  cases u using Fin.addCases with
  | left i => rw [variablePair_castAdd, pair, Fin.append_left, id]
  | right i => rw [variablePair_natAdd, pair, Fin.append_right, id]

theorem frontier_bitSign_abs_eq_one_impl {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 := by
  rw [bitSign]
  split <;> simp

theorem frontier_cost_eq_impl {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := by
  rfl

end UWCommons.KleeMinty.Chvatal
