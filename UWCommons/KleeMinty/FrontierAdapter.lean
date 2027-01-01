module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import Mathlib.Tactic.Ring

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed to an ordinary import. This adapter unfolds those definitions once
with a private `import all`, then exports only the equations used by the
normalized geometric development.
Dictionary fields and operations are used directly at their Frontier types.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-! Encoding equations needed by the normalized coordinate and trajectory APIs. -/

theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u := by
  cases u using Fin.addCases with
  | left i => rw [variablePair_castAdd, pair, Fin.append_left, id]
  | right i => rw [variablePair_natAdd, pair, Fin.append_right, id]

theorem frontier_bitSign_abs_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 := by
  rw [bitSign]
  split <;> simp

theorem frontier_cost_eq {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := by
  rfl

end UWCommons.KleeMinty.Chvatal
