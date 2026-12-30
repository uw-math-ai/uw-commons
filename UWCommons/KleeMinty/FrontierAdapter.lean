module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import Mathlib.Tactic.NormNum

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module intentionally keeps the bodies of its encoding
definitions unexposed. This module is the single implementation adapter that
reads those bodies and exports equations with names stable for UW Commons
clients. Geometry imports the equations, rather than depending on Frontier's
representation details.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-- The pinned Frontier Gray-bit definition in endpoint-choice coordinates. -/
theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

/-- The pinned Frontier variable pair in the ordinary sum indexing. -/
theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

/-- Frontier's variable-pair index is the normalized-coordinate index. -/
theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u := by
  cases u using Fin.addCases with
  | left i => rw [variablePair_castAdd, pair, Fin.append_left, id]
  | right i => rw [variablePair_natAdd, pair, Fin.append_right, id]

/-- Every Frontier bit sign has unit absolute value over an ordered field. -/
theorem frontier_bitSign_abs_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 := by
  rw [bitSign]
  split <;> simp

/-- The reduced-cost factorization used by the normalized-coordinate adapter. -/
theorem frontier_cost_eq {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := by
  rfl

end UWCommons.KleeMinty.Chvatal
