module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
public import UWCommons.KleeMinty.FrontierAdapter
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Implementation shim for the pinned Frontier Klee--Minty encoding

This module contains the equations that unfold Frontier's opaque encoding
definitions. The broad `import all` remains confined to this implementation
shim. Downstream geometry uses the stable equations below instead of unfolding
Frontier implementation names itself. It is imported privately by the two
geometric modules that consume those equations and is not reexported by the
Chvátal dictionary boundary.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-- The bit-flip encoding used by Frontier is the xor of adjacent test bits. -/
theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

/-- Frontier numbers its original and slack variables by coordinate and bound. -/
theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

/-- Frontier's pair map agrees with the stable coordinate-pair index. -/
theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u := by
  cases u using Fin.addCases with
  | left i => rw [variablePair_castAdd, pair, Fin.append_left, id]
  | right i => rw [variablePair_natAdd, pair, Fin.append_right, id]

/-- Every encoded bit sign has absolute value one over an ordered field. -/
theorem frontier_bitSign_abs_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 := by
  rw [bitSign]
  split <;> simp

/-- Frontier's reduced-cost encoding is a power of ten times two signs. -/
theorem frontier_cost_eq {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := by
  rfl

end UWCommons.KleeMinty.Chvatal
