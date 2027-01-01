module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Implementation shim for the pinned Frontier Klee--Minty encoding

This module is the only place where UW Commons unfolds Frontier's opaque
encoding definitions. Its public equations are re-exported by ordinary UW
Commons imports, while the broad `import all` remains confined to this
implementation shim. Downstream geometry uses the stable equations below
instead of unfolding Frontier implementation names itself.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-- Frontier's slack-start dictionary for the Chvátal program. -/
abbrev frontierSlackDictionary {K : Type*} [Field K] (n : ℕ) :
    Cslib.Algorithms.Lean.Simplex.Dictionary (Fin (n + n)) K :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

/-- Frontier's closed-form dictionary at an indexed Klee--Minty vertex. -/
abbrev frontierIndexedDictionary {K : Type*} [Field K] (n N : ℕ) :
    Cslib.Algorithms.Lean.Simplex.Dictionary (Fin (n + n)) K :=
  dict n N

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
