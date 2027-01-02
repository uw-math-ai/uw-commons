module

public import UWCommons.KleeMinty.FrontierAPI
public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Chvátal's simplex dictionaries

The slack start and indexed dictionaries of Samuel Schlesinger's Klee–Minty
run are exposed through the UW Commons `ChvatalDictionary` boundary. Their
definitions come from Frontier's public Klee–Minty module, while the separate
implementation shim is consumed privately by the geometric lemmas that need
its unfolded equations.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K]

/-- The initial dictionary of Chvátal's program. The first block of variables is
the original variables and the second block is the upper-row slacks. -/
@[expose] def initialDictionary (n : ℕ) : ChvatalDictionary (Fin (n + n)) K :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

/-- The indexed dictionary at a point of Samuel Schlesinger's Frontier run.
The run theorem identifies which index is reached for each pivot budget. -/
abbrev indexedDictionary (n N : ℕ) : ChvatalDictionary (Fin (n + n)) K :=
  dict n N

end UWCommons.KleeMinty.Chvatal
