module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Chvátal's simplex dictionaries

The slack start and indexed dictionaries of Samuel Schlesinger's Klee–Minty
run are used via Cslib Frontier's public API.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K]

/-- The initial dictionary of Chvátal's program. The first block of variables is
the original variables and the second block is the upper-row slacks. -/
@[expose] def initialDictionary (n : ℕ) : Dictionary (Fin (n + n)) K :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

/-- Samuel Schlesinger's `KleeMinty.dict` in Cslib Frontier. The run theorem
identifies which index is reached for each pivot budget. This abbreviation
preserves the qualified name used by the normalized dictionary API. -/
abbrev vertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) K := dict n N

/-! These names are the stable dictionary handles used by the normalized
geometric theorem. Their definitions remain local to the Chvátal adapter. -/

abbrev frontierInitialDictionary (n : ℕ) : Dictionary (Fin (n + n)) K := initialDictionary n

abbrev frontierVertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) K := vertexDictionary n N

end UWCommons.KleeMinty.Chvatal
