module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Chvátal's simplex dictionaries over the rationals

The slack start and indexed dictionaries of Cslib Frontier's Klee–Minty run,
specialized to `ℚ`. Samuel Schlesinger's implementation and run theorem are
used via Frontier's public API.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty

/-- The initial dictionary of Chvátal's program. The first block of variables is
the original variables and the second block is the upper-row slacks. -/
@[expose] def initialDictionary (n : ℕ) : Dictionary (Fin (n + n)) ℚ :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

namespace Chvatal

/-- Samuel Schlesinger's `KleeMinty.dict` in Cslib Frontier, specialized to
rational coefficients. The run theorem identifies which index is reached for
each pivot budget. -/
abbrev vertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) ℚ := dict n N

end Chvatal

end UWCommons.KleeMinty
