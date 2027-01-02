module

public import CslibFrontier.Algorithms.Lean.Simplex.Dictionary
public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import UWCommons.KleeMinty.FacetIndex

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed to an ordinary import. The `FrontierImplementation` shim unfolds
those definitions privately when needed. This adapter gives the normalized
development a stable UW Commons name for the dictionary type.
The type remains definitionally Frontier's `Dictionary` so its public theorem
API can be reused without conversion lemmas.
-/

public section

open Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

/- The named type boundary is the stable UW Commons name for Frontier's
dictionary type. Downstream statements use the Chvátal model name and do not
depend on Frontier's Klee–Minty encoding definitions. -/
abbrev ChvatalDictionary (ι K : Type*) := Cslib.Algorithms.Lean.Simplex.Dictionary ι K

abbrev ChvatalEquivalent {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D D' : ChvatalDictionary ι K) := D.Equivalent D'

end UWCommons.KleeMinty.Chvatal
