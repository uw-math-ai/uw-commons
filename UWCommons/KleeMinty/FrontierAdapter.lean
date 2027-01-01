module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
public import UWCommons.KleeMinty.FrontierImplementation

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed to an ordinary import. `FrontierImplementation` unfolds those
definitions once, and this public adapter exports only the stable equations
used by the normalized geometric development. Dictionary fields and
operations are used directly at their Frontier types.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

end UWCommons.KleeMinty.Chvatal
