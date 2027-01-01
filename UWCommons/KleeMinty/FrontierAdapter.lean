module

public import CslibFrontier.Algorithms.Lean.Simplex.Dictionary
public import UWCommons.KleeMinty.FacetIndex
import UWCommons.KleeMinty.FrontierImplementation

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed to an ordinary import. Geometric dictionary modules unfold those
definitions privately when needed. This public adapter exposes the stable
type-facing API used by the normalized geometric development while keeping
Frontier implementation names private. Dictionary fields and operations are
used directly at their Frontier types.
-/

public section

open Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

end UWCommons.KleeMinty.Chvatal
