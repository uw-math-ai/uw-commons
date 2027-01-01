module

public import CslibFrontier.Algorithms.Lean.Simplex.Dictionary
public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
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

/-!
The following names are the UW Commons boundary for dictionary consumers.
They are aliases and wrappers with stable names, so trajectory statements can
refer to the Chvátal model without importing Frontier's Klee--Minty encoding.
The concrete Frontier encoding is consumed by `ChvatalDictionary`'s
implementation and by the private implementation shim.
-/

abbrev ChvatalDictionary (ι K : Type*) := Cslib.Algorithms.Lean.Simplex.Dictionary ι K

abbrev ChvatalEquivalent {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D D' : ChvatalDictionary ι K) := D.Equivalent D'

def dictionaryPivot {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (r s : ι) : ChvatalDictionary ι K := D.pivot r s

def dictionaryRatio {ι K : Type*} [Field K]
    (D : ChvatalDictionary ι K) (s i : ι) : K := D.ratio s i

def dictionaryObjectiveCoefficient {ι K : Type*}
    (D : ChvatalDictionary ι K) (i : ι) : K := D.objCoeff i

def dictionaryStep {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : ChvatalDictionary ι K) : Step ι :=
  D.dantzigStep

end UWCommons.KleeMinty.Chvatal
