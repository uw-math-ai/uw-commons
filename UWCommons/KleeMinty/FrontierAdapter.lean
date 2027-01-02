module

public import CslibFrontier.Algorithms.Lean.Simplex.Dictionary
public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import UWCommons.KleeMinty.FacetIndex

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed to an ordinary import. Geometric dictionary modules unfold those
definitions privately when needed. This adapter gives the normalized
development stable UW Commons names for the dictionary type and operations.
The type remains definitionally Frontier's `Dictionary` so its public theorem
API can be reused without conversion lemmas.
-/

public section

open Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

/-!
The following names are the UW Commons boundary for dictionary consumers.
They are wrappers with stable names, so trajectory statements can refer to the
Chvátal model without exposing Frontier's record fields in their public types.
The concrete Frontier encoding is consumed by `ChvatalDictionary`'s
implementation layer.
-/

/- The named type boundary is the stable UW Commons name for Frontier's
dictionary type. Downstream statements use the Chvátal model name and do not
depend on Frontier's Klee–Minty encoding definitions. -/
abbrev ChvatalDictionary (ι K : Type*) := Cslib.Algorithms.Lean.Simplex.Dictionary ι K

abbrev ChvatalEquivalent {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D D' : ChvatalDictionary ι K) := D.Equivalent D'

/-- The basic-variable set exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryBasis {ι K : Type*} (D : ChvatalDictionary ι K) : Finset ι := D.basis

/-- The row coefficient exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryCoefficient {ι K : Type*} (D : ChvatalDictionary ι K) (i j : ι) : K := D.coeff i j

/-- The right-hand side exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryRhs {ι K : Type*} (D : ChvatalDictionary ι K) (i : ι) : K := D.rhs i

/-- The objective constant exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryObjectiveConstant {ι K : Type*} (D : ChvatalDictionary ι K) : K := D.objConst

/-- Feasibility exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryFeasible {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : ChvatalDictionary ι K) : Prop := D.Feasible

/-- The feasible set exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryFeasibleSet {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι]
    (D : ChvatalDictionary ι K) : Set (ι → K) := D.feasibleSet

@[expose] def dictionaryPivot {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (r s : ι) : ChvatalDictionary ι K := D.pivot r s

@[expose] def dictionaryRatio {ι K : Type*} [Field K]
    (D : ChvatalDictionary ι K) (s i : ι) : K := D.ratio s i

@[expose] def dictionaryObjectiveCoefficient {ι K : Type*}
    (D : ChvatalDictionary ι K) (i : ι) : K := D.objCoeff i

@[expose] def dictionaryStep {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : ChvatalDictionary ι K) : Step ι :=
  D.dantzigStep

/-- The Bland ratio-test choice exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryLeaving {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : ChvatalDictionary ι K) (s : ι) : Option ι :=
  D.blandLeaving s

/-- The finite-fuel Dantzig run exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryRun {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : ChvatalDictionary ι K) (fuel : ℕ) :
    Outcome ι K := D.dantzigRun fuel

/-- The basic solution exposed by the Chvátal dictionary facade. -/
@[expose] def dictionaryBasicSolution {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (i : ι) : K :=
  D.basicSolution i

end UWCommons.KleeMinty.Chvatal
