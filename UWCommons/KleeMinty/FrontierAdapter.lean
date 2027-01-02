module

public import CslibFrontier.Algorithms.Lean.Simplex.Dictionary
public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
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

/-! The operations below are the stable UW Commons vocabulary for the
representation fields used by the imported dictionary implementation.  Public
geometric statements use these names, while implementation proofs may unfold
them to Frontier's corresponding laws. -/

@[expose] def dictionaryBasis {ι K : Type*} (D : ChvatalDictionary ι K) : Finset ι := D.basis

@[expose] def dictionaryCoefficient {ι K : Type*} [Field K]
    (D : ChvatalDictionary ι K) (i j : ι) : K := D.coeff i j

@[expose] def dictionaryRhs {ι K : Type*} (D : ChvatalDictionary ι K) (i : ι) : K := D.rhs i

@[expose] def dictionaryObjectiveCoefficient {ι K : Type*} (D : ChvatalDictionary ι K) (i : ι) : K :=
  D.objCoeff i

@[expose] def dictionaryBasicSolution {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (i : ι) : K := D.basicSolution i

@[expose] def dictionaryRay {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (s i : ι) : K := D.ray s i

@[expose] def dictionaryRatio {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (s r : ι) : K := D.ratio s r

@[expose] def dictionaryPivot {ι K : Type*} [Field K] [DecidableEq ι] (D : ChvatalDictionary ι K) (r s : ι) :
    ChvatalDictionary ι K := D.pivot r s

@[expose] def dictionaryDantzigStep {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [LinearOrder ι]
    (D : ChvatalDictionary ι K) := D.dantzigStep

@[expose] def dictionaryLeaving {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [LinearOrder ι] (D : ChvatalDictionary ι K) (s : ι) := D.blandLeaving s

@[expose] def dictionaryRun {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [LinearOrder ι]
    (D : ChvatalDictionary ι K) (fuel : ℕ) := D.dantzigRun fuel

@[simp] theorem dictionaryBasis_apply {ι K : Type*} (D : ChvatalDictionary ι K) :
    dictionaryBasis D = D.basis := rfl

@[simp] theorem dictionaryCoefficient_apply {ι K : Type*} [Field K] (D : ChvatalDictionary ι K)
    (i j : ι) : dictionaryCoefficient D i j = D.coeff i j := rfl

@[simp] theorem dictionaryRhs_apply {ι K : Type*} (D : ChvatalDictionary ι K) (i : ι) :
    dictionaryRhs D i = D.rhs i := rfl

@[simp] theorem dictionaryObjectiveCoefficient_apply {ι K : Type*} (D : ChvatalDictionary ι K) (i : ι) :
    dictionaryObjectiveCoefficient D i = D.objCoeff i := rfl

@[simp] theorem dictionaryBasicSolution_apply {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (i : ι) : dictionaryBasicSolution D i = D.basicSolution i := rfl

@[simp] theorem dictionaryRay_apply {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (s i : ι) : dictionaryRay D s i = D.ray s i := rfl

@[simp] theorem dictionaryRatio_apply {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (s r : ι) :
    dictionaryRatio D s r = D.ratio s r := rfl

@[simp] theorem dictionaryPivot_apply {ι K : Type*} [Field K] [DecidableEq ι]
    (D : ChvatalDictionary ι K) (r s : ι) :
    dictionaryPivot D r s = D.pivot r s := rfl

@[simp] theorem dictionaryDantzigStep_apply {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι]
    (D : ChvatalDictionary ι K) :
    dictionaryDantzigStep D = D.dantzigStep := rfl

@[simp] theorem dictionaryLeaving_apply {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι]
    (D : ChvatalDictionary ι K) (s : ι) : dictionaryLeaving D s = D.blandLeaving s := rfl

@[simp] theorem dictionaryRun_apply {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι]
    (D : ChvatalDictionary ι K) (fuel : ℕ) :
    dictionaryRun D fuel = D.dantzigRun fuel := rfl

end UWCommons.KleeMinty.Chvatal
