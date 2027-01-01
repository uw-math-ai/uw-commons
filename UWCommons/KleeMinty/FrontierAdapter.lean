module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import UWCommons.KleeMinty.FacetIndex
import UWCommons.KleeMinty.FrontierImplementation
import Mathlib.Tactic.Ring

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module keeps the bodies of its encoding definitions
unexposed. `FrontierImplementation` is the only module that unfolds those
bodies, and is imported privately here. This module exports the small set of equations and dictionary
operations used by the normalized geometric development. Downstream modules
use these names instead of unfolding Frontier representations themselves.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-! Encoding equations needed by the normalized coordinate and trajectory APIs. -/

theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := frontier_flipped_eq_impl N k

theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := frontier_var_eq_impl i b

theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u :=
  frontier_pair_eq_impl u

theorem frontier_bitSign_abs_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 :=
  frontier_bitSign_abs_eq_one_impl N k

theorem frontier_cost_eq {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := frontier_cost_eq_impl

/-! Stable names for the three dictionary operations used by geometry. -/

@[expose] def frontierCoeff {ι K : Type*} (D : Dictionary ι K) (i s : ι) : K := D.coeff i s

@[expose] def frontierRatio {ι K : Type*} [Field K] (D : Dictionary ι K) (s i : ι) : K :=
  D.ratio s i

@[expose] def frontierLeaving {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K] [LinearOrder K]
    (D : Dictionary ι K) (s : ι) : Option ι := D.blandLeaving s

@[expose] def frontierBasis {ι K : Type*} (D : Dictionary ι K) : Finset ι := D.basis

@[expose] def frontierPivot {ι K : Type*} [DecidableEq ι] [Field K]
    (D : Dictionary ι K) (r s : ι) : Dictionary ι K :=
  D.pivot r s

@[expose] def frontierDantzigStep {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) : Step ι := D.dantzigStep

@[expose] def frontierObjectiveCoefficient {ι K : Type*} (D : Dictionary ι K) : ι → K := D.objCoeff

theorem frontier_ratio_eq {ι K : Type*} [Field K] (D : Dictionary ι K) (s i : ι) :
    frontierRatio D s i = D.rhs i / -frontierCoeff D i s := by
  rw [frontierRatio, frontierCoeff, Dictionary.ratio]

theorem frontier_blandLeaving_eq_some_iff {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι} :
    frontierLeaving D s = some r ↔
      r ∈ D.basis ∧ frontierCoeff D r s < 0 ∧
        (∀ i ∈ D.basis, frontierCoeff D i s < 0 → frontierRatio D s r ≤ frontierRatio D s i) ∧
          ∀ i ∈ D.basis, frontierCoeff D i s < 0 → frontierRatio D s i = frontierRatio D s r → r ≤ i := by
  simpa only [frontierLeaving, frontierCoeff, frontierRatio] using D.blandLeaving_eq_some_iff

/-! Indexed Klee–Minty facts form the adapter boundary for the imported run. -/

end UWCommons.KleeMinty.Chvatal
