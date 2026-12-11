module

public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.NormalizedDictionary
import UWCommons.KleeMinty.DictionaryBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum

/-!
# Facet variables of the normalized Chvátal program

In Klee and Minty, §7, p. 171, a standard-form program associates facets to
the coordinate functionals that vanish on them. For the normalized cube,
the original coordinates and the upper-row slacks give this correspondence.
-/

public section

open Set

namespace UWCommons.KleeMinty.Chvatal

open DeformedCube
open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {n : ℕ}

private theorem tenth_nonneg : (0 : ℚ) ≤ 1 / 10 := by norm_num
private theorem tenth_lt_half : (1 / 10 : ℚ) < 1 / 2 := by norm_num

/-- At an endpoint point, the variable opposite to the coordinate's choice is zero. -/
theorem liftDictionary_var_endpointPoint_eq_zero_iff (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    liftDictionary (endpointPoint (1 / 10) a) (var i c) = 0 ↔ a i ≠ c := by
  have h := tight_endpointPoint_iff tenth_nonneg tenth_lt_half a i (!c)
  rw [mem_activeSet_iff_bound] at h
  cases c
  · rw [var_false, liftDictionary_natAdd_eq_zero_iff]
    simpa using h
  · rw [var_true, liftDictionary_castAdd_eq_zero_iff]
    simpa using h

/-- The face on which an original variable or upper-row slack vanishes. -/
@[expose] def dictionaryFacet (u : Fin (n + n)) : Set (Fin n → ℚ) :=
  {y ∈ feasibleSet (1 / 10) n | liftDictionary y u = 0}

/-- An original variable vanishes on the corresponding lower-bound facet. -/
@[simp] theorem dictionaryFacet_castAdd (i : Fin n) :
    dictionaryFacet (Fin.castAdd n i) = singleBoundFace (1 / 10) (i, false) := by
  ext y
  rw [dictionaryFacet, mem_ofPred_eq, liftDictionary_castAdd_eq_zero_iff]
  simpa only [Bool.false_eq_true, ite_false]
    using (mem_singleBoundFace_iff (ε := 1 / 10) (x := y) (i := i) (b := false)).symm

/-- An upper-row slack vanishes on the corresponding upper-bound facet. -/
@[simp] theorem dictionaryFacet_natAdd (i : Fin n) :
    dictionaryFacet (Fin.natAdd n i) = singleBoundFace (1 / 10) (i, true) := by
  ext y
  rw [dictionaryFacet, mem_ofPred_eq, liftDictionary_natAdd_eq_zero_iff]
  simpa only [ite_true]
    using (mem_singleBoundFace_iff (ε := 1 / 10) (x := y) (i := i) (b := true)).symm

private def variableBound (n : ℕ) : Fin (n + n) ≃ Fin n × Bool :=
  (finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin n)).symm).trans (Equiv.prodComm _ _)

private theorem dictionaryFacet_eq_singleBoundFace (u : Fin (n + n)) :
    dictionaryFacet u = singleBoundFace (1 / 10) (variableBound n u) := by
  induction u using Fin.addCases with
  | left i =>
    rw [dictionaryFacet_castAdd, variableBound, Equiv.trans_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd]
    rfl
  | right i =>
    rw [dictionaryFacet_natAdd, variableBound, Equiv.trans_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The facet variables of Klee and Minty's §7 are exactly the lifted dictionary
variables. Each facet is the zero set of a unique such variable on the cube. -/
theorem isFacet_iff_existsUnique_dictionaryFacet {F : Set (Fin n → ℚ)} :
    IsFacet (1 / 10) F ↔ ∃! u, F = dictionaryFacet u := by
  simp_rw [isFacet_iff_singleBoundFace tenth_nonneg tenth_lt_half,
    dictionaryFacet_eq_singleBoundFace]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(variableBound n).symm j,
      congrArg (singleBoundFace (1 / 10)) ((variableBound n).apply_symm_apply j).symm, ?_⟩
    intro u hu
    apply (variableBound n).injective
    rw [Equiv.apply_symm_apply]
    exact (singleBoundFace_injective tenth_nonneg tenth_lt_half hu).symm
  · rintro ⟨u, hu, -⟩
    exact ⟨variableBound n u, hu⟩

end UWCommons.KleeMinty.Chvatal
