module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Facet variables of the normalized Chvátal program

In Klee and Minty, §7, p. 171, a standard-form program associates facets to
the coordinate functionals that vanish on them. For the normalized cube,
the original coordinates and the upper-row slacks give this correspondence.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n : ℕ}

private theorem tenth_nonneg : (0 : K) ≤ 1 / 10 := by norm_num
private theorem tenth_lt_half : (1 / 10 : K) < 1 / 2 := by norm_num

/-- At an endpoint point, the variable opposite to the coordinate's choice is zero. -/
theorem liftDictionary_var_endpointPoint_eq_zero_iff (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    liftDictionary (endpointPointOver (1 / 10 : K) a) (endpointBasicVariable i c) = 0 ↔ a i ≠ c := by
  have h := tight_endpointPoint_iff (tenth_nonneg (K := K)) tenth_lt_half a i (!c)
  rw [mem_activeSet_iff_bound] at h
  cases c
  · rw [endpointBasicVariable_false, liftDictionary_natAdd_eq_zero_iff]
    simpa using h
  · rw [endpointBasicVariable_true, liftDictionary_castAdd_eq_zero_iff]
    simpa using h

/-- The facet variable as an affine functional on normalized space, in Chvátal's
units. Its lower and upper cases are the corresponding scaled slacks. -/
def dictionaryFacetVariable (u : Fin (n + n)) : (Fin n → K) →ᵃ[K] K :=
  Fin.addCases
    (fun i => (scale i : K) • constraintSlack (1 / 10 : K) (i, false))
    (fun i => (scale i : K) • constraintSlack (1 / 10 : K) (i, true))
    u

@[simp] theorem dictionaryFacetVariable_apply (u : Fin (n + n)) (y : Fin n → K) :
    dictionaryFacetVariable (K := K) u y = liftDictionary y u := by
  induction u using Fin.addCases with
  | left i =>
    rw [liftDictionary_castAdd]
    simp [dictionaryFacetVariable]
  | right i =>
    rw [liftDictionary_natAdd, dictionaryFacetVariable, Fin.addCases_right]
    change (scale i : K) * constraintSlack (1 / 10 : K) (i, true) y = _
    simp only [constraintSlack_apply, constraintNormal_true_apply, ite_true]
    ring

/-- The affine map whose coordinate restrictions are the lifted facet variables. -/
def dictionaryFacetMap (n : ℕ) : (Fin n → K) →ᵃ[K] (Fin (n + n) → K) :=
  AffineMap.pi dictionaryFacetVariable

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem dictionaryFacetMap_apply (y : Fin n → K) (u : Fin (n + n)) :
    dictionaryFacetMap (K := K) n y u = dictionaryFacetVariable (K := K) u y := by
  rw [dictionaryFacetMap, AffineMap.pi_apply]

theorem dictionaryFacetMap_eq_liftDictionary (y : Fin n → K) :
    dictionaryFacetMap (K := K) n y = liftDictionary y := by
  funext u
  rw [dictionaryFacetMap_apply, dictionaryFacetVariable_apply]

/-- The map into the standard-form variables is injective on the whole normalized space. -/
theorem dictionaryFacetMap_injective (n : ℕ) :
    Function.Injective (dictionaryFacetMap (K := K) n) := by
  apply Function.LeftInverse.injective (g := projectDictionary n)
  intro y
  rw [dictionaryFacetMap_eq_liftDictionary, projectDictionary_liftDictionary]

/-- The affine space in the lifted variables cut out by the dictionary equations. -/
def dictionaryAffineSpace (n : ℕ) : AffineSubspace K (Fin (n + n) → K) :=
  (⊤ : AffineSubspace K (Fin n → K)).map (dictionaryFacetMap n)

/-- Every equivalent dictionary gives the same affine space in standard form. -/
theorem mem_dictionaryAffineSpace_iff {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (z : Fin (n + n) → K) :
    z ∈ dictionaryAffineSpace (K := K) n ↔ D.IsSolution z := by
  rw [dictionaryAffineSpace, AffineSubspace.mem_map]
  simp only [AffineSubspace.mem_top, true_and, dictionaryFacetMap_eq_liftDictionary]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ isSolution_liftDictionary hD y,
    fun hz => ⟨projectDictionary n z, liftDictionary_projectDictionary hD hz⟩⟩

/-- In the affine space of dictionary solutions the normalized cube is exactly the
intersection with the nonnegative orthant. Each facet variable is a coordinate of
this embedding. -/
theorem image_dictionaryFacetMap_feasibleSet {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) :
    dictionaryFacetMap (K := K) n '' feasibleSet (1 / 10 : K) n =
      (dictionaryAffineSpace (K := K) n : Set (Fin (n + n) → K)) ∩ {z | 0 ≤ z} := by
  ext z
  simp only [mem_image, mem_inter_iff, SetLike.mem_coe, mem_dictionaryAffineSpace_iff hD,
    mem_ofPred_eq, ← D.mem_feasibleSet, dictionaryFacetMap_eq_liftDictionary]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ (liftDictionary_mem_feasibleSet_iff hD y).mpr hy,
    fun hz => ⟨projectDictionary n z, feasible_projectDictionary hD hz,
      liftDictionary_projectDictionary hD (D.mem_feasibleSet.mp hz).1⟩⟩

/-- All facet variables are nonnegative exactly on the normalized feasible region. -/
theorem forall_dictionaryFacetVariable_nonneg_iff (y : Fin n → K) :
    (∀ u, 0 ≤ dictionaryFacetVariable (K := K) u y) ↔ FeasibleOver (1 / 10) y := by
  simp only [dictionaryFacetVariable_apply]
  have hD := Dictionary.Equivalent.refl (initialDictionary (K := K) n)
  exact ((initialDictionary (K := K) n).mem_feasibleSet.trans
    (and_iff_right (isSolution_liftDictionary hD y))).symm.trans
    (liftDictionary_mem_feasibleSet_iff hD y)

/-- The face on which an original variable or upper-row slack vanishes. -/
@[expose] def dictionaryFacet (u : Fin (n + n)) : Set (Fin n → K) :=
  {y ∈ feasibleSet (1 / 10) n | liftDictionary y u = 0}

/-- An original variable vanishes on the corresponding lower-bound facet. -/
@[simp] theorem dictionaryFacet_castAdd (i : Fin n) :
    dictionaryFacet (K := K) (Fin.castAdd n i) = singleBoundFace (1 / 10) (i, false) := by
  ext y
  rw [dictionaryFacet, mem_ofPred_eq, liftDictionary_castAdd_eq_zero_iff]
  simpa only [Bool.false_eq_true, ite_false]
    using (mem_singleBoundFace_iff (ε := 1 / 10) (x := y) (i := i) (b := false)).symm

/-- An upper-row slack vanishes on the corresponding upper-bound facet. -/
@[simp] theorem dictionaryFacet_natAdd (i : Fin n) :
    dictionaryFacet (K := K) (Fin.natAdd n i) = singleBoundFace (1 / 10) (i, true) := by
  ext y
  rw [dictionaryFacet, mem_ofPred_eq, liftDictionary_natAdd_eq_zero_iff]
  simpa only [ite_true]
    using (mem_singleBoundFace_iff (ε := 1 / 10) (x := y) (i := i) (b := true)).symm

/-- The variable basic for an endpoint choice vanishes on the opposite facet.
In particular, the variable labeled `true` vanishes on the lower facet. -/
@[simp] theorem dictionaryFacet_endpointBasicVariable (i : Fin n) (c : Bool) :
    dictionaryFacet (K := K) (endpointBasicVariable i c) = singleBoundFace (1 / 10) (i, !c) := by
  cases c
  · exact dictionaryFacet_natAdd i
  · exact dictionaryFacet_castAdd i

/-- The facet variables of Klee and Minty's §7 are exactly the lifted dictionary
variables. Each facet is the zero set of a unique such variable on the cube. -/
theorem isFacet_iff_existsUnique_dictionaryFacet {F : Set (Fin n → K)} :
    IsFacet (1 / 10) F ↔ ∃! u, F = dictionaryFacet u := by
  rw [isFacet_iff_singleBoundFace tenth_nonneg tenth_lt_half]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨endpointBasicVariable i (!b), by simp, ?_⟩
    intro u hu
    obtain ⟨⟨j, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
    change singleBoundFace (1 / 10 : K) (i, b) = dictionaryFacet (endpointBasicVariable j c) at hu
    rw [dictionaryFacet_endpointBasicVariable] at hu
    have h := singleBoundFace_injective tenth_nonneg tenth_lt_half hu
    change endpointBasicVariable j c = endpointBasicVariable i (!b)
    simpa using (congrArg (fun p : Fin n × Bool => endpointBasicVariable p.1 (!p.2)) h).symm
  · rintro ⟨u, rfl, -⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
    exact ⟨(i, !c), dictionaryFacet_endpointBasicVariable i c⟩

end UWCommons.KleeMinty.Chvatal
