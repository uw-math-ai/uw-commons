module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.ScaledFacets
public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Tactic.NormNum
import UWCommons.KleeMinty.FaceDimension

/-!
# Facet variables of the normalized Chvátal program

The lifted standard-form variables are affine functionals of the normalized
coordinates. Each geometric facet is the zero set of one such functional,
given by an original coordinate or an upper-row slack.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n : ℕ}

/-- The facet variable as an affine functional on normalized space, in Chvátal's
units. Its lower and upper cases are the corresponding scaled slacks. -/
@[expose] def dictionaryFacetVariable (u : Fin (n + n)) : (Fin n → K) →ᵃ[K] K :=
  scaledFacetVariable (1 / 10 : K) (fun i => scale i) u

@[simp] theorem dictionaryFacetVariable_apply (u : Fin (n + n)) (y : Fin n → K) :
    dictionaryFacetVariable (K := K) u y = liftDictionary y u := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (facetIndex n).surjective u
  cases b
  · rw [dictionaryFacetVariable, scaledFacetVariable_lower, facetIndex_false, liftDictionary_castAdd]
  · rw [dictionaryFacetVariable, scaledFacetVariable_upper, facetIndex_true, liftDictionary_natAdd]

/-- At an endpoint point, the variable opposite to the coordinate's choice is zero. -/
theorem liftDictionary_var_endpointPoint_eq_zero_iff (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    liftDictionary (endpointPointOver (1 / 10 : K) a) (endpointBasicVariable i c) = 0 ↔ a i ≠ c := by
  have hindex : facetIndex n (i, !c) = endpointBasicVariable i c := by
    rw [facetIndex_eq_endpointBasicVariable, Bool.not_not]
  rw [← hindex, ← dictionaryFacetVariable_apply, dictionaryFacetVariable,
    scaledFacetVariable_endpointPoint_eq_zero_iff tenth_nonneg tenth_lt_half a i (!c) (scale_pos i).ne']
  cases a i <;> cases c <;> decide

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
    dictionaryFacetMap (K := K) n '' feasibleSet (1 / 10 : K) n = D.feasibleSet := by
  rw [← (initialDictionary n).feasibleSet_eq hD]
  clear hD
  ext z
  simp only [mem_image, dictionaryFacetMap_eq_liftDictionary]
  have h := Dictionary.Equivalent.refl (initialDictionary (K := K) n)
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ (liftDictionary_mem_feasibleSet_iff h y).mpr hy,
    fun hz => ⟨projectDictionary n z, feasible_projectDictionary h hz,
      liftDictionary_projectDictionary h ((initialDictionary n).mem_feasibleSet.mp hz).1⟩⟩

/-- All facet variables are nonnegative exactly on the normalized feasible region. -/
theorem forall_dictionaryFacetVariable_nonneg_iff (y : Fin n → K) :
    (∀ u, 0 ≤ dictionaryFacetVariable (K := K) u y) ↔ FeasibleOver (1 / 10) y := by
  exact forall_scaledFacetVariable_nonneg_iff (w := fun i => scale i) (fun i => scale_pos i) y

/-- The face on which an original variable or upper-row slack vanishes. -/
@[expose] def dictionaryFacet (u : Fin (n + n)) : Set (Fin n → K) :=
  {y ∈ feasibleSet (1 / 10) n | liftDictionary y u = 0}

theorem dictionaryFacet_facetIndex (j : Fin n × Bool) :
    dictionaryFacet (K := K) (facetIndex n j) = singleBoundFace (1 / 10) j := by
  unfold dictionaryFacet
  simp only [← dictionaryFacetVariable_apply, dictionaryFacetVariable]
  exact scaledFacetVariable_zero_face j (scale_pos (K := K) j.1).ne'

/-- An original variable vanishes on the corresponding lower-bound facet. -/
@[simp] theorem dictionaryFacet_castAdd (i : Fin n) :
    dictionaryFacet (K := K) (Fin.castAdd n i) = singleBoundFace (1 / 10) (i, false) := by
  simpa only [facetIndex_false] using dictionaryFacet_facetIndex (K := K) (i, false)

/-- An upper-row slack vanishes on the corresponding upper-bound facet. -/
@[simp] theorem dictionaryFacet_natAdd (i : Fin n) :
    dictionaryFacet (K := K) (Fin.natAdd n i) = singleBoundFace (1 / 10) (i, true) := by
  simpa only [facetIndex_true] using dictionaryFacet_facetIndex (K := K) (i, true)

/-- The variable basic for an endpoint choice vanishes on the opposite facet.
In particular, the variable labeled `true` vanishes on the lower facet. -/
@[simp] theorem dictionaryFacet_endpointBasicVariable (i : Fin n) (c : Bool) :
    dictionaryFacet (K := K) (endpointBasicVariable i c) = singleBoundFace (1 / 10) (i, !c) := by
  simpa only [facetIndex_eq_endpointBasicVariable, Bool.not_not] using
    dictionaryFacet_facetIndex (K := K) (i, !c)

/-- Each facet is the zero set of a unique lifted dictionary variable on the cube. -/
theorem isFacet_iff_existsUnique_dictionaryFacet {F : Set (Fin n → K)} :
    IsFacet (1 / 10) F ↔ ∃! u, F = dictionaryFacet u := by
  have h := isFacet_iff_existsUnique_scaledFacetVariable tenth_nonneg tenth_lt_half
    (w := fun i : Fin n => scale i) (fun i => (scale_pos i).ne') (F := F)
  change IsFacet (1 / 10) F ↔
    ∃! u : Fin (n + n), F = {y ∈ feasibleSet (1 / 10 : K) n | dictionaryFacetVariable (K := K) u y = 0} at h
  simpa only [dictionaryFacetVariable_apply, dictionaryFacet] using h

/-- The lifted variables represent exactly the codimension-one facets of the
normalized cube, each with a unique variable. -/
theorem isFacetOf_iff_existsUnique_dictionaryFacet {F : Set (Fin n → K)} :
    ConvexGeometry.IsFacetOf K (feasibleSet (1 / 10) n) F ↔ ∃! u, F = dictionaryFacet u :=
  (isFacetOf_feasibleSet_iff tenth_nonneg tenth_lt_half).trans isFacet_iff_existsUnique_dictionaryFacet

end UWCommons.KleeMinty.Chvatal
