module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
public import UWCommons.KleeMinty.DictionarySlacks
public import UWCommons.KleeMinty.ScaledFacetPresentation
import UWCommons.KleeMinty.FaceDimension
import Mathlib.Tactic.NormNum

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Facet variables of the normalized Chvátal program

The lifted standard-form variables are affine functionals of the normalized
coordinates. Each geometric facet is the zero set of one such functional,
given by an original coordinate or an upper-row slack.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- At deformation `1 / 10`, the reflected facet maps are exactly the
lifted Chvátal variables, since their weights are `100^i`. -/
theorem dictionaryFacetVariable_eq_reflected (n : ℕ) :
    dictionaryFacetVariable (K := K) (n := n) =
      scaledFacetVariable (1 / 10 : K) (reflectedFacetWeight (1 / 10)) := by
  have hw : reflectedFacetWeight (1 / 10 : K) = fun i : Fin n => scale i := by
    funext i
    rw [reflectedFacetWeight, ← inv_pow, one_div, inv_inv, pow_mul, scale]
    norm_num
  rw [hw]
  rfl

/-- The lifted dictionary variables present the same simple polytope as the
reflected facet variables at deformation `1 / 10`. -/
theorem simplexPresentation_dictionaryFacetVariable (n : ℕ) :
    SimplexPresentation (feasibleSet (1 / 10 : K) n) dictionaryFacetVariable := by
  rw [dictionaryFacetVariable_eq_reflected]
  exact simplexPresentation_scaledFacetVariable tenth_nonneg tenth_lt_half
    (fun i => inv_pos.mpr (pow_pos tenth_pos _))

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
  (dictionaryFacetMap n).range

/-- Every equivalent dictionary gives the same affine space in standard form. -/
theorem mem_dictionaryAffineSpace_iff {D : ChvatalDictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (z : Fin (n + n) → K) :
    z ∈ dictionaryAffineSpace (K := K) n ↔ D.IsSolution z := by
  rw [dictionaryAffineSpace, AffineMap.mem_range]
  simp only [dictionaryFacetMap_eq_liftDictionary]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ isSolution_liftDictionary hD y,
    fun hz => ⟨projectDictionary n z, liftDictionary_projectDictionary hD hz⟩⟩

/-- In the affine space of dictionary solutions the normalized cube is exactly the
intersection with the nonnegative orthant. Each facet variable is a coordinate of
this embedding. -/
theorem image_dictionaryFacetMap_feasibleSet {D : ChvatalDictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) :
    dictionaryFacetMap (K := K) n '' feasibleSet (1 / 10 : K) n = D.feasibleSet := by
  have h := affineMap_pi_image_eq_nonnegative
    (P := feasibleSet (1 / 10 : K) n) (facetVar := dictionaryFacetVariable)
    (fun y => (forall_dictionaryFacetVariable_nonneg_iff y).symm)
  change dictionaryFacetMap (K := K) n '' feasibleSet (1 / 10 : K) n =
    {z ∈ dictionaryAffineSpace n | 0 ≤ z} at h
  rw [h]
  ext z
  exact and_congr_left' (mem_dictionaryAffineSpace_iff hD z) |>.trans D.mem_feasibleSet.symm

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
