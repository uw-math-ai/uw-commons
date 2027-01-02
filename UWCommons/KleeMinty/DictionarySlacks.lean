module

public import UWCommons.KleeMinty.NormalizedDictionary
public import UWCommons.KleeMinty.ScaledFacets

/-!
# Slacks of the normalized Chvátal program

The original variables and upper-row slacks are the normalized affine
slacks, expressed in the dictionary's variable units.
-/

public section

namespace UWCommons.KleeMinty.Chvatal

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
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

/-- All facet variables are nonnegative exactly on the normalized feasible region. -/
theorem forall_dictionaryFacetVariable_nonneg_iff (y : Fin n → K) :
    (∀ u, 0 ≤ dictionaryFacetVariable (K := K) u y) ↔ FeasibleOver (1 / 10) y := by
  exact forall_scaledFacetVariable_nonneg_iff (w := fun i => scale i) (fun i => scale_pos i) y

end UWCommons.KleeMinty.Chvatal
