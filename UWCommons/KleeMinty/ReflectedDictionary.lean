module

public import UWCommons.KleeMinty.NormalizedDictionary
public import UWCommons.KleeMinty.GrayCode
import UWCommons.KleeMinty.FrontierEncoding

/-!
# Reflected endpoint choices in the simplex dictionaries

This adapter translates Cslib Frontier's Gray bits and variable pairs into the
endpoint choices and lifted variables of the normalized cube. Basis membership
and the pivot at the lowest zero bit follow from the encoding equations and
Frontier's exported membership and pivot lemmas.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] {n N : ℕ}

/-- At index `N`, the normalized path uses the Gray-code choices for `N`. -/
abbrev choices (n N : ℕ) : Fin n → Bool := reflectedChoices n N

theorem choices_eq_testBit_xor (i : Fin n) :
    choices n N i = (N.testBit i ^^ N.testBit ((i : ℕ) + 1)) := by
  rw [choices, reflectedChoices, PaperLib.Nat.testBit_grayCode]

private theorem choices_eq_flipped (i : Fin n) : choices n N i = flipped N i := by
  rw [choices_eq_testBit_xor, frontier_flipped_eq]

private theorem endpointBasicVariable_eq_var (i : Fin n) (c : Bool) :
    endpointBasicVariable i c = var i c := by
  rw [frontier_var_eq]
  cases c
  · exact endpointBasicVariable_false i
  · exact endpointBasicVariable_true i

/-- The Gray bit of a coordinate specifies which variable in its pair is basic. -/
theorem endpointBasicVariable_mem_basis_iff (i : Fin n) (c : Bool) :
    endpointBasicVariable i c ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = c := by
  rw [endpointBasicVariable_eq_var, mem_dict_basis, choices_eq_flipped]
  refine ⟨fun hb => ?_, fun hc => ?_⟩
  · by_contra hne
    have he : c = !flipped N i := Bool.eq_not_iff.mpr (Ne.symm hne)
    exact not_basic_var_not N i (he ▸ hb)
  · rw [← hc]
    exact basic_var_self N i

/-- The nonbasic member of a pair uses the complement of its Gray bit. -/
theorem eq_nonbasic_endpointBasicVariable_of_notMem {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    u = endpointBasicVariable (variablePair u) (!choices n N (variablePair u)) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
  change endpointBasicVariable i c ∉ (vertexDictionary (K := K) n N).basis at hu
  change endpointBasicVariable i c = endpointBasicVariable (variablePair (endpointBasicVariable i c))
    (!choices n N (variablePair (endpointBasicVariable i c)))
  rw [variablePair_endpointBasicVariable]
  congr 1
  exact Bool.eq_not_iff.mpr (Ne.symm (mt (endpointBasicVariable_mem_basis_iff i c).mpr hu))

/-- Any pivot between two indexed dictionaries changes endpoint choices only
in the coordinate of the leaving variable. -/
theorem choices_eq_off_leaving_pair {M : ℕ}
    {r s : Fin (n + n)} (hp : (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n M)
    {i : Fin n} (hi : i ≠ variablePair r) : choices n N i = choices n M i := by
  let v := endpointBasicVariable i (choices n N i)
  have hv : v ∈ (vertexDictionary (K := K) n N).basis := (endpointBasicVariable_mem_basis_iff _ _).mpr rfl
  have hvr : v ≠ r := fun he =>
    hi ((variablePair_endpointBasicVariable _ _).symm.trans (congrArg variablePair he))
  have hm : v ∈ (vertexDictionary (K := K) n M).basis := hp ▸
    (vertexDictionary (K := K) n N).mem_pivot_basis.mpr (.inr ⟨hv, hvr⟩)
  exact ((endpointBasicVariable_mem_basis_iff _ _).mp hm).symm

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Frontier's pivot in the pair of the lowest zero bit, in endpoint-variable notation. -/
theorem dantzigStep_dict_eq_pivot_endpointVariables (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    (vertexDictionary (K := K) n N).dantzigStep =
      .pivot (endpointBasicVariable i (choices n N i)) (endpointBasicVariable i (!choices n N i)) := by
  rw [endpointBasicVariable_eq_var, endpointBasicVariable_eq_var, choices_eq_flipped,
    Dictionary.dantzigStep_eq_pivot_iff]
  exact ⟨dantzigEntering_dict hN hi hfirst, blandLeaving_dict hi⟩

end UWCommons.KleeMinty.Chvatal
