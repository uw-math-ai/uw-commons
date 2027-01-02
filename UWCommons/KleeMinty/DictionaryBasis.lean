module

public import UWCommons.KleeMinty.ReflectedDictionary
import Mathlib.Data.Finset.Card
import UWCommons.KleeMinty.NormalizedDictionary

/-!
# Bases of the normalized Chvátal dictionaries

The public pivot laws preserve equivalence to the original slack program.
Each indexed dictionary's basis is counted from its Gray-code presentation.
Strict separation of the normalized bounds also identifies the basic variables
of any feasible equivalent dictionary of this size.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n N : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem indexedDictionary_zero (n : ℕ) :
    indexedDictionary (K := K) n 0 = initialDictionary (K := K) n :=
  slackDictionary_kleeMinty.symm

/-- Each visited dictionary has the original feasible solutions and objective. -/
theorem equivalent_indexedDictionary (hN : N < 2 ^ n) :
    ChvatalEquivalent (initialDictionary (K := K) n) (indexedDictionary (K := K) n N) := by
  induction N with
  | zero =>
    rw [indexedDictionary_zero]
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := K) hstep
    let D := indexedDictionary (K := K) n N
    have hEquivalent := (D.dantzigStep_eq_pivot_spec (feasible_dict (N := N)) h).1
    change D.pivot r s = indexedDictionary (K := K) n (N + 1) at hp
    rw [← hp]
    exact (ih (by omega)).trans hEquivalent

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The Gray bit selects exactly one member of each variable pair in the basis. -/
theorem card_indexedDictionary_basis (n N : ℕ) :
    (dictionaryBasis (indexedDictionary (K := K) n N)).card = n := by
  let basic : Fin n ↪ Fin (n + n) :=
    ⟨fun i => endpointBasicVariable i (reflectedChoices n N i), fun i j h => by
      simpa only [variablePair_endpointBasicVariable] using congrArg variablePair h⟩
  have hbasis : dictionaryBasis (indexedDictionary (K := K) n N) = Finset.univ.map basic := by
    ext u
    obtain ⟨⟨i, b⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
    change endpointBasicVariable i b ∈ dictionaryBasis (indexedDictionary (K := K) n N) ↔ _
    rw [endpointBasicVariable_mem_basis_iff, Finset.mem_map]
    constructor
    · intro h
      refine ⟨i, Finset.mem_univ _, ?_⟩
      change endpointBasicVariable i (reflectedChoices n N i) = endpointBasicVariable i b
      rw [h]
    · rintro ⟨j, _, h⟩
      change endpointBasicVariable j (reflectedChoices n N j) = endpointBasicVariable i b at h
      obtain ⟨rfl, hb⟩ := Prod.mk.inj ((endpointBasicVariableEquiv n).injective h)
      exact hb
  rw [hbasis, Finset.card_map, Finset.card_univ, Fintype.card_fin]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The slack start has one basic slack per coordinate. -/
theorem card_initialDictionary_basis (n : ℕ) :
    (dictionaryBasis (initialDictionary (K := K) n)).card = n := by
  rw [dictionaryBasis, ← indexedDictionary_zero]
  exact card_indexedDictionary_basis n 0

/-- The basis of a feasible dictionary of size `n` equivalent to the start
has precisely one variable in each coordinate pair. -/
theorem existsUnique_basic_endpointVariable {D : ChvatalDictionary (Fin (n + n)) K}
    (hD : ChvatalEquivalent (initialDictionary n) D) (hfeas : dictionaryFeasible D)
    (hcard : (dictionaryBasis D).card = n)
    (i : Fin n) : ∃! b, endpointBasicVariable i b ∈ dictionaryBasis D := by
  have hfeas' : D.Feasible := by
    simpa only [dictionaryFeasible] using hfeas
  have hcard' : D.basis.card = n := by
    simpa only [dictionaryBasis] using hcard
  have hexists (i : Fin n) : ∃ b, endpointBasicVariable i b ∈ D.basis := by
    by_cases h : Fin.castAdd n i ∈ D.basis
    · exact ⟨true, (endpointBasicVariable_true i).symm ▸ h⟩
    · refine ⟨false, ?_⟩
      rw [endpointBasicVariable_false]
      by_contra h'
      have hlo := dictionaryPoint_eq_lowerBound_of_notMem_basis hD h
      have hhi := dictionaryPoint_eq_upperBound_of_notMem_basis hD h'
      have hlt := lowerBound_lt_upperBound tenth_nonneg tenth_lt_half
        (feasible_dictionaryPoint hD hfeas') i
      exact hlt.ne (hlo.symm.trans hhi)
  have himage : D.basis.image variablePair = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨b, hb⟩ := hexists i
    exact Finset.mem_image.mpr ⟨endpointBasicVariable i b, hb, variablePair_endpointBasicVariable i b⟩
  have hinj : Set.InjOn variablePair (D.basis : Set (Fin (n + n))) := by
    apply Finset.injOn_of_card_image_eq
    rw [himage, Finset.card_univ, Fintype.card_fin, hcard']
  obtain ⟨b, hb⟩ := hexists i
  refine ⟨b, hb, fun c hc => ?_⟩
  have heq := hinj hc hb ((variablePair_endpointBasicVariable i c).trans
    (variablePair_endpointBasicVariable i b).symm)
  exact congrArg Prod.snd ((endpointBasicVariableEquiv n).injective heq)

end UWCommons.KleeMinty.Chvatal
