module

public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Embedding
import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import Mathlib.Tactic.NormNum

/-!
# Bases of the normalized Chvátal dictionaries

The public pivot laws preserve equivalence to the original slack program
and the size of the basis. Strict separation of the normalized bounds
then forces exactly one basic variable in each original-variable/slack pair.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n N : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem vertexDictionary_zero (n : ℕ) :
    vertexDictionary (K := K) n 0 = initialDictionary (K := K) n :=
  slackDictionary_kleeMinty.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The slack start has one basic slack per coordinate. -/
theorem card_initialDictionary_basis (n : ℕ) : (initialDictionary (K := K) n).basis.card = n := by
  let slacks : Fin n ↪ Fin (n + n) := Fin.natAddEmb n
  have hbasis : (initialDictionary (K := K) n).basis = Finset.univ.map slacks := by
    ext u
    induction u using Fin.addCases with
    | left i =>
      rw [initialDictionary, Finset.mem_map]
      exact iff_of_false (castAdd_notMem_slackDictionary_basis _ _ _ i) (by
        rintro ⟨j, _, hj⟩
        have hval : n + (j : ℕ) = i := congrArg Fin.val hj
        omega)
    | right i =>
      rw [initialDictionary]
      exact iff_of_true (natAdd_mem_slackDictionary_basis _ _ _ i)
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [hbasis, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem vertexDictionary_invariants (hN : N < 2 ^ n) :
    (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) ∧
      (vertexDictionary (K := K) n N).basis.card = n := by
  induction N with
  | zero =>
    rw [vertexDictionary_zero]
    exact ⟨Dictionary.Equivalent.refl _, card_initialDictionary_basis n⟩
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := K) hstep
    let D := vertexDictionary (K := K) n N
    have hEquivalent := (D.dantzigStep_eq_pivot_spec (feasible_dict N) h).1
    obtain ⟨henter, hleave⟩ := D.dantzigStep_eq_pivot_iff.mp h
    have hr := (D.blandLeaving_eq_some_iff.mp hleave).1
    have hs := (D.dantzigEntering_eq_some_iff.mp henter).1
    obtain ⟨hprev, hcard⟩ := ih (by omega)
    change D.pivot r s = vertexDictionary (K := K) n (N + 1) at hp
    rw [← hp]
    exact ⟨hprev.trans hEquivalent, (D.card_pivot_basis hr hs).trans hcard⟩

/-- Each visited dictionary has the original feasible solutions and objective. -/
theorem equivalent_vertexDictionary (hN : N < 2 ^ n) :
    (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) :=
  (vertexDictionary_invariants hN).1

/-- Each visited basis has one variable per coordinate, in cardinality. -/
theorem card_vertexDictionary_basis (hN : N < 2 ^ n) :
    (vertexDictionary (K := K) n N).basis.card = n :=
  (vertexDictionary_invariants hN).2

/-- The basis of a feasible dictionary of size `n` equivalent to the start
has precisely one variable in each coordinate pair. -/
theorem existsUnique_basic_endpointVariable {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (hfeas : D.Feasible) (hcard : D.basis.card = n)
    (i : Fin n) : ∃! b, endpointBasicVariable i b ∈ D.basis := by
  have hexists (i : Fin n) : ∃ b, endpointBasicVariable i b ∈ D.basis := by
    by_cases h : Fin.castAdd n i ∈ D.basis
    · exact ⟨true, (endpointBasicVariable_true i).symm ▸ h⟩
    · refine ⟨false, ?_⟩
      rw [endpointBasicVariable_false]
      by_contra h'
      have hlo := dictionaryPoint_eq_lowerBound_of_notMem_basis hD h
      have hhi := dictionaryPoint_eq_upperBound_of_notMem_basis hD h'
      have hlt := lowerBound_lt_upperBound (by norm_num : (0 : K) ≤ 1 / 10) (by norm_num)
        (feasible_dictionaryPoint hD hfeas) i
      exact hlt.ne (hlo.symm.trans hhi)
  have himage : D.basis.image variablePair = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨b, hb⟩ := hexists i
    exact Finset.mem_image.mpr ⟨endpointBasicVariable i b, hb, variablePair_endpointBasicVariable i b⟩
  have hinj : Set.InjOn variablePair (D.basis : Set (Fin (n + n))) := by
    apply Finset.injOn_of_card_image_eq
    rw [himage, Finset.card_univ, Fintype.card_fin, hcard]
  obtain ⟨b, hb⟩ := hexists i
  refine ⟨b, hb, fun c hc => ?_⟩
  have heq := hinj hc hb ((variablePair_endpointBasicVariable i c).trans
    (variablePair_endpointBasicVariable i b).symm)
  exact congrArg Prod.snd ((endpointBasicVariableEquiv n).injective heq)

end UWCommons.KleeMinty.Chvatal
