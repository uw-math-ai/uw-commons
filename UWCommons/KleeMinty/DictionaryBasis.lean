module

public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Tactic.NormNum

/-!
# Endpoint choices in the pinned Chvátal dictionary

The initial slack basis has one variable per coordinate, and Frontier's
public pivot theorem preserves its cardinality. In an equivalent feasible
dictionary the two variables for a coordinate cannot both vanish, because
the coordinate interval has positive width. Hence exactly one is basic at
each indexed dictionary on the run.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n N : ℕ}

/-- The endpoint choice encoded by the basis at index `N`. -/
@[expose] def choices (n N : ℕ) (i : Fin n) : Bool :=
  decide (Basic N (Fin.castAdd n i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem castAdd_mem_basis_iff (i : Fin n) :
    Fin.castAdd n i ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = true :=
  mem_dict_basis.trans decide_eq_true_iff.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem vertexDictionary_zero (n : ℕ) :
    vertexDictionary (K := K) n 0 = initialDictionary (K := K) n := slackDictionary_kleeMinty.symm

/-- The public pivot laws give equivalence with the slack start and preserve the
number of basic variables throughout the indexed run. -/
private theorem vertexDictionary_invariants (hN : N < 2 ^ n) :
    (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) ∧
      (vertexDictionary (K := K) n N).basis.card = n := by
  induction N with
  | zero =>
    rw [vertexDictionary_zero]
    refine ⟨Dictionary.Equivalent.refl _, ?_⟩
    have h : (initialDictionary (K := K) n).basis = Finset.univ.map (Fin.natAddEmb n) := by
      ext u
      induction u using Fin.addCases with
      | left i =>
        apply iff_of_false (castAdd_notMem_slackDictionary_basis _ _ _ i)
        rintro h
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
        have h := (endpointBasicVariableEquiv n).injective
          (show endpointBasicVariable j false = endpointBasicVariable i true from hj)
        exact Bool.false_ne_true (congrArg Prod.snd h)
      | right i =>
        exact iff_of_true (natAdd_mem_slackDictionary_basis _ _ _ i)
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := K) hstep
    obtain ⟨he, hl⟩ := (vertexDictionary (K := K) n N).dantzigStep_eq_pivot_iff.mp h
    have hs := ((vertexDictionary (K := K) n N).dantzigEntering_eq_some_iff.mp he).1
    have hr := ((vertexDictionary (K := K) n N).blandLeaving_eq_some_iff.mp hl).1
    have hequiv := ((vertexDictionary (K := K) n N).dantzigStep_eq_pivot_spec (feasible_dict N) h).1
    obtain ⟨hD, hcard⟩ := ih (by omega)
    change (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n (N + 1) at hp
    rw [← hp]
    exact ⟨hD.trans hequiv, ((vertexDictionary (K := K) n N).card_pivot_basis hr hs).trans hcard⟩

theorem equivalent_vertexDictionary (hN : N < 2 ^ n) :
    (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) :=
  (vertexDictionary_invariants (K := K) hN).1

private theorem basis_eq_image_choices (hN : N < 2 ^ n) :
    (vertexDictionary (K := K) n N).basis = Finset.univ.image (fun i => endpointBasicVariable i (choices n N i)) := by
  obtain ⟨hD, hcard⟩ := vertexDictionary_invariants (K := K) hN
  let D := vertexDictionary (K := K) n N
  have hbasic (i : Fin n) : endpointBasicVariable i (choices n N i) ∈ D.basis := by
    by_cases hx : Fin.castAdd n i ∈ D.basis
    · rw [show choices n N i = true from (castAdd_mem_basis_iff i).mp hx, endpointBasicVariable_true]
      exact hx
    · rw [show choices n N i = false from Bool.eq_false_of_not_eq_true
        (mt (castAdd_mem_basis_iff i).mpr hx), endpointBasicVariable_false]
      by_contra hs
      have hlo := dictionaryPoint_eq_lowerBound_of_notMem_basis hD hx
      have hhi := dictionaryPoint_eq_upperBound_of_notMem_basis hD hs
      have hwidth := lowerBound_lt_upperBound (by norm_num : (0 : K) ≤ 1 / 10)
        (by norm_num) (feasible_dictionaryPoint hD (feasible_dict N)) i
      exact hwidth.ne (hlo.symm.trans hhi)
  symm
  apply Finset.eq_of_subset_of_card_le
  · rintro _ hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbasic i
  · rw [hcard, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    simpa only [variablePair_endpointBasicVariable] using congrArg variablePair h

theorem endpointBasicVariable_mem_basis_iff (hN : N < 2 ^ n) (i : Fin n) (c : Bool) :
    endpointBasicVariable i c ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = c := by
  rw [basis_eq_image_choices (K := K) hN, Finset.mem_image]
  constructor
  · rintro ⟨j, _, h⟩
    have hpair := (endpointBasicVariableEquiv n).injective h
    have hji : j = i := congrArg Prod.fst hpair
    subst j
    exact congrArg Prod.snd hpair
  · rintro rfl
    exact ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem natAdd_mem_basis_iff (hN : N < 2 ^ n) (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = false := by
  simpa only [endpointBasicVariable_false] using endpointBasicVariable_mem_basis_iff (K := K) hN i false

/-- A coordinate pair contains exactly one nonbasic variable at a visited dictionary. -/
theorem eq_nonbasic_endpointBasicVariable_of_notMem (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    u = endpointBasicVariable (variablePair u) (!choices n N (variablePair u)) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
  change endpointBasicVariable i c ∉ (vertexDictionary (K := K) n N).basis at hu
  change endpointBasicVariable i c = endpointBasicVariable (variablePair (endpointBasicVariable i c))
    (!choices n N (variablePair (endpointBasicVariable i c)))
  rw [variablePair_endpointBasicVariable]
  congr 1
  have hne := mt (endpointBasicVariable_mem_basis_iff (K := K) hN i c).mpr hu
  cases c <;> cases h : choices n N i <;> simp_all

end UWCommons.KleeMinty.Chvatal
