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

open DeformedCube

variable {n N : ℕ}

private theorem castAdd_ne_natAdd (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- The endpoint choice encoded by the basis at index `N`. -/
@[expose] def choices (n N : ℕ) (i : Fin n) : Bool :=
  decide (Fin.castAdd n i ∈ (vertexDictionary n N).basis)

@[simp] theorem castAdd_mem_basis_iff (i : Fin n) :
    Fin.castAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = true :=
  decide_eq_true_iff.symm

@[simp] theorem vertexDictionary_zero (n : ℕ) :
    vertexDictionary n 0 = initialDictionary n := slackDictionary_kleeMinty.symm

/-- The public pivot laws give equivalence with the slack start and preserve the
number of basic variables throughout the indexed run. -/
private theorem vertexDictionary_invariants (hN : N < 2 ^ n) :
    (initialDictionary n).Equivalent (vertexDictionary n N) ∧
      (vertexDictionary n N).basis.card = n := by
  induction N with
  | zero =>
    rw [vertexDictionary_zero]
    refine ⟨Dictionary.Equivalent.refl _, ?_⟩
    have h : (initialDictionary n).basis = Finset.univ.map (Fin.natAddEmb n) := by
      ext u
      induction u using Fin.addCases with
      | left i =>
        apply iff_of_false (castAdd_notMem_slackDictionary_basis _ _ _ i)
        rintro h
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
        exact castAdd_ne_natAdd i j hj.symm
      | right i =>
        exact iff_of_true (natAdd_mem_slackDictionary_basis _ _ _ i)
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := ℚ) hstep
    obtain ⟨he, hl⟩ := (vertexDictionary n N).dantzigStep_eq_pivot_iff.mp h
    have hs := ((vertexDictionary n N).dantzigEntering_eq_some_iff.mp he).1
    have hr := ((vertexDictionary n N).blandLeaving_eq_some_iff.mp hl).1
    have hequiv := ((vertexDictionary n N).dantzigStep_eq_pivot_spec (feasible_dict N) h).1
    obtain ⟨hD, hcard⟩ := ih (by omega)
    change (vertexDictionary n N).pivot r s = vertexDictionary n (N + 1) at hp
    rw [← hp]
    exact ⟨hD.trans hequiv, ((vertexDictionary n N).card_pivot_basis hr hs).trans hcard⟩

theorem equivalent_vertexDictionary (hN : N < 2 ^ n) :
    (initialDictionary n).Equivalent (vertexDictionary n N) :=
  (vertexDictionary_invariants hN).1

private theorem basis_eq_image_choices (hN : N < 2 ^ n) :
    (vertexDictionary n N).basis = Finset.univ.image (fun i => facetVariable i (choices n N i)) := by
  obtain ⟨hD, hcard⟩ := vertexDictionary_invariants hN
  let D := vertexDictionary n N
  have hbasic (i : Fin n) : facetVariable i (choices n N i) ∈ D.basis := by
    by_cases hx : Fin.castAdd n i ∈ D.basis
    · rw [show choices n N i = true from decide_eq_true hx, facetVariable_true]
      exact hx
    · rw [show choices n N i = false from decide_eq_false hx, facetVariable_false]
      by_contra hs
      have hlo := dictionaryPoint_eq_lowerBound_of_notMem_basis hD hx
      have hhi := dictionaryPoint_eq_upperBound_of_notMem_basis hD hs
      have hwidth := lowerBound_lt_upperBound (by norm_num : (0 : ℚ) ≤ 1 / 10)
        (by norm_num) (feasible_dictionaryPoint hD (feasible_dict N)) i
      exact hwidth.ne (hlo.symm.trans hhi)
  symm
  apply Finset.eq_of_subset_of_card_le
  · rintro _ hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbasic i
  · rw [hcard, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    simpa only [variablePair_facetVariable] using congrArg variablePair h

theorem facetVariable_mem_basis_iff (hN : N < 2 ^ n) (i : Fin n) (c : Bool) :
    facetVariable i c ∈ (vertexDictionary n N).basis ↔ choices n N i = c := by
  rw [basis_eq_image_choices hN, Finset.mem_image]
  constructor
  · rintro ⟨j, _, h⟩
    have : j = i := by simpa only [variablePair_facetVariable] using congrArg variablePair h
    subst j
    cases hc : choices n N i <;> cases c
    · rfl
    · exact (castAdd_ne_natAdd i i (by simpa only [hc, facetVariable_true,
        facetVariable_false] using h.symm)).elim
    · exact (castAdd_ne_natAdd i i (by simpa only [hc, facetVariable_true,
        facetVariable_false] using h)).elim
    · rfl
  · rintro rfl
    exact ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem natAdd_mem_basis_iff (hN : N < 2 ^ n) (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = false := by
  simpa only [facetVariable_false] using facetVariable_mem_basis_iff hN i false

/-- A coordinate pair contains exactly one nonbasic variable at a visited dictionary. -/
theorem eq_nonbasic_facetVariable_of_notMem (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary n N).basis) :
    u = facetVariable (variablePair u) (!choices n N (variablePair u)) := by
  induction u using Fin.addCases with
  | left i =>
    have hc : choices n N i = false := by
      cases h : choices n N i
      · rfl
      · exact (hu ((castAdd_mem_basis_iff i).mpr h)).elim
    simp only [variablePair_castAdd, hc, Bool.not_false, facetVariable_true]
  | right i =>
    have hc : choices n N i = true := by
      cases h : choices n N i
      · exact (hu ((natAdd_mem_basis_iff hN i).mpr h)).elim
      · rfl
    simp only [variablePair_natAdd, hc, Bool.not_true, facetVariable_false]

end UWCommons.KleeMinty.Chvatal
