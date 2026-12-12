module

public import UWCommons.KleeMinty.NormalizedDictionary
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Endpoint choices in the pinned Chvátal dictionary

Frontier describes the basic variable in each coordinate pair by the
exclusive-or of successive bits of the dictionary index. Along the run the
pivot laws also identify each dictionary with the original slack program.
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

/-- The endpoint variable uses Frontier's convention for original variables and slacks. -/
theorem endpointBasicVariable_eq_var (i : Fin n) (b : Bool) :
    endpointBasicVariable i b = var i b := by
  cases b <;> rfl

/-- The upper endpoint is chosen exactly when the original variable is basic. -/
theorem choices_eq_flipped (i : Fin n) : choices n N i = flipped N i := by
  simp [choices, Basic, isX, pair]

/-- A choice bit differs from the corresponding index bit exactly when the next bit is set. -/
theorem choices_eq_testBit_xor (i : Fin n) :
    choices n N i = (N.testBit i ^^ N.testBit ((i : ℕ) + 1)) :=
  choices_eq_flipped i

/-- Each dictionary in the run has the same feasible solutions and objective as
the slack start. -/
theorem equivalent_vertexDictionary (hN : N < 2 ^ n) :
    (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) := by
  induction N with
  | zero =>
    rw [vertexDictionary_zero]
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := K) hstep
    have hequiv := ((vertexDictionary (K := K) n N).dantzigStep_eq_pivot_spec (feasible_dict N) h).1
    change (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n (N + 1) at hp
    rw [← hp]
    exact (ih (by omega)).trans hequiv

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem endpointBasicVariable_mem_basis_iff (i : Fin n) (c : Bool) :
    endpointBasicVariable i c ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = c := by
  rw [endpointBasicVariable_eq_var, mem_dict_basis, choices_eq_flipped]
  by_cases h : flipped N i = c
  · subst c
    exact iff_of_true (basic_var_self N i) rfl
  · have hc : c = !flipped N i := Bool.eq_not_iff.mpr (Ne.symm h)
    rw [hc]
    exact iff_of_false (not_basic_var_not N i) (Bool.not_ne_self _).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem natAdd_mem_basis_iff (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = false := by
  simpa only [endpointBasicVariable_false] using endpointBasicVariable_mem_basis_iff (K := K) i false

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A coordinate pair contains exactly one nonbasic variable at a visited dictionary. -/
theorem eq_nonbasic_endpointBasicVariable_of_notMem {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    u = endpointBasicVariable (variablePair u) (!choices n N (variablePair u)) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
  change endpointBasicVariable i c ∉ (vertexDictionary (K := K) n N).basis at hu
  change endpointBasicVariable i c = endpointBasicVariable (variablePair (endpointBasicVariable i c))
    (!choices n N (variablePair (endpointBasicVariable i c)))
  rw [variablePair_endpointBasicVariable]
  congr 1
  have hne := mt (endpointBasicVariable_mem_basis_iff (K := K) i c).mpr hu
  exact Bool.eq_not_iff.mpr (Ne.symm hne)

end UWCommons.KleeMinty.Chvatal
