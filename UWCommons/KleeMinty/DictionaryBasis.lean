module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Endpoint choices in the pinned Chvátal dictionary

The basis records one endpoint choice per coordinate. Unfolding Frontier's
public paired-variable and basis definitions at this pin requires `import all`.
The membership lemmas use those definitions and Frontier's public basis theorem.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty

/-- The initial dictionary of Chvátal's program. The first block of variables is
the original variables and the second block is the upper-row slacks. -/
@[expose] def initialDictionary (n : ℕ) : Dictionary (Fin (n + n)) ℚ :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

namespace Chvatal

/-- The indexed dictionaries supplied by Cslib Frontier, specialized to rational coefficients. -/
abbrev vertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) ℚ := dict n N

/-- The endpoint choice encoded by the basis at index `N`. -/
@[expose] def choices (n N : ℕ) (i : Fin n) : Bool := flipped N i

variable {n N : ℕ}

/-- The endpoint choice is the Boolean difference of two consecutive index bits. -/
theorem choices_apply (i : Fin n) :
    choices n N i = (N.testBit i != N.testBit (i + 1)) := by
  rw [choices, flipped]

@[simp] theorem castAdd_mem_basis_iff (i : Fin n) :
    Fin.castAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = true := by
  simp only [mem_dict_basis, Basic, isX, pair, Fin.append_left, id, choices, eq_comm]

@[simp] theorem natAdd_mem_basis_iff (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = false := by
  simp only [mem_dict_basis, Basic, isX, pair, Fin.append_right, id, choices, eq_comm]

@[simp] theorem var_false (i : Fin n) : var i false = Fin.natAdd n i := by
  rw [var, ite_eq_right Bool.false_ne_true]

@[simp] theorem var_true (i : Fin n) : var i true = Fin.castAdd n i := by
  rw [var, ite_eq_left rfl]

theorem var_mem_basis_iff {M : ℕ} (i : Fin n) (c : Bool) :
    var i c ∈ (vertexDictionary n M).basis ↔ choices n M i = c := by
  cases c
  · simpa only [var_false] using (natAdd_mem_basis_iff (N := M) i)
  · simpa only [var_true] using (castAdd_mem_basis_iff (N := M) i)

theorem pair_var_eq (i : Fin n) (c : Bool) : pair (var i c) = i := by
  cases c <;> simp only [var_false, var_true, pair, Fin.append_left, Fin.append_right, id]

end Chvatal

end UWCommons.KleeMinty
