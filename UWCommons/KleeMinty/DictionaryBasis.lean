module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Endpoint choices in the pinned Chvátal dictionary

The basis records one endpoint choice per coordinate. The membership lemmas
use Frontier's public basis API. The private import of the full module provides
the equations for `flipped`, `var`, and `pair`, which are opaque to ordinary
imports at this pin.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty

/-- The initial dictionary of Chvátal's program. The first block of variables is
the original variables and the second block is the upper-row slacks. -/
@[expose] def initialDictionary (n : ℕ) : Dictionary (Fin (n + n)) ℚ :=
  slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)

namespace Chvatal

/-- Samuel Schlesinger's `KleeMinty.dict` in Cslib Frontier, specialized to
rational coefficients. The run theorem identifies which index is reached for
each pivot budget. -/
abbrev vertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) ℚ := dict n N

/-- The endpoint choice encoded by the basis at index `N`. -/
@[expose] def choices (n N : ℕ) (i : Fin n) : Bool := flipped N i

variable {n N : ℕ}

/-- The endpoint choice is the Boolean difference of two consecutive index bits. -/
theorem choices_apply (i : Fin n) :
    choices n N i = (N.testBit i != N.testBit (i + 1)) := by
  rw [choices, flipped]

@[simp] theorem var_false (i : Fin n) : var i false = Fin.natAdd n i := by
  rw [var, ite_eq_right Bool.false_ne_true]

@[simp] theorem var_true (i : Fin n) : var i true = Fin.castAdd n i := by
  rw [var, ite_eq_left rfl]

theorem var_mem_basis_iff {M : ℕ} (i : Fin n) (c : Bool) :
    var i c ∈ (vertexDictionary n M).basis ↔ choices n M i = c := by
  rw [mem_dict_basis]
  by_cases h : choices n M i = c
  · subst c
    exact ⟨fun _ => rfl, fun _ => basic_var_self M i⟩
  · refine iff_of_false ?_ h
    rw [Bool.eq_not_of_ne (Ne.symm h)]
    exact not_basic_var_not M i

@[simp] theorem castAdd_mem_basis_iff (i : Fin n) :
    Fin.castAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = true := by
  simpa only [var_true] using (var_mem_basis_iff (M := N) i true)

@[simp] theorem natAdd_mem_basis_iff (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = false := by
  simpa only [var_false] using (var_mem_basis_iff (M := N) i false)

theorem pair_var_eq (i : Fin n) (c : Bool) : pair (var i c) = i := by
  cases c <;> simp only [var_false, var_true, pair, Fin.append_left, Fin.append_right, id]

/-- A coordinate pair contains exactly one nonbasic variable at a visited dictionary. -/
theorem eq_nonbasic_var_of_notMem {u : Fin (n + n)} (hu : u ∉ (vertexDictionary n N).basis) :
    u = var (pair u) (!choices n N (pair u)) := by
  induction u using Fin.addCases with
  | left i =>
    have hi := Bool.eq_false_of_not_eq_true (fun h => hu ((castAdd_mem_basis_iff i).mpr h))
    simp only [pair, Fin.append_left, id, hi, Bool.not_false, var_true]
  | right i =>
    have hi := Bool.eq_true_of_not_eq_false (fun h => hu ((natAdd_mem_basis_iff i).mpr h))
    simp only [pair, Fin.append_right, id, hi, Bool.not_true, var_false]

/-- Distinct nonbasic variables have distinct absolute reduced costs. The closed
form for the costs is inherited from Frontier's indexed dictionary. -/
theorem objCoeff_abs_injective_on_nonbasic {u v : Fin (n + n)}
    (hu : u ∉ (vertexDictionary n N).basis) (hv : v ∉ (vertexDictionary n N).basis)
    (h : |(vertexDictionary n N).objCoeff u| = |(vertexDictionary n N).objCoeff v|) : u = v := by
  have abs_cost (i : Fin n) : |(cost n N i : ℚ)| = 10 ^ (n - 1 - (i : ℕ)) := by
    rw [cost, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℚ) ≤ 10) _)]
    have hsign (k : ℕ) : |(bitSign N k : ℚ)| = 1 := by
      unfold bitSign
      split <;> simp
    rw [hsign, hsign, mul_one, mul_one]
  rw [dict_objCoeff (mem_dict_basis.not.mp hu), dict_objCoeff (mem_dict_basis.not.mp hv),
    abs_cost, abs_cost] at h
  have he := (pow_right_inj₀ (by decide : (0 : ℚ) < 10) (by decide : (10 : ℚ) ≠ 1)).mp h
  have hp : pair u = pair v := by
    apply Fin.ext
    have := (pair u).isLt
    have := (pair v).isLt
    omega
  rw [eq_nonbasic_var_of_notMem hu, eq_nonbasic_var_of_notMem hv, hp]

end Chvatal

end UWCommons.KleeMinty
