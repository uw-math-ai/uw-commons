module

public import UWCommons.KleeMinty.NormalizedDictionary
public import UWCommons.KleeMinty.ReflectedPath
public import UWCommons.KleeMinty.DictionaryBasis

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-! # The normalized dictionary trajectory in reflected vertex order -/

public section

namespace UWCommons.KleeMinty

open Chvatal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n N : ℕ}

namespace Chvatal

open DeformedCube

/-- The actual basic solution satisfies the endpoint bound encoded by each Gray bit. -/
theorem vertex_eq_endpointPoint (hN : N < 2 ^ n) :
    vertex (K := K) n N = endpointPointOver (1 / 10 : K) (reflectedChoices n N) := by
  have hD := equivalent_indexedDictionary (K := K) hN
  apply eq_endpointPoint_of_eq_bound
  intro i
  cases h : reflectedChoices n N i
  · rw [ite_eq_right Bool.false_ne_true]
    apply dictionaryPoint_eq_lowerBound_of_notMem_basis hD
    change endpointBasicVariable i true ∉ dictionaryBasis (indexedDictionary (K := K) n N)
    rw [endpointBasicVariable_mem_basis_iff, h]
    exact Bool.false_ne_true
  · rw [ite_eq_left rfl]
    apply dictionaryPoint_eq_upperBound_of_notMem_basis hD
    change endpointBasicVariable i false ∉ dictionaryBasis (indexedDictionary (K := K) n N)
    rw [endpointBasicVariable_mem_basis_iff, h]
    exact Bool.false_ne_true.symm

end Chvatal

/-- The projected dictionary vertices are the reflected Gray-code endpoint points
in the same order. -/
theorem reflectedEndpointPoint_eq_dantzig_vertex (hN : N < 2 ^ n) :
    reflectedEndpointPoint (1 / 10) n N = vertex (K := K) n N :=
  (vertex_eq_endpointPoint hN).symm

/-- Each visit of the actual run, through termination, is the corresponding
endpoint point in the reflected path. -/
theorem normalizedVisit_eq_reflectedEndpointPoint (hN : N < 2 ^ n) :
    normalizedVisit (K := K) n N = reflectedEndpointPoint (1 / 10) n N :=
  (normalizedVisit_eq_vertex hN).trans (reflectedEndpointPoint_eq_dantzig_vertex hN).symm

namespace Chvatal

open Cslib.Algorithms.Lean.Simplex.KleeMinty
open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ}

/-- The last coordinate of the projected dictionary vertices strictly increases. -/
theorem vertex_last_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 2 ^ (n + 1)) :
    vertex (K := K) (n + 1) a (Fin.last n) < vertex (K := K) (n + 1) b (Fin.last n) := by
  have ha := hab.trans hb
  have hmono := reflectedEndpointPoint_last_strictMono (tenth_pos (K := K)) tenth_lt_half n
  simpa only [reflectedEndpointPoint_eq_dantzig_vertex ha, reflectedEndpointPoint_eq_dantzig_vertex hb] using
    hmono (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab

theorem vertex_injective (n : ℕ) : Function.Injective (fun i : Fin (2 ^ n) => vertex (K := K) n i) := by
  simpa only [reflectedEndpointPoint_eq_dantzig_vertex (Fin.isLt _)] using
    reflectedEndpointPoint_injective (K := K) tenth_nonneg tenth_lt_half n

/-- The cube's geometric vertices are exactly the projected indexed dictionaries.
For the actual run from the slack start, see `NormalizedWorstCase.extreme_iff`. -/
theorem mem_extremePoints_iff_indexed_vertex {y : Fin n → K} :
    y ∈ (feasibleSet (1 / 10 : K) n).extremePoints K ↔
      ∃ i : Fin (2 ^ n), vertex (K := K) n i = y := by
  simpa only [reflectedEndpointPoint_eq_dantzig_vertex (Fin.isLt _)] using
    mem_extremePoints_iff_reflectedEndpointPoint (x := y) tenth_nonneg tenth_lt_half

@[simp] theorem vertex_zero (n : ℕ) : vertex (K := K) n 0 = 0 := by
  rw [← reflectedEndpointPoint_eq_dantzig_vertex (Nat.two_pow_pos n), reflectedEndpointPoint_zero]

end Chvatal

end UWCommons.KleeMinty
