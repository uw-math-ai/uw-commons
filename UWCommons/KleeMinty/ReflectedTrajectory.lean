module

public import UWCommons.KleeMinty.NormalizedDictionary
public import UWCommons.KleeMinty.ReflectedPath
public import UWCommons.KleeMinty.DictionaryBasis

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
  have hD := equivalent_vertexDictionary (K := K) hN
  apply eq_endpointPoint_of_eq_bound
  intro i
  cases h : reflectedChoices n N i
  · rw [ite_eq_right Bool.false_ne_true]
    apply dictionaryPoint_eq_lowerBound_of_notMem_basis hD
    rw [← endpointBasicVariable_true i, endpointBasicVariable_mem_basis_iff, h]
    exact Bool.false_ne_true
  · rw [ite_eq_left rfl]
    apply dictionaryPoint_eq_upperBound_of_notMem_basis hD
    rw [← endpointBasicVariable_false i, endpointBasicVariable_mem_basis_iff, h]
    exact Bool.false_ne_true.symm

end Chvatal

/-- The projected dictionary vertices are the Gray-code vertices in the same order. -/
theorem reflectedVertex_eq_dantzig_vertex (hN : N < 2 ^ n) :
    reflectedVertex (1 / 10) n N = vertex (K := K) n N :=
  (vertex_eq_endpointPoint hN).symm

/-- Each visit of the actual run, through termination, is the corresponding
vertex of the reflected path. -/
theorem normalizedVisit_eq_reflectedVertex (hN : N < 2 ^ n) :
    normalizedVisit (K := K) n N = reflectedVertex (1 / 10) n N :=
  (normalizedVisit_eq_vertex hN).trans (reflectedVertex_eq_dantzig_vertex hN).symm

end UWCommons.KleeMinty
