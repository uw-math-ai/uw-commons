module

public import UWCommons.KleeMinty.DictionaryBasis
public import UWCommons.KleeMinty.HypercubeGraph
public import UWCommons.KleeMinty.Pivot
import UWCommons.KleeMinty.DictionaryFacets
import UWCommons.KleeMinty.FrontierEncoding
import Mathlib.Tactic.NormNum

/-!
# Edges of the normalized Chvátal dictionaries

At an indexed vertex, the nonbasic variables correspond to its incident edges.
On each such edge the released variable gives the parameter of the projected
dictionary ray in the original variable's units. At the other endpoint a
single coordinate choice has flipped.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty.Chvatal

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n N : ℕ}

private theorem tenth_nonneg : (0 : K) ≤ 1 / 10 := by norm_num
private theorem tenth_lt_half : (1 / 10 : K) < 1 / 2 := by norm_num

/-- The normalized basic point of the dictionary with index `N`. -/
@[expose] def vertex (n N : ℕ) : Fin n → K := dictionaryPoint (vertexDictionary (K := K) n N)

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

theorem vertex_mem_extremePoints (hN : N < 2 ^ n) :
    vertex (K := K) n N ∈ (feasibleSet (1 / 10 : K) n).extremePoints K := by
  rw [vertex_eq_endpointPoint hN]
  exact (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mpr ⟨_, rfl⟩

/-- At each indexed vertex, exactly the nonbasic dictionary variables vanish. -/
theorem liftDictionary_vertex_eq_zero_iff {u : Fin (n + n)} (hN : N < 2 ^ n) :
    liftDictionary (vertex (K := K) n N) u = 0 ↔ u ∉ (vertexDictionary (K := K) n N).basis := by
  rw [vertex_eq_endpointPoint hN]
  induction u using Fin.addCases with
  | left i =>
    rw [← endpointBasicVariable_true i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff]
  | right i =>
    rw [← endpointBasicVariable_false i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff]

private theorem nonbasic_pos_flipChoice_iff (hN : N < 2 ^ n) (i : Fin n) (u : Fin (n + n)) :
    (u ∉ (vertexDictionary (K := K) n N).basis ∧
      0 < liftDictionary (endpointPointOver (1 / 10 : K)
        (Function.update (reflectedChoices n N) i (!reflectedChoices n N i))) u) ↔
      u = endpointBasicVariable i (!reflectedChoices n N i) := by
  have h := scaledFacetVariable_entering_iff (K := K) tenth_nonneg tenth_lt_half
    (w := fun j => scale j) (fun j => scale_pos j) (reflectedChoices n N) i u
  change (dictionaryFacetVariable (K := K) u
    (endpointPointOver (1 / 10 : K) (reflectedChoices n N)) = 0 ∧
    0 < dictionaryFacetVariable (K := K) u
      (endpointPointOver (1 / 10 : K)
        (Function.update (reflectedChoices n N) i (!reflectedChoices n N i)))) ↔ _ at h
  rw [← vertex_eq_endpointPoint hN] at h
  simpa only [dictionaryFacetVariable_apply, liftDictionary_vertex_eq_zero_iff hN,
    facetIndex_eq_endpointBasicVariable] using h

/-- The nonbasic variable that becomes positive on an edge specifies the
unique coordinate to flip at the starting vertex. -/
theorem adjacent_eq_flip_of_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) {s : Fin (n + n)}
    (hs : s ∉ (vertexDictionary (K := K) n N).basis) (hpos : 0 < liftDictionary y s) :
    y = endpointPointOver (1 / 10 : K)
      (Function.update (reflectedChoices n N) (variablePair s) (!reflectedChoices n N (variablePair s))) := by
  rw [vertex_eq_endpointPoint hN] at hy
  obtain ⟨i, rfl⟩ := (adjacent_endpointPoint_iff_exists_flipChoice tenth_nonneg tenth_lt_half _ _).mp hy
  have hs' := (nonbasic_pos_flipChoice_iff hN i s).mp ⟨hs, hpos⟩
  rw [hs', variablePair_endpointBasicVariable]

/-- Each geometric neighbor lies on the line of its unique changed nonbasic variable, which is
positive at that neighbor. The other nonbasic variables stay at zero. -/
theorem adjacent_vertex_dictionaryRay (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) :
    ∃ s, s ∉ (vertexDictionary (K := K) n N).basis ∧ 0 < liftDictionary y s ∧
      y = dictionaryRayPoint (vertexDictionary (K := K) n N) s (liftDictionary y s) ∧
      ∀ u ∉ (vertexDictionary (K := K) n N).basis, u ≠ s → liftDictionary y u = 0 := by
  have hy' : Adjacent (1 / 10 : K) (endpointPointOver (1 / 10) (reflectedChoices n N)) y :=
    by simpa only [vertex_eq_endpointPoint (K := K) hN] using hy
  obtain ⟨i, rfl⟩ := (adjacent_endpointPoint_iff_exists_flipChoice tenth_nonneg tenth_lt_half _ _).mp hy'
  let s := endpointBasicVariable i (!reflectedChoices n N i)
  obtain ⟨hs, hpos⟩ := (nonbasic_pos_flipChoice_iff (K := K) hN i s).mpr rfl
  have hnonneg := (forall_dictionaryFacetVariable_nonneg_iff _).mpr hy.mem_extremePoints.2.1
  have hD := equivalent_vertexDictionary (K := K) hN
  have hzero (u : Fin (n + n)) (hu : u ∉ (vertexDictionary (K := K) n N).basis) (hne : u ≠ s) :
      liftDictionary (endpointPointOver (1 / 10 : K)
        (Function.update (reflectedChoices n N) i (!reflectedChoices n N i))) u = 0 := by
    have hle := le_of_not_gt fun hpos => hne ((nonbasic_pos_flipChoice_iff hN i u).mp ⟨hu, hpos⟩)
    exact hle.antisymm (by simpa only [dictionaryFacetVariable_apply] using hnonneg u)
  exact ⟨s, hs, hpos, eq_dictionaryRayPoint_of_other_nonbasic_zero hD hs _ hzero, hzero⟩

/-- Once the released nonbasic variable is known, its value at the adjacent
vertex is exactly the parameter that reaches the vertex along the ray. -/
theorem eq_dictionaryRayPoint_of_adjacent (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) (hpos : 0 < liftDictionary y u) :
    y = dictionaryRayPoint (vertexDictionary (K := K) n N) u (liftDictionary y u) := by
  obtain ⟨s, _, _, hline, hzero⟩ := adjacent_vertex_dictionaryRay hN hy
  have he : u = s := by
    by_contra hne
    exact hpos.ne' (hzero u hu hne)
  subst s
  exact hline

/-- Every neighbor makes exactly one nonbasic variable positive. -/
theorem adjacent_vertex_unique_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) :
    ∃! s, s ∉ (vertexDictionary (K := K) n N).basis ∧ 0 < liftDictionary y s := by
  obtain ⟨s, hs, hpos, -, hzero⟩ := adjacent_vertex_dictionaryRay hN hy
  exact ⟨s, ⟨hs, hpos⟩, fun u hu => by
    by_contra hne
    exact hu.2.ne' (hzero u hu.1 hne)⟩

/-- Conversely, every nonbasic variable at an indexed dictionary has a
unique geometric neighbor where it becomes positive. -/
theorem nonbasic_pos_at_unique_neighbor (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    ∃! y, Adjacent (1 / 10) (vertex (K := K) n N) y ∧ 0 < liftDictionary y u := by
  let a := reflectedChoices n N
  let i := variablePair u
  let y := endpointPointOver (1 / 10 : K) (Function.update a i (!a i))
  have hy : Adjacent (1 / 10) (vertex (K := K) n N) y := by
    rw [vertex_eq_endpointPoint hN]
    exact adjacent_flipChoice tenth_nonneg tenth_lt_half _ _
  have hpos := ((nonbasic_pos_flipChoice_iff (K := K) hN (variablePair u) u).mpr
    (eq_nonbasic_endpointBasicVariable_of_notMem hu)).2
  exact ⟨y, ⟨hy, hpos⟩, fun _ hy' =>
    adjacent_eq_flip_of_nonbasic_pos hN hy'.1 hu hy'.2⟩

/-- Every nonbasic variable defines an actual incident edge. The positive
coordinate of its far endpoint gives the entire feasible ray interval. -/
theorem nonbasic_ray_ends_at_unique_neighbor (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    let D := vertexDictionary (K := K) n N
    ∃! y, Adjacent (1 / 10) (vertex (K := K) n N) y ∧ 0 < liftDictionary y u ∧
      y = dictionaryRayPoint D u (liftDictionary y u) ∧
      ∀ t, dictionaryRayPoint D u t ∈ feasibleSet (1 / 10 : K) n ↔
        t ∈ Icc 0 (liftDictionary y u) := by
  obtain ⟨y, ⟨hy, hpos⟩, huniq⟩ := nonbasic_pos_at_unique_neighbor hN hu
  have hline := eq_dictionaryRayPoint_of_adjacent hN hy hu hpos
  refine ⟨y, ⟨hy, hpos, hline, fun t => ?_⟩, fun z hz => huniq z ⟨hz.1, hz.2.1⟩⟩
  have ⟨hx, hy⟩ := hy.mem_extremePoints
  exact feasible_dictionaryRayPoint_iff_of_extreme (equivalent_vertexDictionary hN) hx.1 hu
    hpos (hline ▸ hy)

/-- Each geometric gradient in dictionary units is the reduced cost, divided
by the positive scale used to normalize the last coordinate. -/
theorem nonbasicGradient_eq_scaled_objCoeff {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y =
      (vertexDictionary (K := K) (n + 1) N).objCoeff u / scale n := by
  rw [eq_dictionaryRayPoint_of_adjacent hN hy hu hpos]
  exact nonbasicGradient_dictionaryRayPoint (equivalent_vertexDictionary (K := K) hN) hu hpos.ne'

/-- The absolute last-coordinate gradient of every oriented edge, in the units
of its entering facet variable. The coordinate pair indexes the changed bound. -/
theorem abs_nonbasicGradient_eq_pow_div_scale {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    |nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y| =
      10 ^ (n - (variablePair u : ℕ)) / scale n := by
  rw [nonbasicGradient_eq_scaled_objCoeff hN hy hu hpos, abs_div, abs_objCoeff_eq_pow hu,
    abs_of_pos (scale_pos (K := K) n)]
  rfl

end UWCommons.KleeMinty.Chvatal
