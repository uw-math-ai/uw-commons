module

public import UWCommons.KleeMinty.DictionaryFacets
public import UWCommons.KleeMinty.DictionaryBasis
import UWCommons.KleeMinty.FrontierImplementation
public import UWCommons.KleeMinty.FrontierAPI
public import UWCommons.KleeMinty.Graph
public import UWCommons.KleeMinty.Pivot
public import UWCommons.KleeMinty.ReflectedTrajectory
import Mathlib.Tactic.Linarith

/-!
# Edges of the normalized Chvátal dictionaries

At an indexed vertex, the nonbasic variables correspond to its incident edges.
On each such edge the released variable gives the parameter of the projected
dictionary ray in the original variable's units. At the other endpoint a
single coordinate choice has flipped.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n N : ℕ}

private theorem abs_objCoeff_eq_pow {u : Fin (n + n)}
    (hu : u ∉ (indexedDictionary (K := K) n N).basis) :
    |(indexedDictionary (K := K) n N).objCoeff u| =
      10 ^ (n - 1 - (variablePair u : ℕ)) := by
  rw [indexedDictionary_eq_dict] at hu ⊢
  have hu' := fun h => hu (mem_dict_basis.mpr h)
  rw [dict_objCoeff hu', frontier_pair_eq, frontier_cost_eq, abs_mul, abs_mul,
    frontier_bitSign_abs_eq_one, frontier_bitSign_abs_eq_one,
    mul_one, mul_one, abs_of_nonneg (pow_nonneg (by norm_num : (0 : K) ≤ 10) _)]

/-- Distinct nonbasic variables in a Frontier Klee--Minty dictionary have
distinct absolute reduced costs. This injectivity is the tie-breaking fact
used to turn Dantzig's maximum reduced-cost choice into a strict comparison. -/
theorem objCoeff_abs_injective_on_nonbasic {u v : Fin (n + n)}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) n N))
    (hv : v ∉ dictionaryBasis (indexedDictionary (K := K) n N))
    (h : |dictionaryObjectiveCoefficient (indexedDictionary (K := K) n N) u| =
      |dictionaryObjectiveCoefficient (indexedDictionary (K := K) n N) v|) : u = v := by
  change u ∉ (indexedDictionary (K := K) n N).basis at hu
  change v ∉ (indexedDictionary (K := K) n N).basis at hv
  change |(indexedDictionary (K := K) n N).objCoeff u| =
    |(indexedDictionary (K := K) n N).objCoeff v| at h
  rw [abs_objCoeff_eq_pow hu, abs_objCoeff_eq_pow hv] at h
  have he := (pow_right_inj₀ (by norm_num : (0 : K) < 10) (by norm_num)).mp h
  have hp : variablePair u = variablePair v := by
    apply Fin.ext
    have := (variablePair u).isLt
    have := (variablePair v).isLt
    omega
  rw [eq_nonbasic_endpointBasicVariable_of_notMem hu, eq_nonbasic_endpointBasicVariable_of_notMem hv, hp]

theorem vertex_mem_extremePoints (hN : N < 2 ^ n) :
    vertex (K := K) n N ∈ (feasibleSet (1 / 10 : K) n).extremePoints K := by
  rw [vertex_eq_endpointPoint hN]
  exact (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mpr ⟨_, rfl⟩

/-- At each indexed vertex, exactly the nonbasic dictionary variables vanish. -/
theorem liftDictionary_vertex_eq_zero_iff {u : Fin (n + n)} (hN : N < 2 ^ n) :
    liftDictionary (vertex (K := K) n N) u = 0 ↔
      u ∉ dictionaryBasis (indexedDictionary (K := K) n N) := by
  change liftDictionary (vertex (K := K) n N) u = 0 ↔
    u ∉ (indexedDictionary (K := K) n N).basis
  rw [vertex_eq_endpointPoint hN]
  induction u using Fin.addCases with
  | left i =>
    rw [← endpointBasicVariable_true i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff]
  | right i =>
    rw [← endpointBasicVariable_false i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff]

private theorem nonbasic_pos_flipChoice_iff (hN : N < 2 ^ n) (i : Fin n) (u : Fin (n + n)) :
    (u ∉ dictionaryBasis (indexedDictionary (K := K) n N) ∧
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
    (hs : s ∉ dictionaryBasis (indexedDictionary (K := K) n N))
    (hpos : 0 < liftDictionary y s) :
    y = endpointPointOver (1 / 10 : K)
      (Function.update (reflectedChoices n N) (variablePair s) (!reflectedChoices n N (variablePair s))) := by
  rw [vertex_eq_endpointPoint hN] at hy
  obtain ⟨i, rfl⟩ := (adjacent_endpointPoint_iff_exists_flipChoice tenth_nonneg tenth_lt_half _ _).mp hy
  have hs' := (nonbasic_pos_flipChoice_iff hN i s).mp ⟨hs, hpos⟩
  rw [hs', variablePair_endpointBasicVariable]

/-- Every neighbor makes exactly one nonbasic variable positive. -/
theorem adjacent_vertex_unique_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) :
    ∃! s, s ∉ dictionaryBasis (indexedDictionary (K := K) n N) ∧
      0 < liftDictionary y s := by
  simpa only [dictionaryFacetVariable_apply, liftDictionary_vertex_eq_zero_iff hN] using
    (simplexPresentation_dictionaryFacetVariable n).existsUnique_enteringVariable hy

/-- Each geometric neighbor lies on the line of its unique changed nonbasic variable, which is
positive at that neighbor. The other nonbasic variables stay at zero. -/
theorem adjacent_vertex_dictionaryRay (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) :
    ∃ s, s ∉ dictionaryBasis (indexedDictionary (K := K) n N) ∧ 0 < liftDictionary y s ∧
      y = dictionaryRayPoint (indexedDictionary (K := K) n N) s (liftDictionary y s) ∧
      ∀ u ∉ dictionaryBasis (indexedDictionary (K := K) n N), u ≠ s →
        liftDictionary y u = 0 := by
  obtain ⟨s, ⟨hs, hpos⟩, huniq⟩ := adjacent_vertex_unique_nonbasic_pos hN hy
  have hnonneg := (forall_dictionaryFacetVariable_nonneg_iff _).mpr hy.mem_extremePoints.2.1
  have hzero (u : Fin (n + n)) (hu : u ∉ (indexedDictionary (K := K) n N).basis) (hne : u ≠ s) :
      liftDictionary y u = 0 := by
    have hle := le_of_not_gt fun hu' => hne (huniq u ⟨hu, hu'⟩)
    exact hle.antisymm (by simpa only [dictionaryFacetVariable_apply] using hnonneg u)
  exact ⟨s, hs, hpos,
    eq_dictionaryRayPoint_of_other_nonbasic_zero (equivalent_indexedDictionary hN) hs _ hzero, hzero⟩

/-- The released variable's value at the adjacent vertex is exactly the ray
parameter that reaches it. -/
theorem eq_dictionaryRayPoint_of_adjacent (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) {u : Fin (n + n)}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) n N))
    (hpos : 0 < liftDictionary y u) :
    y = dictionaryRayPoint (indexedDictionary (K := K) n N) u (liftDictionary y u) := by
  obtain ⟨s, _, _, hline, hzero⟩ := adjacent_vertex_dictionaryRay hN hy
  have he : u = s := by
    by_contra hne
    exact hpos.ne' (hzero u hu hne)
  subst s
  exact hline

/-- Conversely, every nonbasic variable at an indexed dictionary has a
unique geometric neighbor where it becomes positive. -/
theorem nonbasic_pos_at_unique_neighbor (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) n N)) :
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
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) n N)) :
    let D := indexedDictionary (K := K) n N
    ∃! y, Adjacent (1 / 10) (vertex (K := K) n N) y ∧ 0 < liftDictionary y u ∧
      y = dictionaryRayPoint D u (liftDictionary y u) ∧
      ∀ t, dictionaryRayPoint D u t ∈ feasibleSet (1 / 10 : K) n ↔
        t ∈ Icc 0 (liftDictionary y u) := by
  obtain ⟨y, ⟨hy, hpos⟩, huniq⟩ := nonbasic_pos_at_unique_neighbor hN hu
  have hline := eq_dictionaryRayPoint_of_adjacent hN hy hu hpos
  refine ⟨y, ⟨hy, hpos, hline, fun t => ?_⟩, fun z hz => huniq z ⟨hz.1, hz.2.1⟩⟩
  have ⟨hx, hy⟩ := hy.mem_extremePoints
  exact feasible_dictionaryRayPoint_iff_of_extreme (equivalent_indexedDictionary hN) hx.1 hu
    hpos (hline ▸ hy)

/-- For any nonbasic entrant, the finite ratio test pivots to the corresponding
geometric neighbor. The old basic variable in the same coordinate pair leaves,
and its positive ratio is strictly smaller than every competing ratio. -/
theorem ratioTest_pivots_to_neighbor (hN : N < 2 ^ n) {s : Fin (n + n)}
    (hs : s ∉ dictionaryBasis (indexedDictionary (K := K) n N)) :
    let D := indexedDictionary (K := K) n N
    let a := reflectedChoices n N
    let i := variablePair s
    let r := endpointBasicVariable i (a i)
    let y := endpointPointOver (1 / 10 : K) (Function.update a i (!a i))
    dictionaryLeaving D s = some r ∧ 0 < dictionaryRatio D s r ∧
      (∀ u ∈ dictionaryBasis D, u ≠ r → dictionaryCoefficient D u s < 0 →
        dictionaryRatio D s r < dictionaryRatio D s u) ∧
      dictionaryPoint (dictionaryPivot D r s) = y := by
  let D := indexedDictionary (K := K) n N
  let a := reflectedChoices n N
  let i := variablePair s
  let r := endpointBasicVariable i (a i)
  let b := Function.update a i (!a i)
  let y := endpointPointOver (1 / 10 : K) b
  let t := liftDictionary y s
  change D.blandLeaving s = some r ∧ 0 < D.ratio s r ∧ _ ∧ dictionaryPoint (D.pivot r s) = y
  have hD := equivalent_indexedDictionary (K := K) hN
  have hy : Adjacent (1 / 10) (vertex (K := K) n N) y := by
    rw [vertex_eq_endpointPoint hN]
    exact adjacent_flipChoice tenth_nonneg tenth_lt_half a i
  have ht : 0 < t :=
    ((nonbasic_pos_flipChoice_iff (K := K) hN i s).mpr
      (eq_nonbasic_endpointBasicVariable_of_notMem hs)).2
  have hline := eq_dictionaryRayPoint_of_adjacent hN hy hs ht
  have hr : r ∈ D.basis := (endpointBasicVariable_mem_basis_iff i (a i)).mpr rfl
  have hvalue (u : Fin (n + n)) (hu : u ∈ D.basis) :
      liftDictionary y u = D.rhs u + t * D.coeff u s := by
    rw [show y = dictionaryRayPoint D s t from hline, liftDictionary_dictionaryRayPoint hD hs]
    change D.basicSolution u + t * D.ray s u = D.rhs u + t * D.coeff u s
    rw [D.basicSolution_of_mem hu, D.ray_of_mem hu hs]
  have hx : liftDictionary (vertex (K := K) n N) = D.basicSolution :=
    liftDictionary_projectDictionary hD D.isSolution_basicSolution
  have hrhs : 0 < D.rhs r := by
    have hfeas := (liftDictionary_mem_feasibleSet_iff hD _).mpr hy.mem_extremePoints.1.1
    rw [hx] at hfeas
    have hnonneg := (D.mem_feasibleSet.mp hfeas).2 r
    have hne : liftDictionary (vertex (K := K) n N) r ≠ 0 := fun hz =>
      (liftDictionary_vertex_eq_zero_iff hN).mp hz hr
    rw [hx, D.basicSolution_of_mem hr] at hne
    rw [D.basicSolution_of_mem hr] at hnonneg
    exact hnonneg.lt_of_ne hne.symm
  have hz : liftDictionary y r = 0 := by
    apply (liftDictionary_var_endpointPoint_eq_zero_iff b i (a i)).mpr
    simpa only [b, Function.update_self] using Bool.not_ne_self (a i)
  have hrow : D.rhs r = t * (-D.coeff r s) := by
    rw [hvalue r hr] at hz
    linarith
  have hcoeff : D.coeff r s < 0 := by
    rw [hrow] at hrhs
    exact neg_pos.mp (pos_of_mul_pos_right hrhs ht.le)
  have hratio : D.ratio s r = t := by
    rw [Dictionary.ratio]
    exact (div_eq_iff (neg_pos.mpr hcoeff).ne').mpr hrow
  have hstrict (u : Fin (n + n)) (hu : u ∈ D.basis) (hur : u ≠ r) (hneg : D.coeff u s < 0) :
      D.ratio s r < D.ratio s u := by
    have hnonzero : liftDictionary y u ≠ 0 := by
      obtain ⟨⟨j, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
      have hc := (endpointBasicVariable_mem_basis_iff j c).mp hu
      have hji : j ≠ i := by
        rintro rfl
        exact hur (congrArg (endpointBasicVariable i) hc.symm)
      intro hzero
      exact (liftDictionary_var_endpointPoint_eq_zero_iff b j c).mp hzero
        ((Function.update_of_ne hji _ _).trans hc)
    have hfeas := (liftDictionary_mem_feasibleSet_iff hD _).mpr hy.mem_extremePoints.2.1
    have hpos := ((D.mem_feasibleSet.mp hfeas).2 u).lt_of_ne hnonzero.symm
    rw [hvalue u hu] at hpos
    change (0 : K) < D.rhs u + t * D.coeff u s at hpos
    rw [hratio]
    exact (lt_div_iff₀ (neg_pos.mpr hneg)).mpr (by linarith only [hpos])
  have hleave := D.blandLeaving_eq_some_iff.mpr ⟨hr, hcoeff, fun u hu hneg => by
    rcases eq_or_ne u r with rfl | hne
    · rfl
    · exact (hstrict u hu hne hneg).le, fun u hu hneg heq => by
    by_contra! hlt
    exact (hstrict u hu hlt.ne hneg).ne heq.symm⟩
  refine ⟨hleave, hratio.symm ▸ ht, hstrict, ?_⟩
  rw [show dictionaryPoint (D.pivot r s) = dictionaryRayPoint D s (D.ratio s r) from
    dictionaryPoint_pivot hr hs hcoeff.ne, hratio]
  exact hline.symm

/-- Each geometric gradient in dictionary units is the reduced cost, divided
by the positive scale used to normalize the last coordinate. -/
theorem nonbasicGradient_eq_scaled_objCoeff {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N))
    (hpos : 0 < liftDictionary y u) :
    nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y =
      dictionaryObjectiveCoefficient (indexedDictionary (K := K) (n + 1) N) u / scale n := by
  rw [eq_dictionaryRayPoint_of_adjacent hN hy hu hpos]
  exact nonbasicGradient_dictionaryRayPoint (equivalent_indexedDictionary (K := K) hN) hu hpos.ne'

/-- The absolute last-coordinate gradient of every oriented edge, in the units
of its entering facet variable. The coordinate pair indexes the changed bound. -/
theorem abs_nonbasicGradient_eq_pow_div_scale {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N))
    (hpos : 0 < liftDictionary y u) :
    |nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y| =
      10 ^ (n - (variablePair u : ℕ)) / scale n := by
  rw [nonbasicGradient_eq_scaled_objCoeff hN hy hu hpos, abs_div]
  change |(indexedDictionary (K := K) (n + 1) N).objCoeff u| / |scale n| =
    10 ^ (n - (variablePair u : ℕ)) / scale n
  rw [abs_objCoeff_eq_pow hu, abs_of_pos (scale_pos (K := K) n)]
  rfl

end UWCommons.KleeMinty.Chvatal
