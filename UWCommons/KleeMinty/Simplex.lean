module

public import UWCommons.KleeMinty.DictionaryBasis
public import UWCommons.KleeMinty.DictionaryFacets
public import UWCommons.KleeMinty.ConvexGeometry.GeometricSimplex
public import UWCommons.KleeMinty.NormalizedDictionary
public import UWCommons.KleeMinty.Pivot
public import UWCommons.KleeMinty.Polytope
public import UWCommons.KleeMinty.ReflectedPath
import UWCommons.KleeMinty.FrontierEncoding
import UWCommons.KleeMinty.Hull
import UWCommons.KleeMinty.PolyhedronAffineSpan
import UWCommons.KleeMinty.ScaledSimplex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Klee–Minty worst case in normalized coordinates

The normalized instance gives the exponential pivot count of Klee and Minty,
*How Good Is the Simplex Algorithm?*, *Inequalities III* (1972), §4,
pp. 162–164, §7, pp. 171–174, and (36), p. 174
([source scan][KleeMinty]), using the program attributed to Chvátal's
*Linear Programming*, Chapter 4, in Samuel Schlesinger's Cslib Frontier
development. The real witness has dimension `n` and `2 * n` facets, giving
the paper's displayed bound for class `(d, 2d)`. For each positive
dimension `d`, the bound asserts the existence of a full-dimensional
simple real `d`-polytope with `2 * d` facets and a simplex path of at least
`2 ^ d - 1` steps. Equation (31) gives the reflected order, and (33)
compares gradients in the units of the affine facet variables.

In every dimension the all-slack start takes exactly `2 ^ n - 1` pivots.
The path traverses edges of the normalized cube at `ε = 1/10` and visits
each of its `2 ^ n` geometric vertices once. In positive dimension the last
coordinate strictly increases from its unique minimum at the origin to its
unique maximum at the last unit vector. Each chosen edge has a positive
gradient that strictly exceeds the gradients toward all other neighbors,
measured per unit of the entering lifted variable.

Frontier's `Dictionary.dantzigEntering` maximizes positive reduced cost over
nonbasic variables. Its `Dictionary.blandLeaving` minimizes
`rhs i / -coeff i s` among basic rows with `coeff i s < 0` for entrant `s`.
Both rules select the smallest variable index among tied candidates.
Frontier supplies the exact run length, the indexed dictionaries and the
unnormalized optimum. `Chvatal.initialDictionary` initializes the triangular
program with the slacks in the basis. `normalizedVisit` projects the output
of the dictionary run from that start. The explicit `Chvatal.vertexDictionary`
has Frontier's bit-indexed basis, and the run theorem proves that the actual
pivots reach these dictionaries in that order. `dictionaryPoint` projects
the basic solution of an arbitrary input dictionary. `liftDictionary` applies
the inverse triangular map to arbitrary normalized points and adds the
original upper-row slacks. The
`NormalizedWorstCase.optimal` and `NormalizedWorstCase.unique_optimum` fields
quantify over the whole normalized feasible set.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set Matrix Cslib.Algorithms.Lean.Simplex UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Chvatal

open DeformedCube

namespace Chvatal

/-- The normalized basic point of the dictionary with index `N`. -/
@[expose] def vertex (n N : ℕ) : Fin n → K := dictionaryPoint (vertexDictionary (K := K) n N)

end Chvatal

/-- Full normalized worst-case statement for the imported dictionary rule.
The `run` field identifies each indexed dictionary with the output of the
slack-start run. At every budget below termination, `pivot_edge` supplies the
pivot for `pivot_ratio` and `pivot_gradient`. Each nonbasic ray runs along an
edge up to a unique endpoint by `nonbasic_ray`, and each neighbor has exactly
one positive entering variable by `Chvatal.adjacent_vertex_unique_nonbasic_pos`.
The finite visit indices include the initial and terminal vertices. -/
structure NormalizedWorstCase (n : ℕ) : Prop where
  full_dimensional : affineSpan K (feasibleSet (1 / 10 : K) n) = ⊤
  facets : Nat.card {F : Set (Fin n → K) // IsFacet (1 / 10) F} = 2 * n
  simple {y : Fin n → K} (hy : y ∈ (feasibleSet (1 / 10 : K) n).extremePoints K) :
    Nat.card {F : Set (Fin n → K) // IsFacet (1 / 10) F ∧ y ∈ F} = n
  run (fuel : ℕ) :
    (initialDictionary (K := K) n).dantzigRun fuel =
      if fuel < 2 ^ n - 1 then .outOfFuel (Chvatal.vertexDictionary (K := K) n fuel)
      else .optimal (Chvatal.vertexDictionary (K := K) n (2 ^ n - 1))
  start : normalizedVisit (K := K) n 0 = 0
  start_strict_minimum (i : Fin n) (hi : i.val + 1 = n) {y : Fin n → K}
      (hy : y ∈ feasibleSet (1 / 10 : K) n) (hne : y ≠ normalizedVisit (K := K) n 0) :
    normalizedVisit (K := K) n 0 i < y i
  extreme_iff (y : Fin n → K) :
    y ∈ (feasibleSet (1 / 10 : K) n).extremePoints K ↔
      ∃ i : Fin (2 ^ n), normalizedVisit (K := K) n i = y
  distinct : Function.Injective (fun i : Fin (2 ^ n) => normalizedVisit (K := K) n i)
  polytope : feasibleSet (1 / 10 : K) n =
    convexHull K (range (fun i : Fin (2 ^ n) => normalizedVisit (K := K) n i))
  nonbasic_ray (k : Fin (2 ^ n)) {u : Fin (n + n)}
      (hu : u ∉ (Chvatal.vertexDictionary (K := K) n k).basis) :
    let D := Chvatal.vertexDictionary (K := K) n k
    ∃! y, Adjacent (1 / 10) (normalizedVisit (K := K) n k) y ∧ 0 < liftDictionary y u ∧
      y = dictionaryRayPoint D u (liftDictionary y u) ∧
      ∀ t, dictionaryRayPoint D u t ∈ feasibleSet (1 / 10 : K) n ↔
        t ∈ Icc 0 (liftDictionary y u)
  pivot_edge {k : ℕ} (hk : k < 2 ^ n - 1) :
    ∃ r s, (Chvatal.vertexDictionary (K := K) n k).dantzigStep = .pivot r s ∧
      (Chvatal.vertexDictionary (K := K) n k).pivot r s = Chvatal.vertexDictionary (K := K) n (k + 1) ∧
      Adjacent (1 / 10) (normalizedVisit (K := K) n k) (normalizedVisit (K := K) n (k + 1))
  pivot_ratio {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : (Chvatal.vertexDictionary (K := K) n k).dantzigStep = .pivot r s) :
    let D := Chvatal.vertexDictionary (K := K) n k
    0 < D.ratio s r ∧
      ∀ u ∈ D.basis, u ≠ r → D.coeff u s < 0 → D.ratio s r < D.ratio s u
  pivot_gradient {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : (Chvatal.vertexDictionary (K := K) n k).dantzigStep = .pivot r s)
      (i : Fin n) (hi : i.val + 1 = n) :
    0 < liftDictionary (normalizedVisit (K := K) n (k + 1)) s ∧
      0 < nonbasicGradient (Chvatal.vertexDictionary (K := K) n k) i s
        (normalizedVisit (K := K) n (k + 1)) ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (normalizedVisit (K := K) n k) y →
        y ≠ normalizedVisit (K := K) n (k + 1) →
        ∀ u ∉ (Chvatal.vertexDictionary (K := K) n k).basis, 0 < liftDictionary y u →
          nonbasicGradient (Chvatal.vertexDictionary (K := K) n k) i u y <
            nonbasicGradient (Chvatal.vertexDictionary (K := K) n k) i s (normalizedVisit (K := K) n (k + 1))
  optimal (i : Fin n) (hi : i.val + 1 = n) :
    IsGreatest ((fun y : Fin n → K => y i) '' feasibleSet (1 / 10 : K) n) 1
  terminal (i : Fin n) (hi : i.val + 1 = n) :
    normalizedVisit (K := K) n (2 ^ n - 1) i = 1
  unique_optimum (i : Fin n) (hi : i.val + 1 = n) {y : Fin n → K}
      (hy : y ∈ feasibleSet (1 / 10 : K) n) :
    y i = 1 ↔ y = normalizedVisit (K := K) n (2 ^ n - 1)
  improving {a b : ℕ} (hab : a < b) (hb : b < 2 ^ n)
      (i : Fin n) (hi : i.val + 1 = n) :
    normalizedVisit (K := K) n a i < normalizedVisit (K := K) n b i

/-- Every feasible point has last coordinate at most the terminal objective
value, which is one. -/
theorem NormalizedWorstCase.last_le_terminal {n : ℕ}
    (h : NormalizedWorstCase (K := K) n) (i : Fin n) (hi : i.val + 1 = n)
    {y : Fin n → K} (hy : y ∈ feasibleSet (1 / 10 : K) n) :
    y i ≤ normalizedVisit (K := K) n (2 ^ n - 1) i := by
  rw [h.terminal i hi]
  exact (h.optimal i hi).2 (mem_image_of_mem _ hy)

/-- Before termination, the dictionary returned at budget `k` performs a
strict minimum-ratio pivot to the next normalized vertex. In positive
dimension the entering variable also gives the unique largest positive
gradient among geometric edges, in the original dictionary units. -/
theorem NormalizedWorstCase.exists_strict_pivot {n : ℕ}
    (h : NormalizedWorstCase (K := K) n) {k : ℕ} (hk : k < 2 ^ n - 1)
    (i : Fin n) (hi : i.val + 1 = n) :
    let D := Chvatal.vertexDictionary (K := K) n k
    let x := normalizedVisit (K := K) n k
    let z := normalizedVisit (K := K) n (k + 1)
    ∃ r s, (Chvatal.initialDictionary (K := K) n).dantzigRun k = .outOfFuel D ∧
      D.dantzigStep = .pivot r s ∧ D.pivot r s = Chvatal.vertexDictionary (K := K) n (k + 1) ∧
      Adjacent (1 / 10) x z ∧ 0 < D.ratio s r ∧
      (∀ u ∈ D.basis, u ≠ r → D.coeff u s < 0 → D.ratio s r < D.ratio s u) ∧
      0 < liftDictionary z s ∧ 0 < nonbasicGradient D i s z ∧
      ∀ y, Adjacent (1 / 10) x y → y ≠ z →
        ∀ u ∉ D.basis, 0 < liftDictionary y u →
          nonbasicGradient D i u y < nonbasicGradient D i s z := by
  obtain ⟨r, s, hstep, hnext, hedge⟩ := h.pivot_edge hk
  obtain ⟨hratio, hratios⟩ := h.pivot_ratio hk hstep
  obtain ⟨hpos, hgradient, hgradients⟩ := h.pivot_gradient hk hstep i hi
  exact ⟨r, s, (h.run k).trans (ite_eq_left hk), hstep, hnext, hedge, hratio, hratios,
    hpos, hgradient, fun y hy => hgradients (y := y) hy⟩

namespace Chvatal

open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {n N : ℕ}

private theorem tenth_nonneg : (0 : K) ≤ 1 / 10 := by norm_num
private theorem tenth_lt_half : (1 / 10 : K) < 1 / 2 := by norm_num

/-- Before and at termination, a run with fuel `k` projects to the normalized
basic solution of Frontier's dictionary indexed by `k`. -/
theorem _root_.UWCommons.KleeMinty.normalizedVisit_eq_vertex {k : ℕ} (hk : k < 2 ^ n) :
    normalizedVisit (K := K) n k = vertex (K := K) n k := by
  rw [normalizedVisit_eq_frontier_dictionary, min_eq_left (by omega)]
  rfl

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

/-- The projected dictionary vertices are the Gray-code vertices in the same order. -/
theorem _root_.UWCommons.KleeMinty.reflectedVertex_eq_dantzig_vertex (hN : N < 2 ^ n) :
    reflectedVertex (1 / 10) n N = vertex (K := K) n N :=
  (vertex_eq_endpointPoint hN).symm

/-- Each visit of the actual run, through termination, is the corresponding
vertex of the reflected path. -/
theorem _root_.UWCommons.KleeMinty.normalizedVisit_eq_reflectedVertex (hN : N < 2 ^ n) :
    normalizedVisit (K := K) n N = reflectedVertex (1 / 10) n N :=
  (normalizedVisit_eq_vertex hN).trans (reflectedVertex_eq_dantzig_vertex hN).symm

/-- The last coordinate of the projected dictionary vertices strictly increases. -/
theorem vertex_last_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 2 ^ (n + 1)) :
    vertex (K := K) (n + 1) a (Fin.last n) < vertex (K := K) (n + 1) b (Fin.last n) := by
  have ha := hab.trans hb
  have hmono := reflectedVertex_last_strictMono (show (0 : K) < 1 / 10 by norm_num) tenth_lt_half n
  simpa only [reflectedVertex_eq_dantzig_vertex ha, reflectedVertex_eq_dantzig_vertex hb] using
    hmono (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab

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

theorem vertex_injective (n : ℕ) : Function.Injective (fun i : Fin (2 ^ n) => vertex (K := K) n i) := by
  simpa only [reflectedVertex_eq_dantzig_vertex (Fin.isLt _)] using
    reflectedVertex_injective (K := K) tenth_nonneg tenth_lt_half n

/-- Every geometric vertex occurs in the normalized run. -/
theorem mem_extremePoints_iff_visit {y : Fin n → K} :
    y ∈ (feasibleSet (1 / 10 : K) n).extremePoints K ↔
      ∃ i : Fin (2 ^ n), vertex (K := K) n i = y := by
  simpa only [reflectedVertex_eq_dantzig_vertex (Fin.isLt _)] using
    mem_extremePoints_iff_reflectedVertex (x := y) tenth_nonneg tenth_lt_half

@[simp] theorem vertex_zero (n : ℕ) : vertex (K := K) n 0 = 0 := by
  rw [← reflectedVertex_eq_dantzig_vertex (Nat.two_pow_pos n), reflectedVertex_zero]

/-- An actual step before the terminal dictionary is a pivot to the next geometric vertex. -/
theorem dantzigStep_edge (hN : N < 2 ^ n - 1) :
    ∃ r s, (vertexDictionary (K := K) n N).dantzigStep = .pivot r s ∧
      (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n (N + 1) ∧
      Adjacent (1 / 10) (vertex (K := K) n N) (vertex (K := K) n (N + 1)) := by
  obtain ⟨r, s, hs, hp⟩ := dantzigStep_dict (K := K) hN
  refine ⟨r, s, hs, hp, ?_⟩
  rw [← reflectedVertex_eq_dantzig_vertex (by omega : N < 2 ^ n),
    ← reflectedVertex_eq_dantzig_vertex (by omega : N + 1 < 2 ^ n)]
  exact adjacent_reflectedVertex_succ tenth_nonneg tenth_lt_half hN

/-- When the selected step is the supplied pivot, it reaches the next indexed
dictionary and traverses a geometric edge. -/
theorem pivot_eq_next_and_adjacent (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n (N + 1) ∧
      Adjacent (1 / 10) (vertex (K := K) n N) (vertex (K := K) n (N + 1)) := by
  obtain ⟨r', s', hstep', hpivot, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  exact ⟨hpivot, hadj⟩

/-- The leaving and entering variables lie in the pair of the lowest zero bit.
In the normalized geometry this is precisely the endpoint choice that flips. -/
theorem dantzigStep_at_first_zero_bit (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    (vertexDictionary (K := K) n N).dantzigStep =
      .pivot (endpointBasicVariable i (reflectedChoices n N i)) (endpointBasicVariable i (!reflectedChoices n N i)) ∧
      reflectedChoices n (N + 1) = Function.update (reflectedChoices n N) i (!reflectedChoices n N i) := by
  exact ⟨dantzigStep_dict_eq_pivot_endpointVariables hN hi hfirst,
    reflectedChoices_succ_of_lowest_zero hi hfirst⟩

/-- The selected dictionary ray traverses the geometric edge up to the ratio of its leaving
row. The ratio is strictly positive for every pivot on this trajectory. -/
theorem dantzigStep_sweeps_edge (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    0 < (vertexDictionary (K := K) n N).ratio s r ∧
      segment K (vertex (K := K) n N) (vertex (K := K) n (N + 1)) =
        dictionaryRayPoint (vertexDictionary (K := K) n N) s '' Icc 0 ((vertexDictionary (K := K) n N).ratio s r) := by
  obtain ⟨hp, hadj⟩ := pivot_eq_next_and_adjacent hN hstep
  obtain ⟨hs, _, _, hr, hc, _⟩ := dantzigStep_pivot_facts hstep
  have hfeas := feasible_dict (K := K) (n := n) N
  refine ⟨lt_of_le_of_ne ((vertexDictionary (K := K) n N).ratio_nonneg hfeas hr hc) ?_, ?_⟩
  · intro hzero
    have heq := dictionaryPoint_pivot hr hs hc.ne
    rw [hp, ← hzero, dictionaryRayPoint_zero] at heq
    exact hadj.1 heq.symm
  · have hsegment := segment_dictionaryPoint_dantzigPivot hfeas hstep
    rw [hp] at hsegment
    exact hsegment

/-- The selected ratio is positive and strictly smaller than that of every
other limiting basic row. -/
theorem dantzigStep_strictly_minimizes_ratio (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    let D := vertexDictionary (K := K) n N
    0 < D.ratio s r ∧ ∀ u ∈ D.basis, u ≠ r → D.coeff u s < 0 → D.ratio s r < D.ratio s u := by
  let D := vertexDictionary (K := K) n N
  refine ⟨(dantzigStep_sweeps_edge hN hstep).1, ?_⟩
  obtain ⟨hp, hadj⟩ := pivot_eq_next_and_adjacent hN hstep
  obtain ⟨hs, _, _, hr, hc, _⟩ := dantzigStep_pivot_facts hstep
  have hD := equivalent_vertexDictionary (K := K) (show N < 2 ^ n by omega)
  have hpoint := dictionaryPoint_pivot hr hs hc.ne
  rw [hp] at hpoint
  intro u hu hne hneg
  have hbasic : u ∈ (vertexDictionary (K := K) n (N + 1)).basis :=
    hp ▸ D.mem_pivot_basis.mpr (.inr ⟨hu, hne⟩)
  have hnonzero : liftDictionary (vertex (K := K) n (N + 1)) u ≠ 0 := fun h =>
    (liftDictionary_vertex_eq_zero_iff (by omega : N + 1 < 2 ^ n)).mp h hbasic
  have hfeasible := (liftDictionary_mem_feasibleSet_iff hD _).mpr hadj.mem_extremePoints.2.1
  have hpos := lt_of_le_of_ne ((D.mem_feasibleSet.mp hfeasible).2 u) hnonzero.symm
  change 0 < liftDictionary (dictionaryPoint (vertexDictionary (K := K) n (N + 1))) u at hpos
  rw [hpoint, liftDictionary_dictionaryRayPoint hD hs] at hpos
  change 0 < D.basicSolution u + D.ratio s r * D.ray s u at hpos
  rw [D.basicSolution_of_mem hu, D.ray_of_mem hu hs] at hpos
  exact (lt_div_iff₀ (neg_pos.mpr hneg)).mpr (by linarith)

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
  obtain ⟨s, hs, hspos, hline, _⟩ := adjacent_vertex_dictionaryRay hN hy
  obtain rfl : u = s := (adjacent_vertex_unique_nonbasic_pos hN hy).unique ⟨hu, hpos⟩ ⟨hs, hspos⟩
  refine ⟨y, ⟨hy, hpos, hline, fun t => ?_⟩, fun z hz => huniq z ⟨hz.1, hz.2.1⟩⟩
  have ⟨hx, hy⟩ := hy.mem_extremePoints
  exact feasible_dictionaryRayPoint_iff_of_extreme (equivalent_vertexDictionary hN) hx.1 hs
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

/-- Distinct nonbasic variables have distinct absolute reduced costs. -/
theorem objCoeff_abs_injective_on_nonbasic {u v : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) (hv : v ∉ (vertexDictionary (K := K) n N).basis)
    (h : |(vertexDictionary (K := K) n N).objCoeff u| = |(vertexDictionary (K := K) n N).objCoeff v|) : u = v := by
  rw [abs_objCoeff_eq_pow hu, abs_objCoeff_eq_pow hv] at h
  have he := (pow_right_inj₀ (by norm_num : (0 : K) < 10) (by norm_num)).mp h
  have hp : variablePair u = variablePair v := by
    apply Fin.ext
    have := (variablePair u).isLt
    have := (variablePair v).isLt
    omega
  rw [eq_nonbasic_endpointBasicVariable_of_notMem hu, eq_nonbasic_endpointBasicVariable_of_notMem hv, hp]

private theorem dantzigStep_strictly_maximizes_objCoeff {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    let D := vertexDictionary (K := K) n N
    s ∉ D.basis ∧ 0 < D.objCoeff s ∧
      ∀ u ∉ D.basis, u ≠ s → D.objCoeff u < D.objCoeff s := by
  obtain ⟨hs, hpos, hmax, _⟩ := dantzigStep_pivot_facts hstep
  refine ⟨hs, hpos, fun u hu hne => (hmax u hu).lt_of_ne fun heq => hne ?_⟩
  exact objCoeff_abs_injective_on_nonbasic hu hs (congrArg abs heq)

/-- The normalized objective slope on every nonbasic ray is measured in
the original dictionary units. The selected entering variable has positive
slope, strictly greater than that of any other nonbasic variable. -/
theorem dantzigStep_strictly_maximizes_ray_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (K := K) (n + 1) N).dantzigStep = .pivot r s)
    {a : K} (ha : 0 < a) :
    let D := vertexDictionary (K := K) (n + 1) N
    0 < nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s a) ∧
      ∀ u ∉ D.basis, u ≠ s → ∀ b > 0,
        nonbasicGradient D (Fin.last n) u (dictionaryRayPoint D u b) <
          nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s a) := by
  have hD := equivalent_vertexDictionary (K := K) (show N < 2 ^ (n + 1) by omega)
  obtain ⟨hs, hpositive, hmax⟩ := dantzigStep_strictly_maximizes_objCoeff hstep
  dsimp only
  rw [nonbasicGradient_dictionaryRayPoint hD hs ha.ne']
  refine ⟨div_pos hpositive (scale_pos n), fun u hu hne b hb => ?_⟩
  rw [nonbasicGradient_dictionaryRayPoint hD hu hb.ne']
  exact div_lt_div_of_pos_right (hmax u hu hne) (scale_pos n)

/-- Across an edge of the appended interval, the last-coordinate gradient
has magnitude one divided by the scale of its facet variable. -/
theorem abs_nonbasicGradient_eq_inv_scale_of_last {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) (hlast : variablePair u = Fin.last n) :
    |nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y| = 1 / scale n := by
  rw [abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos, hlast, Fin.val_last, Nat.sub_self, pow_zero]

/-- Every oriented edge changing only the appended choice has smaller absolute
gradient than `1 / 10` times that of every oriented edge in the prefix cube.
Use each cube's last coordinate as its objective and its lifted Chvátal facet
variable as denominator. The prefix already has positive dimension when `n = 0`. -/
theorem appendFacet_gradient_lt_scaled_prefix_gradient {N M : ℕ}
    (hN : N < 2 ^ (n + 1)) (hM : M < 2 ^ (n + 2))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {z : Fin (n + 2) → K} (hz : Adjacent (1 / 10) (vertex (K := K) (n + 2) M) z)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    {v : Fin ((n + 2) + (n + 2))} (hv : v ∉ (vertexDictionary (K := K) (n + 2) M).basis)
    (hpos : 0 < liftDictionary y u) (hvpos : 0 < liftDictionary z v)
    (hlast : variablePair v = Fin.last (n + 1)) :
    |nonbasicGradient (vertexDictionary (K := K) (n + 2) M) (Fin.last (n + 1)) v z| <
      (1 / 10) * |nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y| := by
  rw [abs_nonbasicGradient_eq_inv_scale_of_last hM hz hv hvpos hlast,
    abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos, scale_succ, ← mul_div_assoc, ← div_div]
  apply (div_lt_div_iff_of_pos_right (scale_pos n)).mpr
  have hpow : (1 : K) ≤ 10 ^ (n - (variablePair u : ℕ)) := one_le_pow₀ (by norm_num)
  exact (by norm_num : (1 / 100 : K) < (1 / 10) * 1).trans_le
    (mul_le_mul_of_nonneg_left hpow (by norm_num))

/-- The entering variable's value at the next vertex is the positive pivot ratio. -/
theorem dantzigStep_entering_eq_ratio (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    liftDictionary (vertex (K := K) n (N + 1)) s =
      (vertexDictionary (K := K) n N).ratio s r := by
  obtain ⟨hp, _⟩ := pivot_eq_next_and_adjacent hN hstep
  obtain ⟨hs, _, _, hr, hc, _⟩ := dantzigStep_pivot_facts hstep
  have hD : (initialDictionary (K := K) n).Equivalent (vertexDictionary (K := K) n N) :=
    equivalent_vertexDictionary (by omega)
  have heq := dictionaryPoint_pivot hr hs hc.ne
  rw [hp] at heq
  change liftDictionary (dictionaryPoint (vertexDictionary (K := K) n (N + 1))) s = _
  rw [heq, liftDictionary_dictionaryRayPoint_self hD hs]

/-- Each actual pivot makes its entering variable strictly positive. -/
theorem dantzigStep_entering_pos (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    0 < liftDictionary (vertex (K := K) n (N + 1)) s := by
  rw [dantzigStep_entering_eq_ratio hN hstep]
  exact (dantzigStep_strictly_minimizes_ratio hN hstep).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem reflectedFacetWeight_tenth (n : ℕ) :
    reflectedFacetWeight (1 / 10 : K) = fun i : Fin n => scale i := by
  funext i
  rw [reflectedFacetWeight, ← inv_pow, one_div, inv_inv, pow_mul, scale]
  norm_num

private theorem vertex_symmetric_simplex_step {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    let P := feasibleSet (1 / 10 : K) (n + 1)
    let objective : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    IsStrictSimplexStep P objective dictionaryFacetVariable
      (vertex (K := K) (n + 1) N) (vertex (K := K) (n + 1) (N + 1)) ∧
    IsStrictSimplexStep P (-objective) dictionaryFacetVariable
      (vertex (K := K) (n + 1) (N + 1)) (vertex (K := K) (n + 1) N) := by
  have h := reflected_symmetric_simplex_step (ε := (1 / 10 : K)) (by norm_num) (by norm_num) hN
  rw [reflectedFacetWeight_tenth, reflectedVertex_eq_dantzig_vertex (by omega : N < 2 ^ (n + 1)),
    reflectedVertex_eq_dantzig_vertex (by omega : N + 1 < 2 ^ (n + 1))] at h
  exact h

/-- The selected dictionary pivot is a strict simplex step with the lifted
facet variables and the last coordinate as the affine objective. -/
theorem dantzigStep_isStrictSimplexStep {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    IsStrictSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (vertex (K := K) (n + 1) N) (vertex (K := K) (n + 1) (N + 1)) :=
  (vertex_symmetric_simplex_step hN).1

/-- The entering variable is positive at the next vertex. Its normalized gradient is
positive and strictly greater than the gradient towards every other neighbor. -/
theorem dantzigStep_strictly_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (K := K) (n + 1) N).dantzigStep = .pivot r s) :
    0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s ∧
      0 < nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) s
        (vertex (K := K) (n + 1) (N + 1)) ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y →
        y ≠ vertex (K := K) (n + 1) (N + 1) →
        ∀ u ∉ (vertexDictionary (K := K) (n + 1) N).basis, 0 < liftDictionary y u →
          nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y <
            nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) s
              (vertex (K := K) (n + 1) (N + 1)) := by
  have hs := (dantzigStep_pivot_facts hstep).1
  have hspos := dantzigStep_entering_pos hN hstep
  have hN' : N < 2 ^ (n + 1) := by omega
  have hadj := (pivot_eq_next_and_adjacent hN hstep).2
  have hchosen := eq_dictionaryRayPoint_of_adjacent hN' hadj hs hspos
  obtain ⟨hpositive, hmax⟩ := dantzigStep_strictly_maximizes_ray_gradient hN hstep hspos
  refine ⟨hspos, ?_, ?_⟩
  · rwa [hchosen]
  · intro y hy hne u hu hpos
    have hus : u ≠ s := by
      rintro rfl
      exact hne ((nonbasic_pos_at_unique_neighbor hN' hs).unique ⟨hy, hpos⟩ ⟨hadj, hspos⟩)
    rw [eq_dictionaryRayPoint_of_adjacent hN' hy hu hpos, hchosen]
    exact hmax u hu hus _ hpos

/-- The selected gradient weakly bounds all neighbor gradients, including its own. -/
theorem dantzigStep_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (K := K) (n + 1) N).dantzigStep = .pivot r s) :
    0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y →
        ∀ u ∉ (vertexDictionary (K := K) (n + 1) N).basis, 0 < liftDictionary y u →
          nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y ≤
            nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) s
              (vertex (K := K) (n + 1) (N + 1)) := by
  obtain ⟨hspos, _, hmax⟩ := dantzigStep_strictly_maximizes_nonbasic_gradient hN hstep
  refine ⟨hspos, fun y hy u hu hup => ?_⟩
  obtain rfl | hne := eq_or_ne y (vertex (K := K) (n + 1) (N + 1))
  · have hs := (dantzigStep_pivot_facts hstep).1
    obtain rfl : u = s := (adjacent_vertex_unique_nonbasic_pos (by omega) hy).unique ⟨hu, hup⟩ ⟨hs, hspos⟩
    exact le_rfl
  · exact (hmax hy hne u hu hup).le

/-- The terminal dictionary projects to `lastUnit n`, the last coordinate vector.
Its uniqueness as a maximizer is recorded by `NormalizedWorstCase.unique_optimum`. -/
theorem vertex_terminal_eq_lastUnit (n : ℕ) :
    vertex (K := K) (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  rw [← reflectedVertex_eq_dantzig_vertex (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
  exact reflectedVertex_terminal (1 / 10) n

/-- The normalized objective attains one at the final dictionary. -/
theorem vertex_terminal_last (n : ℕ) : vertex (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 := by
  rw [vertex_terminal_eq_lastUnit, lastUnit_last]

end Chvatal

/-- Chvátal's linear-program optimum transports to the normalized feasible region. -/
theorem isGreatest_normalized (n : ℕ) :
    IsGreatest ((fun y : Fin (n + 1) → K => y (Fin.last n)) '' feasibleSet (1 / 10) (n + 1)) 1 := by
  have hs : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have H := isGreatest_kleeMinty (K := K) n
  refine ⟨⟨Chvatal.vertex (K := K) (n + 1) (2 ^ (n + 1) - 1),
    (Chvatal.vertex_mem_extremePoints (by omega : 2 ^ (n + 1) - 1 < 2 ^ (n + 1))).1,
    Chvatal.vertex_terminal_last n⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hx : denormalize y ∈ chvatalFeasibleSet (n + 1) := by
    apply (chvatalFeasible_iff _).mpr
    simpa only [normalize_denormalize, mem_feasibleSet] using hy
  have hle := H.2 ⟨denormalize y, hx, rfl⟩
  change kleeMintyObj (n + 1) ⬝ᵥ denormalize y ≤ 100 ^ n at hle
  rw [kleeMintyObj_eq_scale_mul_last, normalize_denormalize] at hle
  exact le_of_mul_le_mul_left (show scale n * y (Fin.last n) ≤ scale n * 1 by
    rw [mul_one]
    exact hle) (scale_pos n)

private theorem use_last_coordinate {P : {n : ℕ} → Fin n → Prop}
    (h : ∀ n, P (Fin.last n)) {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) : P i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain rfl : i = Fin.last n := Fin.ext (by simpa using hi)
    exact h n

/-- **Klee–Minty normalized worst case.** Frontier's Dantzig entering rule and
smallest-index minimum-ratio leaving rule visit every vertex of the normalized cube
exactly once from the slack dictionary, through `2 ^ n - 1` edge pivots. In positive
dimension the chosen edge has the unique positive maximum gradient in dictionary units
and the terminal point uniquely maximizes the last coordinate with value one. -/
theorem normalized_dantzig_worst_case (n : ℕ) : NormalizedWorstCase (K := K) n where
  full_dimensional := affineSpan_feasibleSet_eq_top Chvatal.tenth_nonneg Chvatal.tenth_lt_half
  facets := card_facets Chvatal.tenth_nonneg Chvatal.tenth_lt_half n
  simple := card_facets_containing_vertex Chvatal.tenth_nonneg Chvatal.tenth_lt_half
  run := dantzigRun_kleeMinty n
  start := (normalizedVisit_eq_vertex (Nat.two_pow_pos n)).trans (Chvatal.vertex_zero n)
  start_strict_minimum i hi y hy hne := by
    rw [normalizedVisit_eq_vertex (Nat.two_pow_pos n), Chvatal.vertex_zero] at hne ⊢
    refine lt_of_le_of_ne (hy.mem_unitInterval_of_nonneg Chvatal.tenth_nonneg i).1 ?_
    intro hzero
    apply hne
    exact use_last_coordinate
      (P := fun {m} j => ∀ {y : Fin m → K}, FeasibleOver (1 / 10) y → y j = 0 → y = 0)
      (fun _ _ hy h => (last_eq_zero_iff (by norm_num) hy).mp h) i hi hy hzero.symm
  extreme_iff _ := by
    simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using Chvatal.mem_extremePoints_iff_visit
  distinct := by
    simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using Chvatal.vertex_injective n
  polytope := by
    rw [feasibleSet_eq_convexHull_endpointPoints Chvatal.tenth_nonneg Chvatal.tenth_lt_half]
    congr 1
    ext y
    simp only [mem_range]
    rw [← mem_extremePoints_iff Chvatal.tenth_nonneg Chvatal.tenth_lt_half]
    simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using
      (Chvatal.mem_extremePoints_iff_visit (n := n) (y := y))
  nonbasic_ray k {u} hu := by
    rw [normalizedVisit_eq_vertex k.isLt]
    exact Chvatal.nonbasic_ray_ends_at_unique_neighbor k.isLt hu
  pivot_edge {k} hk := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    exact Chvatal.dantzigStep_edge hk
  pivot_ratio {k} hk {r s} hs := Chvatal.dantzigStep_strictly_minimizes_ratio hk hs
  pivot_gradient {k} hk {r s} hs i hi := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    cases n with
    | zero => exact i.elim0
    | succ n =>
      obtain rfl : i = Fin.last n := Fin.ext (by simpa using hi)
      exact Chvatal.dantzigStep_strictly_maximizes_nonbasic_gradient hk hs
  optimal i hi := use_last_coordinate
    (P := fun {m} j => IsGreatest ((fun y : Fin m → K => y j) '' feasibleSet (1 / 10) m) 1)
    isGreatest_normalized i hi
  terminal i hi := by
    rw [normalizedVisit_eq_vertex (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)]
    exact use_last_coordinate (P := fun {m} j => Chvatal.vertex (K := K) m (2 ^ m - 1) j = 1)
      Chvatal.vertex_terminal_last i hi
  unique_optimum i hi y hy := by
    rw [normalizedVisit_eq_vertex (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)]
    exact use_last_coordinate
      (P := fun {m} j => ∀ {y : Fin m → K}, y ∈ feasibleSet (1 / 10) m →
        (y j = 1 ↔ y = Chvatal.vertex (K := K) m (2 ^ m - 1))) (fun n _ hy => by
          rw [Chvatal.vertex_terminal_eq_lastUnit]
          exact last_eq_one_iff (by norm_num : (0 : K) < 1 / 10) hy) i hi hy
  improving {a b} hab hb i hi := by
    rw [normalizedVisit_eq_vertex (hab.trans hb), normalizedVisit_eq_vertex hb]
    have h := use_last_coordinate
      (P := fun {n} i => b < 2 ^ n → Chvatal.vertex (K := K) n a i < Chvatal.vertex (K := K) n b i)
      (fun _ => Chvatal.vertex_last_lt_of_lt hab) i hi
    exact h hb

private theorem normalizedVisit_eq_reflectedPath (n : ℕ) :
    (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) =
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => reflectedVertex (1 / 10 : K) (n + 1) i) := by
  funext i
  have hi := i.isLt
  have hpos := Nat.two_pow_pos (n + 1)
  exact normalizedVisit_eq_reflectedVertex (by omega)

/-- The projection of Frontier's Dantzig run is a strict Hamiltonian simplex path.
The feasible region, affine objective and facet variables are those of the
normalized Chvátal cube. -/
theorem normalized_hamiltonian_simplex_path (n : ℕ) :
    HamiltonianSimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      ((LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) (Fin.last n)).toAffineMap)
      dictionaryFacetVariable
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) := by
  rw [normalizedVisit_eq_reflectedPath]
  have h := reflected_hamiltonian_simplex_path (ε := (1 / 10 : K)) (by norm_num) (by norm_num) n
  dsimp only at h
  rw [Chvatal.reflectedFacetWeight_tenth] at h
  exact h

/-- A reverse step of the normalized trajectory uniquely maximizes the
gradient of the negated last coordinate with the lifted facet variables. -/
theorem normalizedVisit_reverse_isStrictSimplexStep {n k : ℕ} (hk : k < 2 ^ (n + 1) - 1) :
    IsStrictSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (-(LinearMap.proj (Fin.last n)).toAffineMap) dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) (k + 1)) (normalizedVisit (K := K) (n + 1) k) := by
  rw [normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ (n + 1)),
    normalizedVisit_eq_vertex (by omega : k < 2 ^ (n + 1))]
  exact (Chvatal.vertex_symmetric_simplex_step hk).2

/-- The slack-start trajectory also satisfies the reverse strict rule with the
negated objective and the same facet variables, as in the paper's symmetric
simplex path definition on p. 172. -/
theorem normalized_symmetricSimplexPath (n : ℕ) :
    SymmetricSimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      ((LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) (Fin.last n)).toAffineMap)
      dictionaryFacetVariable
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) := by
  rw [normalizedVisit_eq_reflectedPath]
  have h := reflected_symmetricSimplexPath (ε := (1 / 10 : K)) (by norm_num) (by norm_num) n
  dsimp only at h
  rw [Chvatal.reflectedFacetWeight_tenth] at h
  exact h

/-- The normalized run attains the maximum possible length on its cube, even
among paths permitting ties. Any simplex path on this cube with an affine
objective and `d + d` facet variables is bounded by the number of vertices
minus one. -/
theorem isGreatest_normalized_simplex_path_length (n : ℕ) :
    let d := n + 1
    let P := feasibleSet (1 / 10 : K) d
    IsGreatest {k : ℕ | ∃ (objective : (Fin d → K) →ᵃ[K] K)
        (facetVar : Fin (d + d) → (Fin d → K) →ᵃ[K] K)
        (path : Fin (k + 1) → Fin d → K), SimplexPath P objective facetVar path}
      (2 ^ d - 1) := by
  dsimp only
  refine ⟨⟨_, _, _, (normalized_hamiltonian_simplex_path (K := K) n).toGeometricSimplexPath.toSimplexPath⟩, ?_⟩
  rintro k ⟨_, _, _, hpath⟩
  have hlt := hpath.length_lt_ncard (finite_extremePoints Chvatal.tenth_nonneg Chvatal.tenth_lt_half)
  rw [ncard_extremePoints Chvatal.tenth_nonneg Chvatal.tenth_lt_half] at hlt
  omega

/-- For the normalized objective and dictionary facet variables, every geometric
simplex path starting at the origin is a prefix of the projected run. The
definition of a simplex path here permits ties. Strictness of the projected
run makes the next vertex unique. -/
theorem simplexPath_eq_normalizedVisit {n length : ℕ} {path : Fin (length + 1) → Fin (n + 1) → K}
    (h : SimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable path)
    (hstart : path 0 = 0) :
    length ≤ 2 ^ (n + 1) - 1 ∧ ∀ i, path i = normalizedVisit (K := K) (n + 1) i := by
  have hle := (isGreatest_normalized_simplex_path_length (K := K) n).2 ⟨_, _, path, h⟩
  refine ⟨hle, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact hstart.trans (normalized_dantzig_worst_case (n + 1)).start.symm
  | succ j ih =>
    have hj : j.val < 2 ^ (n + 1) - 1 := j.isLt.trans_le hle
    have hstep := h.step j
    rw [ih] at hstep
    exact ((normalized_hamiltonian_simplex_path (K := K) n).step ⟨j, hj⟩).next_eq hstep

/-- For the specified facet variables, a simplex path from the origin can
be extended exactly when its length falls short of the exponential count.
At that count its last vertex is the normalized optimum. -/
theorem simplexPath_from_zero_extendible_iff {n length : ℕ}
    {path : Fin (length + 1) → Fin (n + 1) → K}
    (h : SimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable path)
    (hstart : path 0 = 0) :
    (∃ y, IsSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable (path (Fin.last length)) y) ↔
        length < 2 ^ (n + 1) - 1 := by
  obtain ⟨hle, hprefix⟩ := simplexPath_eq_normalizedVisit h hstart
  rw [hprefix (Fin.last length), Fin.val_last]
  constructor
  · rintro ⟨y, hy⟩
    by_contra! hge
    have heq := hle.antisymm hge
    have himprove := hy.objective_lt
    change normalizedVisit (K := K) (n + 1) length (Fin.last n) < y (Fin.last n) at himprove
    obtain ⟨_, _, _, hadj, _, _, _⟩ := hy
    have hmax := (normalized_dantzig_worst_case (K := K) (n + 1)).last_le_terminal
      (Fin.last n) (by simp) hadj.mem_extremePoints.2.1
    exact (not_lt_of_ge hmax) (heq ▸ himprove)
  · intro hl
    exact ⟨_, ((normalized_hamiltonian_simplex_path (K := K) n).step ⟨length, hl⟩).toIsSimplexStep⟩

end UWCommons.KleeMinty
