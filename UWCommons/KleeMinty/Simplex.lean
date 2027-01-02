module

public import UWCommons.KleeMinty.DictionaryEdges
public import UWCommons.KleeMinty.DictionaryFacets
public import UWCommons.KleeMinty.FrontierAPI
public import UWCommons.KleeMinty.ConvexGeometry.GeometricSimplex
public import UWCommons.KleeMinty.HypercubeGraph
public import UWCommons.KleeMinty.GrayCode
import UWCommons.KleeMinty.Vertices
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan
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
of the dictionary run from that start. The explicit `Chvatal.indexedDictionary`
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

/-- Full normalized worst-case statement for the imported dictionary rule.
The `run` field identifies each indexed dictionary with the output of the
slack-start run. At every budget below termination, `pivot_edge` supplies the
pivot for `pivot_entering`, `pivot_ratio`, and `pivot_gradient`. Each nonbasic
ray runs along an edge up to a unique endpoint by `nonbasic_ray`. Each neighbor
has exactly one positive entering variable by `Chvatal.adjacent_vertex_unique_nonbasic_pos`.
The finite visit indices include the initial and terminal vertices. -/
structure NormalizedWorstCase (n : ℕ) : Prop where
  full_dimensional : affineSpan K (feasibleSet (1 / 10 : K) n) = ⊤
  facets : Nat.card {F : Set (Fin n → K) // IsFacet (1 / 10) F} = 2 * n
  simple {y : Fin n → K} (hy : y ∈ (feasibleSet (1 / 10 : K) n).extremePoints K) :
    Nat.card {F : Set (Fin n → K) // IsFacet (1 / 10) F ∧ y ∈ F} = n
  run (fuel : ℕ) :
    dictionaryRun (Chvatal.initialDictionary (K := K) n) fuel =
      if fuel < 2 ^ n - 1 then .outOfFuel (Chvatal.indexedDictionary (K := K) n fuel)
      else .optimal (Chvatal.indexedDictionary (K := K) n (2 ^ n - 1))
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
    (hu : u ∉ dictionaryBasis (Chvatal.indexedDictionary (K := K) n k)) :
    let D := Chvatal.indexedDictionary (K := K) n k
    ∃! y, Adjacent (1 / 10) (normalizedVisit (K := K) n k) y ∧ 0 < liftDictionary y u ∧
      y = dictionaryRayPoint D u (liftDictionary y u) ∧
      ∀ t, dictionaryRayPoint D u t ∈ feasibleSet (1 / 10 : K) n ↔
        t ∈ Icc 0 (liftDictionary y u)
  pivot_edge {k : ℕ} (hk : k < 2 ^ n - 1) :
    ∃ r s, dictionaryStep (Chvatal.indexedDictionary (K := K) n k) = .pivot r s ∧
      dictionaryPivot (Chvatal.indexedDictionary (K := K) n k) r s =
        Chvatal.indexedDictionary (K := K) n (k + 1) ∧
      Adjacent (1 / 10) (normalizedVisit (K := K) n k) (normalizedVisit (K := K) n (k + 1))
  pivot_entering {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : dictionaryStep (Chvatal.indexedDictionary (K := K) n k) = .pivot r s) :
    let D := Chvatal.indexedDictionary (K := K) n k
    s ∉ dictionaryBasis D ∧ 0 < dictionaryObjectiveCoefficient D s ∧
      ∀ u ∉ dictionaryBasis D, u ≠ s →
        dictionaryObjectiveCoefficient D u < dictionaryObjectiveCoefficient D s
  pivot_ratio {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : dictionaryStep (Chvatal.indexedDictionary (K := K) n k) = .pivot r s) :
    let D := Chvatal.indexedDictionary (K := K) n k
    0 < dictionaryRatio D s r ∧
      ∀ u ∈ dictionaryBasis D, u ≠ r → dictionaryCoefficient D u s < 0 →
        dictionaryRatio D s r < dictionaryRatio D s u
  pivot_gradient {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : dictionaryStep (Chvatal.indexedDictionary (K := K) n k) = .pivot r s)
      (i : Fin n) (hi : i.val + 1 = n) :
    0 < liftDictionary (normalizedVisit (K := K) n (k + 1)) s ∧
      0 < nonbasicGradient (Chvatal.indexedDictionary (K := K) n k) i s
        (normalizedVisit (K := K) n (k + 1)) ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (normalizedVisit (K := K) n k) y →
        y ≠ normalizedVisit (K := K) n (k + 1) →
      ∀ u ∉ dictionaryBasis (Chvatal.indexedDictionary (K := K) n k),
          0 < liftDictionary y u →
          nonbasicGradient (Chvatal.indexedDictionary (K := K) n k) i u y <
            nonbasicGradient (Chvatal.indexedDictionary (K := K) n k) i s
              (normalizedVisit (K := K) n (k + 1))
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

namespace Chvatal

open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {n N : ℕ}

/-- An actual step before the terminal dictionary is a pivot to the next geometric vertex. -/
theorem dantzigStep_edge (hN : N < 2 ^ n - 1) :
    ∃ r s, dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s ∧
      dictionaryPivot (indexedDictionary (K := K) n N) r s = indexedDictionary (K := K) n (N + 1) ∧
      Adjacent (1 / 10) (vertex (K := K) n N) (vertex (K := K) n (N + 1)) := by
  obtain ⟨r, s, hs, hp⟩ := dantzigStep_dict (K := K) hN
  refine ⟨r, s, hs, hp, ?_⟩
  rw [← reflectedEndpointPoint_eq_dantzig_vertex (by omega : N < 2 ^ n),
    ← reflectedEndpointPoint_eq_dantzig_vertex (by omega : N + 1 < 2 ^ n)]
  exact adjacent_reflectedEndpointPoint_succ tenth_nonneg tenth_lt_half hN

/-- When the selected step is the supplied pivot, it reaches the next indexed
dictionary and traverses a geometric edge. -/
theorem pivot_eq_next_and_adjacent (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    dictionaryPivot (indexedDictionary (K := K) n N) r s = indexedDictionary (K := K) n (N + 1) ∧
      Adjacent (1 / 10) (vertex (K := K) n N) (vertex (K := K) n (N + 1)) := by
  obtain ⟨r', s', hstep', hpivot, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  exact ⟨hpivot, hadj⟩

/-- The leaving and entering variables lie in the pair of the lowest zero bit.
In the normalized geometry this is precisely the endpoint choice that flips. -/
theorem dantzigStep_at_first_zero_bit (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    dictionaryStep (indexedDictionary (K := K) n N) =
      .pivot (endpointBasicVariable i (reflectedChoices n N i)) (endpointBasicVariable i (!reflectedChoices n N i)) ∧
      reflectedChoices n (N + 1) = Function.update (reflectedChoices n N) i (!reflectedChoices n N i) := by
  exact ⟨dantzigStep_dict_eq_pivot_endpointVariables hN hi hfirst,
    reflectedChoices_succ_of_lowest_zero hi hfirst⟩

/-- The selected ratio is positive and strictly smaller than that of every
other limiting basic row. -/
theorem dantzigStep_strictly_minimizes_ratio (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    let D := indexedDictionary (K := K) n N
    0 < dictionaryRatio D s r ∧
      ∀ u ∈ dictionaryBasis D, u ≠ r → dictionaryCoefficient D u s < 0 →
        dictionaryRatio D s r < dictionaryRatio D s u := by
  obtain ⟨he, hl⟩ := (indexedDictionary (K := K) n N).dantzigStep_eq_pivot_iff.mp hstep
  have hs := ((indexedDictionary (K := K) n N).dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hleave, hpos, hmin, _⟩ :=
    ratioTest_pivots_to_neighbor (K := K) (show N < 2 ^ n by omega) hs
  have hleave' : (indexedDictionary (K := K) n N).blandLeaving s =
      some (endpointBasicVariable (variablePair s) (reflectedChoices n N (variablePair s))) := by
    exact hleave
  rw [hl] at hleave'
  have hr : r = endpointBasicVariable (variablePair s) (reflectedChoices n N (variablePair s)) :=
    Option.some.inj hleave'
  have hpos' : 0 < dictionaryRatio (indexedDictionary (K := K) n N) s r := by
    rw [hr]
    exact hpos
  have hmin' : ∀ u ∈ dictionaryBasis (indexedDictionary (K := K) n N), u ≠ r →
      dictionaryCoefficient (indexedDictionary (K := K) n N) u s < 0 →
        dictionaryRatio (indexedDictionary (K := K) n N) s r <
          dictionaryRatio (indexedDictionary (K := K) n N) s u := by
    intro u hu hur hneg
    rw [hr] at hur ⊢
    exact hmin u hu hur hneg
  exact ⟨hpos', hmin'⟩

/-- The selected dictionary ray traverses the geometric edge up to the ratio of its leaving
row. The ratio is strictly positive for every pivot on this trajectory. -/
theorem dantzigStep_sweeps_edge (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    0 < dictionaryRatio (indexedDictionary (K := K) n N) s r ∧
      segment K (vertex (K := K) n N) (vertex (K := K) n (N + 1)) =
        dictionaryRayPoint (indexedDictionary (K := K) n N) s '' Icc 0
          (dictionaryRatio (indexedDictionary (K := K) n N) s r) := by
  obtain ⟨hp, _⟩ := pivot_eq_next_and_adjacent hN hstep
  have hfeas := feasible_dict (K := K) (n := n) N
  refine ⟨(dantzigStep_strictly_minimizes_ratio hN hstep).1, ?_⟩
  have hsegment := segment_dictionaryPoint_dantzigPivot hfeas hstep
  have hp' : (indexedDictionary (K := K) n N).pivot r s =
      indexedDictionary (K := K) n (N + 1) := by
    simpa only [dictionaryPivot] using hp
  rw [hp'] at hsegment
  rw [Chvatal.vertex, Chvatal.vertex]
  change segment K (dictionaryPoint (indexedDictionary (K := K) n N))
      (dictionaryPoint (indexedDictionary (K := K) n (N + 1))) =
    dictionaryRayPoint (indexedDictionary (K := K) n N) s '' Icc 0
      ((indexedDictionary (K := K) n N).ratio s r)
  exact hsegment

private theorem dantzigStep_strictly_maximizes_objCoeff {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    let D := indexedDictionary (K := K) n N
    s ∉ dictionaryBasis D ∧ 0 < dictionaryObjectiveCoefficient D s ∧
      ∀ u ∉ dictionaryBasis D, u ≠ s →
        dictionaryObjectiveCoefficient D u < dictionaryObjectiveCoefficient D s := by
  obtain ⟨he, _⟩ := (indexedDictionary (K := K) n N).dantzigStep_eq_pivot_iff.mp hstep
  obtain ⟨hs, hpos, hmax, _⟩ :=
    (indexedDictionary (K := K) n N).dantzigEntering_eq_some_iff.mp he
  refine ⟨hs, hpos, fun u hu hne => (hmax u hu).lt_of_ne fun heq => hne ?_⟩
  exact objCoeff_abs_injective_on_nonbasic hu hs (congrArg abs heq)

/-- The normalized objective slope on every nonbasic ray is measured in
the original dictionary units. The selected entering variable has positive
slope, strictly greater than that of any other nonbasic variable. -/
theorem dantzigStep_strictly_maximizes_ray_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : dictionaryStep (indexedDictionary (K := K) (n + 1) N) = .pivot r s)
    {a : K} (ha : 0 < a) :
    let D := indexedDictionary (K := K) (n + 1) N
    0 < nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s a) ∧
      ∀ u ∉ dictionaryBasis D, u ≠ s → ∀ b > 0,
        nonbasicGradient D (Fin.last n) u (dictionaryRayPoint D u b) <
          nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s a) := by
  have hD := equivalent_indexedDictionary (K := K) (show N < 2 ^ (n + 1) by omega)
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
    {u : Fin ((n + 1) + (n + 1))}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N))
    (hpos : 0 < liftDictionary y u) (hlast : variablePair u = Fin.last n) :
    |nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y| = 1 / scale n := by
  rw [abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos, hlast, Fin.val_last, Nat.sub_self, pow_zero]

private theorem nonbasicGradient_eq_reflectedFacetGradient {N : ℕ} (hN : N < 2 ^ (n + 1))
    {u : Fin ((n + 1) + (n + 1))}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N))
    (y : Fin (n + 1) → K) :
    let a := reflectedChoices (n + 1) N
    let i := variablePair u
    nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y =
      (y (Fin.last n) - endpointPointOver (1 / 10) a (Fin.last n)) /
        scaledFacetVariable (1 / 10 : K) (reflectedFacetWeight (1 / 10)) (facetIndex (n + 1) (i, a i)) y := by
  dsimp only
  have hvar : facetIndex (n + 1) (variablePair u, reflectedChoices (n + 1) N (variablePair u)) = u :=
    (facetIndex_eq_endpointBasicVariable _ _).trans (eq_nonbasic_endpointBasicVariable_of_notMem hu).symm
  rw [hvar, ← dictionaryFacetVariable_eq_reflected, ← vertex_eq_endpointPoint hN]
  simp only [dictionaryFacetVariable_apply, nonbasicGradient, vertex]

/-- Every oriented edge changing only the appended choice has smaller absolute
gradient than `1 / 10` times that of every oriented edge in the prefix cube.
Use each cube's last coordinate as its objective and its lifted Chvátal facet
variable as denominator. The prefix already has positive dimension when `n = 0`. -/
theorem appendFacet_gradient_lt_scaled_prefix_gradient {N M : ℕ}
    (hN : N < 2 ^ (n + 1)) (hM : M < 2 ^ (n + 2))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {z : Fin (n + 2) → K} (hz : Adjacent (1 / 10) (vertex (K := K) (n + 2) M) z)
    {u : Fin ((n + 1) + (n + 1))}
    (hu : u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N))
    {v : Fin ((n + 2) + (n + 2))}
    (hv : v ∉ dictionaryBasis (indexedDictionary (K := K) (n + 2) M))
    (hpos : 0 < liftDictionary y u) (hvpos : 0 < liftDictionary z v)
    (hlast : variablePair v = Fin.last (n + 1)) :
    |nonbasicGradient (indexedDictionary (K := K) (n + 2) M) (Fin.last (n + 1)) v z| <
      (1 / 10) * |nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y| := by
  rw [nonbasicGradient_eq_reflectedFacetGradient hM hv z, nonbasicGradient_eq_reflectedFacetGradient hN hu y,
    adjacent_eq_flip_of_nonbasic_pos hM hz hv hvpos, adjacent_eq_flip_of_nonbasic_pos hN hy hu hpos, hlast]
  exact abs_reflectedFacetGradient_last_lt_scaled_prefix (tenth_pos (K := K)) tenth_lt_half
    (reflectedChoices (n + 2) M) (reflectedChoices (n + 1) N) (variablePair u)

/-- The entering variable's value at the next vertex is the positive pivot ratio. -/
theorem dantzigStep_entering_eq_ratio (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    liftDictionary (vertex (K := K) n (N + 1)) s =
      dictionaryRatio (indexedDictionary (K := K) n N) s r := by
  obtain ⟨hp, _⟩ := pivot_eq_next_and_adjacent hN hstep
  obtain ⟨he, hl⟩ := (indexedDictionary (K := K) n N).dantzigStep_eq_pivot_iff.mp hstep
  have hs := ((indexedDictionary (K := K) n N).dantzigEntering_eq_some_iff.mp he).1
  have hleave := (indexedDictionary (K := K) n N).blandLeaving_eq_some_iff.mp hl
  obtain ⟨hr, hc, _, _⟩ := hleave
  have hD : (initialDictionary (K := K) n).Equivalent (indexedDictionary (K := K) n N) :=
    equivalent_indexedDictionary (by omega)
  have heq := dictionaryPoint_pivot hr hs hc.ne
  have hp' : (indexedDictionary (K := K) n N).pivot r s =
      indexedDictionary (K := K) n (N + 1) := by
    simpa only [dictionaryPivot] using hp
  rw [hp'] at heq
  change liftDictionary (dictionaryPoint (indexedDictionary (K := K) n (N + 1))) s = _
  rw [heq, liftDictionary_dictionaryRayPoint_self hD hs]
  rfl

/-- Each actual pivot makes its entering variable strictly positive. -/
theorem dantzigStep_entering_pos (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : dictionaryStep (indexedDictionary (K := K) n N) = .pivot r s) :
    0 < liftDictionary (vertex (K := K) n (N + 1)) s := by
  rw [dantzigStep_entering_eq_ratio hN hstep]
  exact (dantzigStep_strictly_minimizes_ratio hN hstep).1

private theorem vertex_symmetric_simplex_step {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    let P := feasibleSet (1 / 10 : K) (n + 1)
    let objective : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    IsStrictSimplexStep P objective dictionaryFacetVariable
      (vertex (K := K) (n + 1) N) (vertex (K := K) (n + 1) (N + 1)) ∧
    IsStrictSimplexStep P (-objective) dictionaryFacetVariable
      (vertex (K := K) (n + 1) (N + 1)) (vertex (K := K) (n + 1) N) := by
  have h := reflected_symmetric_simplex_step (tenth_pos (K := K)) tenth_lt_half hN
  rw [← dictionaryFacetVariable_eq_reflected, reflectedEndpointPoint_eq_dantzig_vertex (by omega : N < 2 ^ (n + 1)),
    reflectedEndpointPoint_eq_dantzig_vertex (by omega : N + 1 < 2 ^ (n + 1))] at h
  exact h

/-- The selected dictionary pivot is a strict simplex step with the lifted
facet variables and the last coordinate as the affine objective. -/
theorem dantzigStep_isStrictSimplexStep {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    IsStrictSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (vertex (K := K) (n + 1) N) (vertex (K := K) (n + 1) (N + 1)) :=
  (vertex_symmetric_simplex_step hN).1

/-- The geometric rule with Chvátal's facet variables and the last-coordinate
objective selects exactly the projected Frontier pivot at each indexed vertex.
Even the rule allowing ties determines the same neighbor, since the indexed
dictionaries have distinct absolute reduced costs on nonbasic variables. -/
theorem isSimplexStep_iff_dantzigPivot {N : ℕ} (hN : N < 2 ^ (n + 1)) {y : Fin (n + 1) → K} :
    let D := indexedDictionary (K := K) (n + 1) N
    IsSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable (dictionaryPoint D) y ↔
      ∃ r s, dictionaryStep D = .pivot r s ∧ y = dictionaryPoint (dictionaryPivot D r s) := by
  let D := indexedDictionary (K := K) (n + 1) N
  constructor
  · rintro ⟨_, s, hs₀, hy, hsy, hgrad, hmax⟩
    rw [dictionaryFacetVariable_apply] at hs₀ hsy
    have hs : s ∉ D.basis := (liftDictionary_vertex_eq_zero_iff hN).mp hs₀
    have hcost := nonbasicGradient_eq_scaled_objCoeff hN hy hs hsy
    have hpos : 0 < D.objCoeff s := by
      have h : 0 < nonbasicGradient D (Fin.last n) s y := by
        simpa only [nonbasicGradient, dictionaryFacetVariable_apply, LinearMap.coe_toAffineMap,
          LinearMap.proj_apply] using hgrad
      rw [hcost] at h
      exact (div_pos_iff_of_pos_right (scale_pos n)).mp h
    have hle (u : Fin ((n + 1) + (n + 1))) (hu : u ∉ D.basis) : D.objCoeff u ≤ D.objCoeff s := by
      obtain ⟨z, ⟨hz, huz⟩, _⟩ := nonbasic_pos_at_unique_neighbor hN hu
      by_cases hzy : z = y
      · subst z
        obtain rfl := (adjacent_vertex_unique_nonbasic_pos hN hy).unique ⟨hu, huz⟩ ⟨hs, hsy⟩
        exact le_rfl
      · have hu₀ := (liftDictionary_vertex_eq_zero_iff hN).mpr hu
        have h : nonbasicGradient D (Fin.last n) u z ≤ nonbasicGradient D (Fin.last n) s y := by
          simpa only [nonbasicGradient, dictionaryFacetVariable_apply, LinearMap.coe_toAffineMap,
            LinearMap.proj_apply] using hmax z hz hzy u (by
              simp only [dictionaryFacetVariable_apply]
              exact ⟨hu₀, huz⟩)
        rw [nonbasicGradient_eq_scaled_objCoeff hN hz hu huz, hcost] at h
        exact (div_le_div_iff_of_pos_right (scale_pos n)).mp h
    have henter := D.dantzigEntering_eq_some_iff.mpr ⟨hs, hpos, hle, fun u hu heq => by
      rw [objCoeff_abs_injective_on_nonbasic hu hs (congrArg abs heq)]⟩
    obtain ⟨hleave, _, _, hpoint⟩ := ratioTest_pivots_to_neighbor (K := K) hN hs
    exact ⟨_, s, D.dantzigStep_eq_pivot_iff.mpr ⟨henter, hleave⟩,
      (adjacent_eq_flip_of_nonbasic_pos hN hy hs hsy).trans hpoint.symm⟩
  · rintro ⟨r, s, hstep, rfl⟩
    have hnonterminal : N < 2 ^ (n + 1) - 1 := by
      by_contra! h
      have heq : N = 2 ^ (n + 1) - 1 := by omega
      have hstop : dictionaryStep D = .optimal := by
        change dictionaryStep (indexedDictionary (K := K) (n + 1) N) = .optimal
        rw [heq]
        simpa only [dictionaryStep] using dantzigStep_dict_top
      rw [hstop] at hstep
      contradiction
    rw [(pivot_eq_next_and_adjacent hnonterminal hstep).1]
    exact (dantzigStep_isStrictSimplexStep hnonterminal).toIsSimplexStep

/-- The entering variable is positive at the next vertex. Its normalized gradient is
positive and strictly greater than the gradient towards every other neighbor. -/
theorem dantzigStep_strictly_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : dictionaryStep (indexedDictionary (K := K) (n + 1) N) = .pivot r s) :
    0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s ∧
      0 < nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) s
        (vertex (K := K) (n + 1) (N + 1)) ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y →
        y ≠ vertex (K := K) (n + 1) (N + 1) →
        ∀ u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N),
          0 < liftDictionary y u →
          nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y <
            nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) s
              (vertex (K := K) (n + 1) (N + 1)) := by
  have he := ((indexedDictionary (K := K) (n + 1) N).dantzigStep_eq_pivot_iff.mp hstep).1
  have hs := ((indexedDictionary (K := K) (n + 1) N).dantzigEntering_eq_some_iff.mp he).1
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
    (hstep : dictionaryStep (indexedDictionary (K := K) (n + 1) N) = .pivot r s) :
    0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y →
        ∀ u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) N),
          0 < liftDictionary y u →
          nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) u y ≤
            nonbasicGradient (indexedDictionary (K := K) (n + 1) N) (Fin.last n) s
              (vertex (K := K) (n + 1) (N + 1)) := by
  obtain ⟨hspos, _, hmax⟩ := dantzigStep_strictly_maximizes_nonbasic_gradient hN hstep
  refine ⟨hspos, fun y hy u hu hup => ?_⟩
  obtain rfl | hne := eq_or_ne y (vertex (K := K) (n + 1) (N + 1))
  · have he := ((indexedDictionary (K := K) (n + 1) N).dantzigStep_eq_pivot_iff.mp hstep).1
    have hs := ((indexedDictionary (K := K) (n + 1) N).dantzigEntering_eq_some_iff.mp he).1
    obtain rfl : u = s := (adjacent_vertex_unique_nonbasic_pos (by omega) hy).unique ⟨hu, hup⟩ ⟨hs, hspos⟩
    exact le_rfl
  · exact (hmax hy hne u hu hup).le

/-- The terminal dictionary projects to `lastUnit n`, the last coordinate vector.
Its uniqueness as a maximizer is recorded by `NormalizedWorstCase.unique_optimum`. -/
theorem vertex_terminal_eq_lastUnit (n : ℕ) :
    vertex (K := K) (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  rw [← reflectedEndpointPoint_eq_dantzig_vertex (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
  exact reflectedEndpointPoint_terminal (1 / 10) n

/-- The normalized objective attains one at the final dictionary. -/
theorem vertex_terminal_last (n : ℕ) : vertex (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 := by
  rw [vertex_terminal_eq_lastUnit, lastUnit_last]

end Chvatal

/-- Chvátal's linear-program optimum transports to the normalized feasible region.

For every `n`, the last normalized coordinate is bounded above by `1` on the
successive-interval region with `ε = 1 / 10`, and the terminal reflected
vertex attains that bound.  Through `chvatalFeasible_iff` and
`kleeMintyObj_eq_scale_mul_last`, this is the optimum statement for the
triangular program in Chvátal, *Linear Programming*, Chapter 4. -/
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
  run fuel := by
    simpa only [dictionaryRun, Chvatal.initialDictionary] using dantzigRun_kleeMinty n fuel
  start := (normalizedVisit_eq_vertex (Nat.two_pow_pos n)).trans (Chvatal.vertex_zero n)
  start_strict_minimum i hi y hy hne := by
    rw [normalizedVisit_eq_vertex (Nat.two_pow_pos n), Chvatal.vertex_zero] at hne ⊢
    refine lt_of_le_of_ne (hy.mem_unitInterval_of_nonneg Chvatal.tenth_nonneg i).1 ?_
    intro hzero
    apply hne
    exact use_last_coordinate
      (P := fun {m} j => ∀ {y : Fin m → K}, FeasibleOver (1 / 10) y → y j = 0 → y = 0)
      (fun _ _ hy h => (last_eq_zero_iff Chvatal.tenth_pos hy).mp h) i hi hy hzero.symm
  extreme_iff _ := by
    simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using Chvatal.mem_extremePoints_iff_indexed_vertex
  distinct := by
    simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using Chvatal.vertex_injective n
  polytope := by
    have hvisit : range (fun i : Fin (2 ^ n) => normalizedVisit (K := K) n i) =
        (feasibleSet (1 / 10 : K) n).extremePoints K := by
      ext y
      simpa only [mem_range, normalizedVisit_eq_vertex (Fin.isLt _)] using
        (Chvatal.mem_extremePoints_iff_indexed_vertex (n := n) (y := y)).symm
    rw [hvisit, convexHull_extremePoints_feasibleSet Chvatal.tenth_nonneg Chvatal.tenth_lt_half]
  nonbasic_ray k {u} hu := by
    rw [normalizedVisit_eq_vertex k.isLt]
    exact Chvatal.nonbasic_ray_ends_at_unique_neighbor k.isLt hu
  pivot_edge {k} hk := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    exact Chvatal.dantzigStep_edge hk
  pivot_entering {k} _ {r s} hs := Chvatal.dantzigStep_strictly_maximizes_objCoeff hs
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
          exact last_eq_one_iff Chvatal.tenth_pos hy) i hi hy
  improving {a b} hab hb i hi := by
    rw [normalizedVisit_eq_vertex (hab.trans hb), normalizedVisit_eq_vertex hb]
    have h := use_last_coordinate
      (P := fun {n} i => b < 2 ^ n → Chvatal.vertex (K := K) n a i < Chvatal.vertex (K := K) n b i)
      (fun _ => Chvatal.vertex_last_lt_of_lt hab) i hi
    exact h hb

/-- The positive-dimensional capstone exposes the imported run equation,
terminal value, and global last-coordinate optimum together. -/
theorem normalized_dantzig_run_length_and_optimality (n : ℕ) :
    (∀ fuel : ℕ,
      dictionaryRun (Chvatal.initialDictionary (K := K) (n + 1)) fuel =
        if fuel < 2 ^ (n + 1) - 1 then
          .outOfFuel (Chvatal.indexedDictionary (K := K) (n + 1) fuel)
        else .optimal (Chvatal.indexedDictionary (K := K) (n + 1) (2 ^ (n + 1) - 1))) ∧
      normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 ∧
      IsGreatest
        ((fun y : Fin (n + 1) → K => y (Fin.last n)) ''
          feasibleSet (1 / 10 : K) (n + 1)) 1 := by
  let h := normalized_dantzig_worst_case (K := K) (n + 1)
  refine ⟨h.run, h.terminal (Fin.last n) (by simp), h.optimal (Fin.last n) (by simp)⟩

private theorem normalizedVisit_eq_reflectedPath (n : ℕ) :
    (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) =
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => reflectedEndpointPoint (1 / 10 : K) (n + 1) i) := by
  funext i
  have hi := i.isLt
  have hpos := Nat.two_pow_pos (n + 1)
  exact normalizedVisit_eq_reflectedEndpointPoint (by omega)

/-- The projection of Frontier's Dantzig run is a strict Hamiltonian simplex path.
The feasible region, affine objective and facet variables are those of the
normalized Chvátal cube. -/
theorem normalized_hamiltonian_simplex_path (n : ℕ) :
    HamiltonianSimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      ((LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) (Fin.last n)).toAffineMap)
      dictionaryFacetVariable
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) := by
  rw [normalizedVisit_eq_reflectedPath]
  have h := reflected_hamiltonian_simplex_path (Chvatal.tenth_pos (K := K)) Chvatal.tenth_lt_half n
  dsimp only at h
  rw [← Chvatal.dictionaryFacetVariable_eq_reflected] at h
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
  have h := reflected_symmetricSimplexPath (Chvatal.tenth_pos (K := K)) Chvatal.tenth_lt_half n
  dsimp only at h
  rw [← Chvatal.dictionaryFacetVariable_eq_reflected] at h
  exact h

/-- The normalized run attains the maximum possible length on its cube, even
among paths permitting ties. Every simplex path on this cube is bounded by the
number of vertices minus one, for any affine objective and facet presentation. -/
theorem isGreatest_normalized_simplex_path_length (n : ℕ) :
    let d := n + 1
    let P := feasibleSet (1 / 10 : K) d
    IsGreatest {k : ℕ | ∃ (m : ℕ) (objective : (Fin d → K) →ᵃ[K] K)
        (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
        (path : Fin (k + 1) → Fin d → K), SimplexPath P objective facetVar path}
      (2 ^ d - 1) := by
  dsimp only
  refine ⟨⟨_, _, _, _, GeometricSimplexPath.toSimplexPath
    (normalized_hamiltonian_simplex_path (K := K) n).toGeometricSimplexPath⟩, ?_⟩
  rintro k ⟨_, _, _, _, hpath⟩
  have hlt := hpath.length_lt_ncard (finite_extremePoints Chvatal.tenth_nonneg Chvatal.tenth_lt_half)
  rw [ncard_extremePoints Chvatal.tenth_nonneg Chvatal.tenth_lt_half] at hlt
  omega

/-- Starting at any visited vertex, every simplex path for the normalized
objective follows the corresponding interval of the run. Its length is at most
the number of pivots remaining from that vertex. -/
theorem simplexPath_eq_normalizedVisit_add {n length : ℕ}
    {path : Fin (length + 1) → Fin (n + 1) → K}
    (h : SimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable path)
    (a : Fin (2 ^ (n + 1) - 1 + 1)) (hstart : path 0 = normalizedVisit (K := K) (n + 1) a) :
    a.val + length ≤ 2 ^ (n + 1) - 1 ∧
      ∀ i, path i = normalizedVisit (K := K) (n + 1) (a.val + i.val) := by
  have hmax ⦃y : Fin (n + 1) → K⦄ (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1)) :
      y (Fin.last n) ≤ normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) :=
    (normalized_dantzig_worst_case (n + 1)).last_le_terminal (Fin.last n) (by simp) hy
  have hinterval := GeometricSimplexPath.eq_interval
    (normalized_hamiltonian_simplex_path (K := K) n).toGeometricSimplexPath hmax h a hstart
  obtain ⟨j, hj, _⟩ := hinterval (Fin.last length)
  refine ⟨hj ▸ Nat.le_of_lt_succ j.isLt, fun i => ?_⟩
  obtain ⟨j, hj, heq⟩ := hinterval i
  simpa only [hj] using (heq : path i = normalizedVisit (K := K) (n + 1) j.val)

/-- With the same facet variables and the negated objective, every simplex
path from a visited vertex follows the run backward. It has at most the
starting index many steps before reaching the origin. -/
theorem simplexPath_eq_normalizedVisit_sub {n length : ℕ}
    {path : Fin (length + 1) → Fin (n + 1) → K}
    (h : SimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      (-(LinearMap.proj (Fin.last n)).toAffineMap) dictionaryFacetVariable path)
    (a : Fin (2 ^ (n + 1) - 1 + 1)) (hstart : path 0 = normalizedVisit (K := K) (n + 1) a) :
    length ≤ a.val ∧ ∀ i, path i = normalizedVisit (K := K) (n + 1) (a.val - i.val) := by
  have hreverse := (symmetricSimplexPath_iff.mp (normalized_symmetricSimplexPath (K := K) n)).2
  have hmax ⦃y : Fin (n + 1) → K⦄ (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1)) :
      -y (Fin.last n) ≤
        -normalizedVisit (K := K) (n + 1) (Fin.last (2 ^ (n + 1) - 1)).rev (Fin.last n) := by
    rw [Fin.rev_last, Fin.val_zero, (normalized_dantzig_worst_case (n + 1)).start, Pi.zero_apply, neg_zero]
    exact neg_nonpos.mpr ((mem_feasibleSet.mp hy).mem_unitInterval_of_nonneg Chvatal.tenth_nonneg (Fin.last n)).1
  have hinterval := hreverse.eq_interval hmax h a.rev (by simpa using hstart)
  obtain ⟨j, hj, _⟩ := hinterval (Fin.last length)
  have ha := a.isLt
  have hjlt := j.isLt
  simp only [Fin.val_rev, Fin.val_last] at hj
  refine ⟨by omega, fun i => ?_⟩
  obtain ⟨k, hk, heq⟩ := hinterval i
  change path i = normalizedVisit (K := K) (n + 1) k.rev.val at heq
  rw [heq, Fin.val_rev, hk, Fin.val_rev]
  congr 1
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
  simpa only [Fin.val_zero, zero_add] using simplexPath_eq_normalizedVisit_add h 0
    (hstart.trans (normalized_dantzig_worst_case (n + 1)).start.symm)

/-- For the specified facet variables, a simplex path from the origin can
be extended exactly when its length falls short of the exponential count. -/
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
    exact ⟨_, IsStrictSimplexStep.toIsSimplexStep
      ((normalized_hamiltonian_simplex_path (K := K) n).step ⟨length, hl⟩)⟩

/-- A geometric simplex path from the origin attains the global objective
maximum exactly at the terminal pivot count. This applies to the weak rule
because every nonterminal step has a unique maximizing neighbor. -/
theorem simplexPath_from_zero_isGreatest_iff {n length : ℕ}
    {path : Fin (length + 1) → Fin (n + 1) → K}
    (h : SimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable path)
    (hstart : path 0 = 0) :
    IsGreatest ((fun y : Fin (n + 1) → K => y (Fin.last n)) '' feasibleSet (1 / 10) (n + 1))
      (path (Fin.last length) (Fin.last n)) ↔ length = 2 ^ (n + 1) - 1 := by
  obtain ⟨hle, hprefix⟩ := simplexPath_eq_normalizedVisit h hstart
  have hrun := normalized_dantzig_worst_case (K := K) (n + 1)
  have hlast : (Fin.last n).val + 1 = n + 1 := Fin.val_last n ▸ rfl
  rw [hprefix (Fin.last length), Fin.val_last]
  have hopt := hrun.optimal (Fin.last n) hlast
  have hterminal := hrun.terminal (Fin.last n) hlast
  constructor
  · intro hgreatest
    by_contra hne
    have himprove := hrun.improving (lt_of_le_of_ne hle hne)
      (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Fin.last n) hlast
    rw [hterminal] at himprove
    exact himprove.not_ge (hgreatest.2 hopt.1)
  · intro heq
    rw [heq, hterminal]
    exact hopt

end UWCommons.KleeMinty

public section

open Set Matrix Cslib.Algorithms.Lean.Simplex UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty.Normalized

open UWCommons.KleeMinty DeformedCube
open UWCommons.KleeMinty.Chvatal
open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The projected Frontier vertex at an admissible run index is a feasible point
of the normalized successive-interval cube. -/
private theorem visit_mem_feasible {d k : ℕ} (hk : k < 2 ^ d) :
    normalizedVisit (K := K) d k ∈ feasibleSet (1 / 10 : K) d := by
  rw [normalizedVisit_eq_vertex hk]
  exact (Chvatal.vertex_mem_extremePoints hk).1

/-- Every projected run point is an extreme point of the normalized cube. -/
private theorem visit_mem_extremePoints {d k : ℕ} (hk : k < 2 ^ d) :
    normalizedVisit (K := K) d k ∈ (feasibleSet (1 / 10 : K) d).extremePoints K := by
  rw [normalizedVisit_eq_vertex hk]
  exact Chvatal.vertex_mem_extremePoints hk

/-- The normalized run is the reflected endpoint enumeration. -/
private theorem visit_eq_reflectedEndpointPoint {d k : ℕ} (hk : k < 2 ^ d) :
    normalizedVisit (K := K) d k = reflectedEndpointPoint (1 / 10 : K) d k := by
  exact normalizedVisit_eq_reflectedEndpointPoint hk

/-- The normalized run has no repeated vertex before termination. -/
theorem visit_injective (d : ℕ) :
    Function.Injective (fun k : Fin (2 ^ d) => normalizedVisit (K := K) d k) := by
  simpa only [normalizedVisit_eq_vertex (Fin.isLt _)] using Chvatal.vertex_injective d

/-- Distinct admissible run indices give distinct normalized vertices. -/
theorem visit_ne_of_ne {d k l : ℕ} (hk : k < 2 ^ d) (hl : l < 2 ^ d)
    (hkl : k ≠ l) :
    normalizedVisit (K := K) d k ≠ normalizedVisit (K := K) d l := by
  intro h
  apply hkl
  have heq : (⟨k, hk⟩ : Fin (2 ^ d)) = ⟨l, hl⟩ :=
    (visit_injective (K := K) d) (by simpa using h)
  exact Fin.ext_iff.mp heq

/-- The slack-start point is the origin of the normalized cube. -/
theorem visit_zero {d : ℕ} :
    normalizedVisit (K := K) d 0 = 0 := by
  exact (normalized_dantzig_worst_case (K := K) d).start

/-- The first positive-dimensional run point is the all-lower endpoint. -/
theorem visit_zero_eq_endpointPoint {n : ℕ} :
    normalizedVisit (K := K) (n + 1) 0 =
      endpointPointOver (1 / 10 : K) (fun _ : Fin (n + 1) => false) := by
  rw [visit_zero]
  funext i
  induction i using Fin.induction with
  | zero => simp [endpointPointOver_zero]
  | succ i ih =>
    rw [endpointPointOver_succ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (0 : K) = lowerEndpointOver (1 / 10 : K)
      (endpointPointOver (1 / 10 : K) (fun _ : Fin (n + 1) => false) i.castSucc)
    rw [lowerEndpointOver, ← ih]
    simp

/-- The terminal run point is the endpoint with lower choices before the final
coordinate and the upper choice at the final coordinate. -/
theorem visit_terminal_eq_lastUnit {n : ℕ} :
    normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  rw [normalizedVisit_eq_vertex (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
  exact Chvatal.vertex_terminal_eq_lastUnit n

/-- The terminal normalized objective has value one. -/
theorem visit_terminal_last {n : ℕ} :
    normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 := by
  rw [visit_terminal_eq_lastUnit]
  exact lastUnit_last n

/-- Every normalized run point has objective value at most one. -/
theorem visit_last_le_one {n k : ℕ} (hk : k < 2 ^ (n + 1)) :
    normalizedVisit (K := K) (n + 1) k (Fin.last n) ≤ 1 := by
  rw [normalizedVisit_eq_vertex hk]
  exact (isGreatest_normalized (K := K) n).2
    ⟨Chvatal.vertex (K := K) (n + 1) k,
      (Chvatal.vertex_mem_extremePoints hk).1, rfl⟩

/-- Every normalized run point has nonnegative objective value. -/
theorem visit_last_nonneg {n k : ℕ} (hk : k < 2 ^ (n + 1)) :
    0 ≤ normalizedVisit (K := K) (n + 1) k (Fin.last n) := by
  rw [normalizedVisit_eq_vertex hk]
  exact ((mem_feasibleSet.mp (Chvatal.vertex_mem_extremePoints hk).1).mem_unitInterval_of_nonneg
    Chvatal.tenth_nonneg (Fin.last n)).1

/-- The final coordinate is strictly increasing along the projected run. -/
theorem visit_last_strictMono (n : ℕ) :
    StrictMono (fun k : Fin (2 ^ (n + 1)) =>
      normalizedVisit (K := K) (n + 1) k (Fin.last n)) := by
  intro k l hkl
  exact (normalized_dantzig_worst_case (K := K) (n + 1)).improving
    (Fin.mk_lt_mk.mp hkl) l.isLt (Fin.last n) (by simp)

/-- The normalized objective is monotone on every ordered pair of run indices. -/
theorem visit_last_mono {n k l : ℕ}
    (_hk : k < 2 ^ (n + 1)) (hl : l < 2 ^ (n + 1)) (hkl : k ≤ l) :
    normalizedVisit (K := K) (n + 1) k (Fin.last n) ≤
      normalizedVisit (K := K) (n + 1) l (Fin.last n) := by
  by_cases hkl' : k = l
  · simp [hkl']
  · exact ((normalized_dantzig_worst_case (K := K) (n + 1)).improving
      (lt_of_le_of_ne hkl hkl') hl (Fin.last n) (by simp)).le

/-- A run point is terminal exactly when its final coordinate is one. -/
theorem visit_last_eq_one_iff_terminal {n k : ℕ} (hk : k < 2 ^ (n + 1)) :
    normalizedVisit (K := K) (n + 1) k (Fin.last n) = 1 ↔ k = 2 ^ (n + 1) - 1 := by
  rw [normalizedVisit_eq_vertex hk]
  constructor
  · intro h
    have hv : Chvatal.vertex (K := K) (n + 1) k = lastUnit n :=
      (last_eq_one_iff Chvatal.tenth_pos (Chvatal.vertex_mem_extremePoints hk).1).mp h
    have hvertices : Chvatal.vertex (K := K) (n + 1) k =
        Chvatal.vertex (K := K) (n + 1) (2 ^ (n + 1) - 1) := by
      rw [Chvatal.vertex_terminal_eq_lastUnit]
      exact hv
    have hindices := (Chvatal.vertex_injective (K := K) (n + 1))
      (show Chvatal.vertex (K := K) (n + 1) (⟨k, hk⟩ : Fin (2 ^ (n + 1))) =
        Chvatal.vertex (K := K) (n + 1)
          (⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ : Fin (2 ^ (n + 1))) by
        simpa using hvertices)
    exact Fin.ext_iff.mp hindices
  · intro hk'
    subst k
    exact Chvatal.vertex_terminal_last n

/-- The run range is exactly the set of geometric vertices. -/
theorem visit_range_eq_extremePoints (d : ℕ) :
    range (fun k : Fin (2 ^ d) => normalizedVisit (K := K) d k) =
      (feasibleSet (1 / 10 : K) d).extremePoints K := by
  ext y
  simpa only [mem_range, normalizedVisit_eq_vertex (Fin.isLt _)] using
    (Chvatal.mem_extremePoints_iff_indexed_vertex (n := d) (y := y)).symm

/-- The normalized cube is the convex hull of the projected run. -/
theorem visit_convexHull (d : ℕ) :
    feasibleSet (1 / 10 : K) d =
      convexHull K (range (fun k : Fin (2 ^ d) => normalizedVisit (K := K) d k)) := by
  rw [visit_range_eq_extremePoints]
  exact (convexHull_extremePoints_feasibleSet (K := K) Chvatal.tenth_nonneg
    Chvatal.tenth_lt_half).symm

/-- The projected run has exactly one point for each cube vertex. -/
theorem visit_ncard (d : ℕ) :
    Nat.card {y : Fin d → K // ∃ k : Fin (2 ^ d), normalizedVisit (K := K) d k = y} = 2 ^ d := by
  let e : Fin (2 ^ d) ≃ {y : Fin d → K // ∃ k : Fin (2 ^ d), normalizedVisit (K := K) d k = y} :=
    Equiv.ofBijective (fun k => ⟨normalizedVisit (K := K) d k, ⟨k, rfl⟩⟩) ⟨
      fun a b h => (visit_injective (K := K) d) (Subtype.ext_iff.mp h),
      fun y => by rcases y.property with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  calc
    Nat.card {y : Fin d → K // ∃ k : Fin (2 ^ d), normalizedVisit (K := K) d k = y} =
        Nat.card (Fin (2 ^ d)) := (Nat.card_congr e).symm
    _ = 2 ^ d := Nat.card_fin _

/-- Consecutive projected run points are adjacent geometric vertices. -/
theorem visit_adjacent_succ {d k : ℕ} (hk : k + 1 < 2 ^ d) :
    Adjacent (1 / 10 : K) (normalizedVisit (K := K) d k)
      (normalizedVisit (K := K) d (k + 1)) := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  have hk' : k < 2 ^ d - 1 := by omega
  rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ d),
    normalizedVisit_eq_vertex hk]
  obtain ⟨r, s, hs, hp, hadj⟩ := Chvatal.dantzigStep_edge (K := K) (n := d) hk'
  exact hadj

/-- The projected run edge has both endpoints among the geometric extreme points. -/
theorem visit_adjacent_mem_extremePoints {d k : ℕ} (hk : k + 1 < 2 ^ d) :
    normalizedVisit (K := K) d k ∈ (feasibleSet (1 / 10 : K) d).extremePoints K ∧
      normalizedVisit (K := K) d (k + 1) ∈ (feasibleSet (1 / 10 : K) d).extremePoints K := by
  exact (visit_adjacent_succ (K := K) hk).mem_extremePoints

/-- Every projected run edge is a segment face of the normalized feasible region. -/
theorem visit_adjacent_isExtreme {d k : ℕ} (hk : k + 1 < 2 ^ d) :
    IsExtreme K (feasibleSet (1 / 10 : K) d)
      (segment K (normalizedVisit (K := K) d k)
        (normalizedVisit (K := K) d (k + 1))) := by
  exact (visit_adjacent_succ (K := K) hk).2

/-- The geometric edge underlying a pivot is nondegenerate. -/
theorem visit_adjacent_ne {d k : ℕ} (hk : k + 1 < 2 ^ d) :
    normalizedVisit (K := K) d k ≠ normalizedVisit (K := K) d (k + 1) := by
  exact (visit_adjacent_succ (K := K) hk).1

/-- The normalized run is an edge path in its geometric vertex graph. -/
theorem visit_isEdgePath (d : ℕ) :
    ∀ k : Fin (2 ^ d - 1),
      Adjacent (1 / 10 : K) (normalizedVisit (K := K) d k)
        (normalizedVisit (K := K) d (k + 1)) := by
  intro k
  exact visit_adjacent_succ (K := K) (by
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    omega)

/-- The normalized run is an increasing edge path for the last coordinate in
positive dimension. -/
theorem visit_isIncreasingEdgePath (n : ℕ) :
    IncreasingEdgePath (1 / 10 : K)
      (LinearMap.proj (Fin.last n))
      (fun k : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) k) := by
  have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  refine ⟨fun k => visit_mem_extremePoints (K := K) (by omega), ?_, ?_⟩
  · intro i j hij
    have hi : (i : ℕ) < 2 ^ (n + 1) := by omega
    have hj : (j : ℕ) < 2 ^ (n + 1) := by omega
    exact (normalized_dantzig_worst_case (K := K) (n + 1)).improving
      (Fin.mk_lt_mk.mp hij) hj (Fin.last n) (by simp)
  · intro k
    have h := visit_adjacent_succ (K := K) (d := n + 1) (k := k.val) (by
      have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
      omega)
    simpa [Fin.succ] using h

/-- The normalized run gives a Hamiltonian path through all geometric vertices. -/
theorem visit_isHamiltonian (n : ℕ) :
    ∀ y : Fin (n + 1) → K,
      y ∈ (feasibleSet (1 / 10 : K) (n + 1)).extremePoints K ↔
        ∃! k : Fin (2 ^ (n + 1)), normalizedVisit (K := K) (n + 1) k = y := by
  intro y
  constructor
  · intro hy
    rw [← visit_range_eq_extremePoints (K := K) (n + 1)] at hy
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, hk, ?_⟩
    intro l hl
    exact ((visit_injective (K := K) (n + 1)) (hk.trans hl.symm)).symm
  · rintro ⟨k, hk, -⟩
    exact (visit_range_eq_extremePoints (K := K) (n + 1)).symm ▸ ⟨k, hk⟩

/-- The normalized trajectory starts at the geometric origin. -/
theorem visit_start_mem {n : ℕ} :
    normalizedVisit (K := K) (n + 1) 0 ∈ feasibleSet (1 / 10 : K) (n + 1) := by
  exact visit_mem_feasible (K := K) (Nat.two_pow_pos _)

/-- The normalized trajectory ends at the unique last-coordinate maximizer. -/
private theorem visit_terminal_isGreatest {n : ℕ} :
    IsGreatest ((fun y : Fin (n + 1) → K => y (Fin.last n)) ''
      feasibleSet (1 / 10 : K) (n + 1))
      (normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n)) := by
  rw [visit_terminal_last]
  exact isGreatest_normalized (K := K) n

/-- Every normalized run point has a feasible lifted dictionary representative. -/
theorem visit_lift_feasible {n k : ℕ} (hk : k < 2 ^ (n + 1)) :
    liftDictionary (normalizedVisit (K := K) (n + 1) k) ∈
      dictionaryFeasibleSet (Chvatal.initialDictionary (K := K) (n + 1)) := by
  have hv := visit_mem_feasible (K := K) hk
  have hD := Chvatal.equivalent_indexedDictionary (K := K) hk
  change liftDictionary (normalizedVisit (K := K) (n + 1) k) ∈
    (Chvatal.initialDictionary (K := K) (n + 1)).feasibleSet
  rw [(Chvatal.initialDictionary (K := K) (n + 1)).feasibleSet_eq hD]
  exact (liftDictionary_mem_feasibleSet_iff hD _).mpr hv

/-- The normalized objective of a feasible point is bounded by the terminal visit. -/
theorem feasible_last_le_terminal {n : ℕ} {y : Fin (n + 1) → K}
    (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1)) :
    y (Fin.last n) ≤
      normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) := by
  exact (normalized_dantzig_worst_case (K := K) (n + 1)).last_le_terminal
    (Fin.last n) (by simp) hy

/-- A feasible point reaches the terminal objective exactly at the terminal vertex. -/
theorem feasible_last_eq_one_iff_terminal {n : ℕ} {y : Fin (n + 1) → K}
    (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1)) :
    y (Fin.last n) = 1 ↔ y = normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) := by
  exact (normalized_dantzig_worst_case (K := K) (n + 1)).unique_optimum
    (Fin.last n) (by simp) hy

/-- A feasible point at the terminal objective is the endpoint with lower
choices before the final coordinate and the upper choice at the final
coordinate. -/
theorem feasible_last_eq_one_iff_lastUnit {n : ℕ} {y : Fin (n + 1) → K}
    (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1)) :
    y (Fin.last n) = 1 ↔ y = lastUnit n := by
  rw [feasible_last_eq_one_iff_terminal (K := K) hy, visit_terminal_eq_lastUnit]

/-- The final-coordinate values of the run are pairwise distinct. -/
theorem visit_last_injective (n : ℕ) :
    Function.Injective (fun k : Fin (2 ^ (n + 1)) =>
      normalizedVisit (K := K) (n + 1) k (Fin.last n)) := by
  exact (visit_last_strictMono (K := K) n).injective

/-- No two different positive-dimensional run indices have the same objective value. -/
theorem visit_last_ne_of_ne {n : ℕ} {k l : ℕ}
    (hk : k < 2 ^ (n + 1)) (hl : l < 2 ^ (n + 1)) (hkl : k ≠ l) :
    normalizedVisit (K := K) (n + 1) k (Fin.last n) ≠
      normalizedVisit (K := K) (n + 1) l (Fin.last n) := by
  intro h
  apply hkl
  have hfin := (visit_last_injective (K := K) n)
    (show normalizedVisit (K := K) (n + 1) (⟨k, hk⟩ : Fin (2 ^ (n + 1))) (Fin.last n) =
      normalizedVisit (K := K) (n + 1) (⟨l, hl⟩ : Fin (2 ^ (n + 1))) (Fin.last n) by
        simpa using h)
  exact Fin.ext_iff.mp hfin

/-- The objective values of the normalized run lie in the unit interval. -/
theorem visit_last_mem_unitInterval {n k : ℕ} (hk : k < 2 ^ (n + 1)) :
    normalizedVisit (K := K) (n + 1) k (Fin.last n) ∈ Icc 0 1 := by
  exact ⟨visit_last_nonneg (K := K) hk, visit_last_le_one (K := K) hk⟩

/-- A strict objective improvement from a run point is below the terminal visit.
The terminal visit is a later run index and dominates every feasible objective
value. -/
theorem visit_index_of_strict_improvement {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : y ∈ feasibleSet (1 / 10 : K) (n + 1))
    (hgt : normalizedVisit (K := K) (n + 1) k (Fin.last n) < y (Fin.last n)) :
    ∃ l : Fin (2 ^ (n + 1)),
      (⟨k, by omega⟩ : Fin (2 ^ (n + 1))) < l ∧
      normalizedVisit (K := K) (n + 1) k (Fin.last n) <
        normalizedVisit (K := K) (n + 1) l (Fin.last n) ∧
      y (Fin.last n) ≤ normalizedVisit (K := K) (n + 1) l (Fin.last n) := by
  have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  let terminal : Fin (2 ^ (n + 1)) := ⟨2 ^ (n + 1) - 1, by omega⟩
  refine ⟨terminal, ?_, ?_, ?_⟩
  · change k < 2 ^ (n + 1) - 1
    omega
  · exact hgt.trans_le (feasible_last_le_terminal (K := K) hy)
  · exact feasible_last_le_terminal (K := K) hy

end UWCommons.KleeMinty.Normalized

public section

namespace UWCommons.KleeMinty.Normalized

open UWCommons.KleeMinty DeformedCube
open UWCommons.KleeMinty.Chvatal
open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- The normalized trajectory is a strict simplex step at every nonterminal
index. -/
theorem run_strict_simplex_step {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1)) :
    IsStrictSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) k)
      (normalizedVisit (K := K) (n + 1) (k + 1)) := by
  have hN : k < 2 ^ (n + 1) - 1 := by
    have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    omega
  rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ (n + 1)),
    normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ (n + 1))]
  exact dantzigStep_isStrictSimplexStep (K := K) hN

/-- Every strict run step is also a step for the tie-allowing simplex rule. -/
theorem run_simplex_step {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1)) :
    IsSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) k)
      (normalizedVisit (K := K) (n + 1) (k + 1)) := by
  exact (run_strict_simplex_step (K := K) hk).toIsSimplexStep

/-- The geometric normalized step is exactly the projected dictionary pivot. -/
theorem run_simplex_step_iff_pivot {n k : ℕ} (hk : k < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} :
    IsSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) k) y ↔
      ∃ r s, dictionaryStep (indexedDictionary (K := K) (n + 1) k) = .pivot r s ∧
        y = dictionaryPoint (dictionaryPivot (indexedDictionary (K := K) (n + 1) k) r s) := by
  rw [normalizedVisit_eq_vertex hk]
  simpa only [Chvatal.vertex] using
    (isSimplexStep_iff_dantzigPivot (K := K) (N := k) hk (y := y))

/-- The terminal normalized dictionary has no improving simplex step. -/
theorem run_terminal_no_simplex_step {n : ℕ} :
    ¬ ∃ y, IsSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1)) y := by
  intro h
  obtain ⟨y, hy⟩ := h
  have hlt := hy.objective_lt
  rcases hy with ⟨_, s, hs0, hyadj, hsy, hgrad, hmax⟩
  have hopt := (normalized_dantzig_worst_case (K := K) (n + 1)).optimal
    (Fin.last n) (by simp)
  have hterminal := (normalized_dantzig_worst_case (K := K) (n + 1)).terminal
    (Fin.last n) (by simp)
  change normalizedVisit (K := K) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) <
    y (Fin.last n) at hlt
  rw [hterminal] at hlt
  exact (not_lt_of_ge (hopt.2 ⟨y, hyadj.mem_extremePoints.2.1, rfl⟩)) hlt

/-- The normalized trajectory is a strict simplex step at every nonterminal
edge. -/
theorem normalized_edge_is_simplexStep {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1)) :
    IsStrictSimplexStep (feasibleSet (1 / 10 : K) (n + 1))
      (LinearMap.proj (Fin.last n)).toAffineMap dictionaryFacetVariable
      (normalizedVisit (K := K) (n + 1) k)
      (normalizedVisit (K := K) (n + 1) (k + 1)) := by
  exact run_strict_simplex_step (K := K) hk


/-- A nonterminal indexed dictionary pivot reaches the next indexed dictionary
and traverses the corresponding geometric edge of the normalized cube. -/
theorem run_pivot_is_geometric_edge {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1))
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : dictionaryStep (indexedDictionary (K := K) (n + 1) k) = .pivot r s) :
    dictionaryPivot (indexedDictionary (K := K) (n + 1) k) r s =
        indexedDictionary (K := K) (n + 1) (k + 1) ∧
      Adjacent (1 / 10 : K) (normalizedVisit (K := K) (n + 1) k)
        (normalizedVisit (K := K) (n + 1) (k + 1)) := by
  have hN : k < 2 ^ (n + 1) - 1 := by
    have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    omega
  rw [normalizedVisit_eq_vertex (by omega), normalizedVisit_eq_vertex (by omega)]
  exact Chvatal.pivot_eq_next_and_adjacent (K := K) (n := n + 1) hN hstep

/-- The selected entering variable has strictly maximal normalized gradient
among all positive nonbasic rays at a nonterminal run index. -/
theorem run_entering_strict_gradient {n k : ℕ} (hk : k + 1 < 2 ^ (n + 1))
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : dictionaryStep (indexedDictionary (K := K) (n + 1) k) = .pivot r s) :
    0 < nonbasicGradient (indexedDictionary (K := K) (n + 1) k) (Fin.last n) s
        (normalizedVisit (K := K) (n + 1) (k + 1)) ∧
      ∀ ⦃y⦄, Adjacent (1 / 10 : K) (normalizedVisit (K := K) (n + 1) k) y →
        y ≠ normalizedVisit (K := K) (n + 1) (k + 1) →
        ∀ u ∉ dictionaryBasis (indexedDictionary (K := K) (n + 1) k),
          0 < liftDictionary y u →
          nonbasicGradient (indexedDictionary (K := K) (n + 1) k) (Fin.last n) u y <
            nonbasicGradient (indexedDictionary (K := K) (n + 1) k) (Fin.last n) s
              (normalizedVisit (K := K) (n + 1) (k + 1)) := by
  rw [normalizedVisit_eq_vertex (by omega), normalizedVisit_eq_vertex (by omega)]
  exact (Chvatal.dantzigStep_strictly_maximizes_nonbasic_gradient
    (K := K) (n := n) (by have hp := Nat.two_pow_pos (n + 1); omega) hstep).2


/-- The slack-start normalized Dantzig run reaches its terminal dictionary exactly
when the available pivot budget is at least `2^(n+1)-1`. -/
theorem normalized_run_length {n fuel : ℕ} :
    dictionaryRun (initialDictionary (K := K) (n + 1)) fuel =
      .optimal (indexedDictionary (K := K) (n + 1) (2 ^ (n + 1) - 1)) ↔
      2 ^ (n + 1) - 1 ≤ fuel := by
  have h := (normalized_dantzig_worst_case (K := K) (n + 1)).run fuel
  rw [h]
  constructor
  · intro heq
    by_contra hbudget
    have hlt : fuel < 2 ^ (n + 1) - 1 := Nat.lt_of_not_ge hbudget
    simp [hlt] at heq
  · intro hbudget
    simp [hbudget]

end UWCommons.KleeMinty.Normalized
