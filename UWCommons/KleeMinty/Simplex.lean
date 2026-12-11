module

public import UWCommons.KleeMinty.DictionaryBasis
public import UWCommons.KleeMinty.DictionaryFacets
public import UWCommons.KleeMinty.Pivot
public import UWCommons.KleeMinty.Polytope
public import UWCommons.KleeMinty.ReflectedPath
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Klee–Minty worst case in normalized coordinates

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970), published in *Inequalities III*
(1972), pp. 159–175 ([original proceedings scan][KleeMinty]). Section 4,
pp. 162–164, gives the successive intervals and increasing path. Section 7,
pp. 171–172, describes Dantzig's rule in terms of the gradient per unit of
the entering nonbasic variable and defines `Ξ(d, m)` as the longest simplex
path over simple `d`-polytopes with `m` facets. Section 8, p. 174, equation (36),
states `Ξ(d, 2d) ≥ 2^d - 1`. The witness here has dimension `n` and `2 * n` facets.

In every dimension, starting from the all-slack dictionary, the largest
positive reduced-cost rule with the minimum-ratio test takes exactly
`2 ^ n - 1` pivots and reaches an optimum. The induced path in the normalized
cube at `ε = 1/10` visits each of its `2 ^ n` geometric vertices once and
traverses an edge at every pivot. In positive dimension its objective is the
last coordinate. The run begins at its unique minimum, the origin, and
strictly ascends to its unique maximum at the last unit vector.

The algorithm is Cslib Frontier's Dantzig implementation on Chvátal's
dictionary, with smallest-index tie breaking. Samuel Schlesinger's pinned
development supplies the run length, the dictionaries and the unnormalized
optimality result. The linear equivalence and lifting lemmas transport the
solutions and objective to the concrete normalized cube. This module proves
the rational cube instance of the bound, using the coefficients of Chvátal's
*Linear Programming*, Chapter 4.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set Matrix Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

open DeformedCube

namespace Chvatal

/-- The normalized basic point of the dictionary with index `N`. -/
@[expose] def vertex (n N : ℕ) : Fin n → ℚ := dictionaryPoint (vertexDictionary n N)

end Chvatal

/-- The normalized basic point returned by Frontier's slack-start Dantzig run
with the given pivot budget. After termination it is the terminal point. -/
@[expose] def normalizedVisit (n fuel : ℕ) : Fin n → ℚ :=
  match (initialDictionary n).dantzigRun fuel with
  | .optimal D | .unbounded D _ | .outOfFuel D => dictionaryPoint D

/-- The entire normalized trajectory is the projection of Frontier's actual
run. Budgets past termination still project to the terminal dictionary. -/
theorem normalizedVisit_eq_frontier_dictionary (n fuel : ℕ) :
    normalizedVisit n fuel =
      dictionaryPoint (Cslib.Algorithms.Lean.Simplex.KleeMinty.dict n (min fuel (2 ^ n - 1))) := by
  unfold normalizedVisit
  rw [show (initialDictionary n).dantzigRun fuel = _ from dantzigRun_kleeMinty n fuel]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (Nat.le_of_not_gt h)]

/-- An improving step with a unique gradient-maximizing neighbor in the sense of
Klee and Minty, §7, p. 172. The objective is `orientation` times coordinate `i`. -/
@[expose] def StrictGradientStep {n : ℕ} (D : Dictionary (Fin (n + n)) ℚ)
    (i : Fin n) (orientation : ℚ) (z : Fin n → ℚ) : Prop :=
  (∀ y, Adjacent (1 / 10) (dictionaryPoint D) y →
    ∃! u, u ∉ D.basis ∧ 0 < liftDictionary y u) ∧
  ∃ s ∉ D.basis, Adjacent (1 / 10) (dictionaryPoint D) z ∧ 0 < liftDictionary z s ∧
    0 < orientation * nonbasicGradient D i s z ∧
    ∀ ⦃y⦄, Adjacent (1 / 10) (dictionaryPoint D) y → y ≠ z →
      ∀ u ∉ D.basis, 0 < liftDictionary y u →
        orientation * nonbasicGradient D i u y < orientation * nonbasicGradient D i s z

/-- Full normalized worst-case statement for the imported dictionary rule.
The `run` field identifies each indexed dictionary used in the pivot and
gradient fields with the corresponding output of the slack-start run.
The finite visit indices include the initial and terminal vertices. -/
structure NormalizedWorstCase (n : ℕ) : Prop where
  full_dimensional : affineSpan ℚ (feasibleSet (1 / 10) n) = ⊤
  facets : Nat.card {F : Set (Fin n → ℚ) // IsFacet (1 / 10) F} = 2 * n
  simple {y : Fin n → ℚ} (hy : y ∈ (feasibleSet (1 / 10) n).extremePoints ℚ) :
    Nat.card {F : Set (Fin n → ℚ) // IsFacet (1 / 10) F ∧ y ∈ F} = n
  run (fuel : ℕ) :
    (initialDictionary n).dantzigRun fuel =
      if fuel < 2 ^ n - 1 then .outOfFuel (Chvatal.vertexDictionary n fuel)
      else .optimal (Chvatal.vertexDictionary n (2 ^ n - 1))
  start : normalizedVisit n 0 = 0
  start_strict_minimum (i : Fin n) (hi : i.val + 1 = n) {y : Fin n → ℚ}
      (hy : y ∈ feasibleSet (1 / 10) n) (hne : y ≠ normalizedVisit n 0) :
    normalizedVisit n 0 i < y i
  extreme_iff (y : Fin n → ℚ) :
    y ∈ (feasibleSet (1 / 10) n).extremePoints ℚ ↔
      ∃ i : Fin (2 ^ n), normalizedVisit n i = y
  distinct : Function.Injective (fun i : Fin (2 ^ n) => normalizedVisit n i)
  polytope : feasibleSet (1 / 10) n =
    convexHull ℚ (range (fun i : Fin (2 ^ n) => normalizedVisit n i))
  pivot_edge {k : ℕ} (hk : k < 2 ^ n - 1) :
    ∃ r s, (Chvatal.vertexDictionary n k).dantzigStep = .pivot r s ∧
      (Chvatal.vertexDictionary n k).pivot r s = Chvatal.vertexDictionary n (k + 1) ∧
      Adjacent (1 / 10) (normalizedVisit n k) (normalizedVisit n (k + 1))
  pivot_gradient {k : ℕ} (hk : k < 2 ^ n - 1) {r s : Fin (n + n)}
      (hs : (Chvatal.vertexDictionary n k).dantzigStep = .pivot r s)
      (i : Fin n) (hi : i.val + 1 = n) :
    0 < liftDictionary (normalizedVisit n (k + 1)) s ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (normalizedVisit n k) y →
        ∀ u ∉ (Chvatal.vertexDictionary n k).basis, 0 < liftDictionary y u →
          nonbasicGradient (Chvatal.vertexDictionary n k) i u y ≤
            nonbasicGradient (Chvatal.vertexDictionary n k) i s (normalizedVisit n (k + 1))
  optimal (i : Fin n) (hi : i.val + 1 = n) :
    IsGreatest ((fun y : Fin n → ℚ => y i) '' feasibleSet (1 / 10) n) 1
  terminal (i : Fin n) (hi : i.val + 1 = n) :
    normalizedVisit n (2 ^ n - 1) i = 1
  unique_optimum (i : Fin n) (hi : i.val + 1 = n) {y : Fin n → ℚ}
      (hy : y ∈ feasibleSet (1 / 10) n) :
    y i = 1 ↔ y = normalizedVisit n (2 ^ n - 1)
  improving {a b : ℕ} (hab : a < b) (hb : b < 2 ^ n)
      (i : Fin n) (hi : i.val + 1 = n) :
    normalizedVisit n a i < normalizedVisit n b i

namespace Chvatal

open Cslib.Algorithms.Lean.Simplex.KleeMinty

variable {n N : ℕ}

@[simp] theorem vertexDictionary_zero (n : ℕ) :
    vertexDictionary n 0 = initialDictionary n := slackDictionary_kleeMinty.symm

theorem equivalent_vertexDictionary (hN : N < 2 ^ n) :
    (initialDictionary n).Equivalent (vertexDictionary n N) := by
  induction N with
  | zero => rw [vertexDictionary_zero]
  | succ N ih =>
    have hstep : N < 2 ^ n - 1 := by omega
    obtain ⟨r, s, h, hp⟩ := dantzigStep_dict (K := ℚ) hstep
    have hequiv := ((vertexDictionary n N).dantzigStep_eq_pivot_spec (feasible_dict N) h).1
    rw [hp] at hequiv
    exact (ih (by omega)).trans hequiv

/-- The actual basic solution of the imported dictionary is the geometric endpoint vertex
encoded by that dictionary's basis. -/
theorem vertex_eq_endpointPoint (hN : N < 2 ^ n) :
    vertex n N = endpointPoint (1 / 10) (choices n N) := by
  apply eq_endpointPoint_of_eq_bound
  intro i
  have hD := equivalent_vertexDictionary hN
  cases h : choices n N i with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    apply dictionaryPoint_eq_lowerBound_of_notMem_basis hD
    rw [castAdd_mem_basis_iff, h]
    exact Bool.false_ne_true
  | true =>
    rw [ite_eq_left rfl]
    apply dictionaryPoint_eq_upperBound_of_notMem_basis hD
    rw [natAdd_mem_basis_iff, h]
    decide

private theorem tenth_nonneg : (0 : ℚ) ≤ 1 / 10 := by norm_num
private theorem tenth_lt_half : (1 / 10 : ℚ) < 1 / 2 := by norm_num

/-- Before and at termination, a run with fuel `k` projects to the normalized
basic solution of Frontier's dictionary indexed by `k`. -/
theorem _root_.UWCommons.KleeMinty.normalizedVisit_eq_vertex {k : ℕ} (hk : k < 2 ^ n) :
    normalizedVisit n k = vertex n k := by
  rw [normalizedVisit_eq_frontier_dictionary, min_eq_left (by omega)]
  rfl

theorem vertex_mem_extremePoints (hN : N < 2 ^ n) :
    vertex n N ∈ (feasibleSet (1 / 10) n).extremePoints ℚ :=
  (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mpr
    ⟨choices n N, (vertex_eq_endpointPoint hN).symm⟩

/-- The bits used by the dictionary basis are the bits of the reflected Gray code. -/
theorem choices_eq_reflectedChoices (n N : ℕ) : choices n N = reflectedChoices n N := by
  funext i
  rw [choices_apply, reflectedChoices, PaperLib.Nat.testBit_grayCode]

/-- The normalized dictionary trajectory is the geometric reflected path. -/
theorem _root_.UWCommons.KleeMinty.reflectedVertex_eq_dantzig_vertex (hN : N < 2 ^ n) :
    reflectedVertex (1 / 10) n N = vertex n N := by
  rw [vertex_eq_endpointPoint hN, choices_eq_reflectedChoices, reflectedVertex]

/-- The dictionary indices enumerate all lower and upper endpoint choices bijectively. -/
theorem choices_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (2 ^ n) => choices n i) := by
  simpa only [choices_eq_reflectedChoices] using reflectedChoices_bijective n

theorem vertex_injective (n : ℕ) : Function.Injective (fun i : Fin (2 ^ n) => vertex n i) := by
  have h : (fun i : Fin (2 ^ n) => vertex n i) = fun i : Fin (2 ^ n) => reflectedVertex (1 / 10) n i :=
    funext fun i => (reflectedVertex_eq_dantzig_vertex i.isLt).symm
  rw [h]
  exact reflectedVertex_injective tenth_nonneg tenth_lt_half n

/-- Every geometric vertex occurs in the normalized run. -/
theorem mem_extremePoints_iff_visit {y : Fin n → ℚ} :
    y ∈ (feasibleSet (1 / 10) n).extremePoints ℚ ↔
      ∃ i : Fin (2 ^ n), vertex n i = y := by
  simpa only [reflectedVertex_eq_dantzig_vertex (Fin.isLt _)] using
    (mem_extremePoints_iff_reflectedVertex tenth_nonneg tenth_lt_half (x := y))

@[simp] theorem vertex_zero (n : ℕ) : vertex n 0 = 0 := by
  rw [← reflectedVertex_eq_dantzig_vertex (Nat.two_pow_pos n), reflectedVertex_zero]

/-- Any pivot between two of the indexed dictionaries changes endpoint choices only in the
pair of the leaving variable. This uses the basis exchange, independent of the bit order. -/
theorem choices_eq_off_leaving_pair {M : ℕ} {r s : Fin (n + n)}
    (hp : (vertexDictionary n N).pivot r s = vertexDictionary n M)
    {i : Fin n} (hi : i ≠ pair r) : choices n N i = choices n M i := by
  by_contra h
  let v := var i (choices n N i)
  have hv : v ∈ (vertexDictionary n N).basis := (var_mem_basis_iff _ _).mpr rfl
  have hvr : v ≠ r := fun he => hi ((pair_var_eq _ _).symm.trans (congrArg pair he))
  have hm : v ∈ (vertexDictionary n M).basis := hp ▸
    (vertexDictionary n N).mem_pivot_basis.mpr (.inr ⟨hv, hvr⟩)
  exact h ((var_mem_basis_iff _ _).mp hm).symm

/-- An actual step before the terminal dictionary is a pivot to the next geometric vertex. -/
theorem dantzigStep_edge (hN : N < 2 ^ n - 1) :
    ∃ r s, (vertexDictionary n N).dantzigStep = .pivot r s ∧
      (vertexDictionary n N).pivot r s = vertexDictionary n (N + 1) ∧
      Adjacent (1 / 10) (vertex n N) (vertex n (N + 1)) := by
  obtain ⟨r, s, hs, hp⟩ := dantzigStep_dict (K := ℚ) hN
  refine ⟨r, s, hs, hp, ?_⟩
  rw [← reflectedVertex_eq_dantzig_vertex (by omega : N < 2 ^ n),
    ← reflectedVertex_eq_dantzig_vertex (by omega : N + 1 < 2 ^ n)]
  exact adjacent_reflectedVertex_succ tenth_nonneg tenth_lt_half hN

/-- The leaving and entering variables lie in the pair of the lowest zero bit.
In the normalized geometry this is precisely the endpoint choice that flips. -/
theorem dantzigStep_at_first_zero_bit (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    (vertexDictionary n N).dantzigStep =
      .pivot (var i (choices n N i)) (var i (!choices n N i)) ∧
      choices n (N + 1) = flipChoice (choices n N) i := by
  refine ⟨(vertexDictionary n N).dantzigStep_eq_pivot_iff.mpr
    ⟨dantzigEntering_dict hN hi hfirst, blandLeaving_dict hi⟩, ?_⟩
  have hp : (vertexDictionary n N).pivot (var i (choices n N i)) (var i (!choices n N i)) =
      vertexDictionary n (N + 1) := pivot_dict hi hfirst
  funext j
  obtain rfl | hj := eq_or_ne j i
  · rw [flipChoice_same]
    apply (var_mem_basis_iff _ _).mp
    rw [← hp]
    exact (vertexDictionary n N).mem_pivot_basis.mpr (.inl rfl)
  · rw [flipChoice_of_ne _ hj]
    exact (choices_eq_off_leaving_pair hp (by simpa only [pair_var_eq] using hj)).symm

/-- The selected dictionary ray traverses the geometric edge up to the ratio of its leaving
row. The ratio is strictly positive for every pivot on this trajectory. -/
theorem dantzigStep_sweeps_edge (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary n N).dantzigStep = .pivot r s) :
    0 < (vertexDictionary n N).ratio s r ∧
      segment ℚ (vertex n N) (vertex n (N + 1)) =
        dictionaryRayPoint (vertexDictionary n N) s '' Icc 0 ((vertexDictionary n N).ratio s r) := by
  obtain ⟨r', s', hstep', hp, hadj⟩ := dantzigStep_edge hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  obtain ⟨he, hl⟩ := (vertexDictionary n N).dantzigStep_eq_pivot_iff.mp hstep
  have hs := ((vertexDictionary n N).dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hr, hc, _, _⟩ := (vertexDictionary n N).blandLeaving_eq_some_iff.mp hl
  have hfeas := feasible_dict (K := ℚ) (n := n) N
  refine ⟨lt_of_le_of_ne ((vertexDictionary n N).ratio_nonneg hfeas hr hc) ?_, ?_⟩
  · intro hzero
    have heq := dictionaryPoint_pivot hr hs hc.ne
    rw [hp, ← hzero, dictionaryRayPoint_zero] at heq
    exact hadj.1 heq.symm
  · have hsegment := segment_dictionaryPoint_dantzigPivot hfeas hstep
    rw [hp] at hsegment
    exact hsegment

/-- At each indexed vertex, exactly the nonbasic dictionary variables vanish. -/
theorem liftDictionary_vertex_eq_zero_iff {u : Fin (n + n)} (hN : N < 2 ^ n) :
    liftDictionary (vertex n N) u = 0 ↔ u ∉ (vertexDictionary n N).basis := by
  rw [vertex_eq_endpointPoint hN]
  induction u using Fin.addCases with
  | left i =>
    rw [← var_true i, liftDictionary_var_endpointPoint_eq_zero_iff, var_mem_basis_iff]
  | right i =>
    rw [← var_false i, liftDictionary_var_endpointPoint_eq_zero_iff, var_mem_basis_iff]

/-- The nonbasic variable that becomes positive on an edge specifies the
unique coordinate to flip at the starting vertex. -/
theorem adjacent_eq_flip_of_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → ℚ}
    (hy : Adjacent (1 / 10) (vertex n N) y) {s : Fin (n + n)}
    (hs : s ∉ (vertexDictionary n N).basis) (hpos : 0 < liftDictionary y s) :
    y = endpointPoint (1 / 10) (flipChoice (choices n N) (pair s)) := by
  obtain ⟨a, b, ha, rfl, i, hne, hsame⟩ :=
    (adjacent_iff_exists_choices tenth_nonneg tenth_lt_half).mp hy
  have ha' := endpointPoint_injective_of_lt_half tenth_nonneg tenth_lt_half n
    (ha.trans (vertex_eq_endpointPoint hN))
  subst a
  have hb : b (pair s) = !choices n N (pair s) := by
    by_contra h
    apply hpos.ne'
    rw [eq_nonbasic_var_of_notMem hs, liftDictionary_var_endpointPoint_eq_zero_iff]
    exact h
  have hi : pair s = i := by
    by_contra h
    exact Bool.not_ne_self _ (hb.symm.trans (hsame _ h).symm)
  rw [hi]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [flipChoice_same, ← hi]
    exact hb
  · rw [flipChoice_of_ne _ hj, hsame _ hj]

/-- Each geometric neighbor lies on the line of its unique changed nonbasic variable, which is
positive at that neighbor. The other nonbasic variables stay at zero. -/
theorem adjacent_vertex_dictionaryRay (hN : N < 2 ^ n) {y : Fin n → ℚ}
    (hy : Adjacent (1 / 10) (vertex n N) y) :
    ∃! s, s ∉ (vertexDictionary n N).basis ∧ 0 < liftDictionary y s ∧
      y = dictionaryRayPoint (vertexDictionary n N) s (liftDictionary y s) ∧
      ∀ u ∉ (vertexDictionary n N).basis, u ≠ s → liftDictionary y u = 0 := by
  obtain ⟨a, b, ha, rfl, i, _, hsame⟩ :=
    (adjacent_iff_exists_choices tenth_nonneg tenth_lt_half).mp hy
  have hchoices : a = choices n N := endpointPoint_injective_of_lt_half tenth_nonneg tenth_lt_half n
    (ha.trans (vertex_eq_endpointPoint hN))
  rw [hchoices] at hsame
  let s := var i (!choices n N i)
  have hs : s ∉ (vertexDictionary n N).basis := mem_dict_basis.not.mpr (not_basic_var_not N i)
  have hD := equivalent_vertexDictionary hN
  have hzero (u : Fin (n + n)) (hu : u ∉ (vertexDictionary n N).basis) (hne : u ≠ s) :
      liftDictionary (endpointPoint (1 / 10) b) u = 0 := by
    have hji : pair u ≠ i := fun h => hne ((eq_nonbasic_var_of_notMem hu).trans (by rw [h]))
    rw [eq_nonbasic_var_of_notMem hu, liftDictionary_var_endpointPoint_eq_zero_iff, ← hsame _ hji]
    exact (Bool.not_ne_self _).symm
  have hyLine := eq_dictionaryRayPoint_of_other_nonbasic_zero hD hs _ hzero
  have hyFeas := (liftDictionary_mem_feasibleSet_iff hD _).mpr hy.mem_extremePoints.2.1
  have hnonneg := ((vertexDictionary n N).mem_feasibleSet.mp hyFeas).2 s
  refine ⟨s, ⟨hs, lt_of_le_of_ne hnonneg ?_, hyLine, hzero⟩, ?_⟩
  · intro hz
    apply hy.1
    rw [hyLine, ← hz, dictionaryRayPoint_zero]
    rfl
  · intro u hu
    by_contra hne
    exact hu.2.1.ne' (hzero u hu.1 hne)

/-- Every neighbor makes exactly one nonbasic variable positive. -/
theorem adjacent_vertex_unique_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → ℚ}
    (hy : Adjacent (1 / 10) (vertex n N) y) :
    ∃! s, s ∉ (vertexDictionary n N).basis ∧ 0 < liftDictionary y s := by
  obtain ⟨s, ⟨hs, hpos, -, hzero⟩, -⟩ := adjacent_vertex_dictionaryRay hN hy
  exact ⟨s, ⟨hs, hpos⟩, fun u hu => by
    by_contra hne
    exact hu.2.ne' (hzero u hu.1 hne)⟩

/-- Conversely, every nonbasic variable at an indexed dictionary has a
unique geometric neighbor where it becomes positive. -/
theorem nonbasic_pos_at_unique_neighbor (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary n N).basis) :
    ∃! y, Adjacent (1 / 10) (vertex n N) y ∧ 0 < liftDictionary y u := by
  let y := endpointPoint (1 / 10) (flipChoice (choices n N) (pair u))
  have hy : Adjacent (1 / 10) (vertex n N) y := by
    rw [vertex_eq_endpointPoint hN]
    exact adjacent_flipChoice tenth_nonneg tenth_lt_half _ _
  have hfeas := (liftDictionary_mem_feasibleSet_iff (equivalent_vertexDictionary hN) y).mpr
    hy.mem_extremePoints.2.1
  have hnonneg := ((vertexDictionary n N).mem_feasibleSet.mp hfeas).2 u
  have hne : liftDictionary y u ≠ 0 := by
    intro hz
    have hz' : liftDictionary y (var (pair u) (!choices n N (pair u))) = 0 := by
      rw [← eq_nonbasic_var_of_notMem hu]
      exact hz
    exact (liftDictionary_var_endpointPoint_eq_zero_iff _ _ _).mp hz' (flipChoice_same _ _)
  exact ⟨y, ⟨hy, lt_of_le_of_ne hnonneg hne.symm⟩, fun _ hy' =>
    adjacent_eq_flip_of_nonbasic_pos hN hy'.1 hu hy'.2⟩

/-- Each geometric gradient in dictionary units is the reduced cost, divided
by the positive scale used to normalize the last coordinate. -/
theorem nonbasicGradient_eq_scaled_objCoeff {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → ℚ} (hy : Adjacent (1 / 10) (vertex (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) u y =
      (vertexDictionary (n + 1) N).objCoeff u / scale n := by
  obtain ⟨s, ⟨hs, _, hline, hzero⟩, _⟩ := adjacent_vertex_dictionaryRay hN hy
  have he : u = s := by
    by_contra hne
    exact hpos.ne' (hzero u hu hne)
  subst s
  exact (congrArg (nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) u) hline).trans
    (nonbasicGradient_dictionaryRayPoint (equivalent_vertexDictionary hN) hs hpos.ne')

/-- The absolute last-coordinate gradient of every oriented edge, in the units
of its entering facet variable. The coordinate pair indexes the changed bound. -/
theorem abs_nonbasicGradient_eq_pow_div_scale {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → ℚ} (hy : Adjacent (1 / 10) (vertex (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    |nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) u y| =
      10 ^ (n - (pair u : ℕ)) / scale n := by
  rw [nonbasicGradient_eq_scaled_objCoeff hN hy hu hpos, abs_div, abs_of_pos (scale_pos n),
    abs_objCoeff_eq_pow hu, Nat.add_sub_cancel]

/-- Klee and Minty, §7, p. 173, inequality (33) in Chvátal's units.
The scaled unit interval has absolute gradient `1 / scale (n + 1)` in both
directions. This is strictly below `1 / 10` times the absolute gradient of
every oriented edge of the preceding cube. -/
theorem appendFacet_gradient_lt_scaled_prefix_gradient {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → ℚ} (hy : Adjacent (1 / 10) (vertex (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    1 / scale (n + 1) <
      (1 / 10) * |nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) u y| := by
  rw [abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos, scale_succ, ← mul_div_assoc,
    ← div_div]
  apply (div_lt_div_iff_of_pos_right (scale_pos n)).mpr
  have hpow : (1 : ℚ) ≤ 10 ^ (n - (pair u : ℕ)) := one_le_pow₀ (by norm_num)
  exact (by norm_num : (1 / 100 : ℚ) < (1 / 10) * 1).trans_le
    (mul_le_mul_of_nonneg_left hpow (by norm_num))

/-- The actual pivot maximizes Klee and Minty's nonbasic gradient among all
geometric neighbors, using the original dictionary variables as units. -/
theorem dantzigStep_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (n + 1) N).dantzigStep = .pivot r s) :
    0 < liftDictionary (vertex (n + 1) (N + 1)) s ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (n + 1) N) y →
        ∀ u ∉ (vertexDictionary (n + 1) N).basis, 0 < liftDictionary y u →
          nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) u y ≤
            nonbasicGradient (vertexDictionary (n + 1) N) (Fin.last n) s (vertex (n + 1) (N + 1)) := by
  obtain ⟨r', s', hs', hp, hadj⟩ := dantzigStep_edge hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hs')
  obtain ⟨he, hl⟩ := (vertexDictionary (n + 1) N).dantzigStep_eq_pivot_iff.mp hstep
  obtain ⟨hs, _, hmax, _⟩ := (vertexDictionary (n + 1) N).dantzigEntering_eq_some_iff.mp he
  obtain ⟨hr, hc, _, _⟩ := (vertexDictionary (n + 1) N).blandLeaving_eq_some_iff.mp hl
  have hD : (initialDictionary (n + 1)).Equivalent (vertexDictionary (n + 1) N) :=
    equivalent_vertexDictionary (by omega)
  have heq := dictionaryPoint_pivot hr hs hc.ne
  rw [hp] at heq
  have ht := (dantzigStep_sweeps_edge hN hstep).1
  have hpos : 0 < liftDictionary (vertex (n + 1) (N + 1)) s := by
    change 0 < liftDictionary (dictionaryPoint (vertexDictionary (n + 1) (N + 1))) s
    rw [heq, liftDictionary_dictionaryRayPoint hD hs]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      (vertexDictionary (n + 1) N).basicSolution_of_notMem hs,
      (vertexDictionary (n + 1) N).ray_self, mul_one, zero_add] using ht
  refine ⟨hpos, ?_⟩
  intro y hy v hv hvpos
  rw [nonbasicGradient_eq_scaled_objCoeff (by omega) hy hv hvpos,
    nonbasicGradient_eq_scaled_objCoeff (by omega) hadj hs hpos]
  exact (div_le_div_iff_of_pos_right (scale_pos n)).mpr (hmax v hv)

/-- The dictionary step's next vertex strictly beats every other neighbor for
the nonbasic gradient, regardless of index tie breaking. -/
theorem dantzigStep_strictGradientStep {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    StrictGradientStep (vertexDictionary (n + 1) N) (Fin.last n) 1 (vertex (n + 1) (N + 1)) := by
  obtain ⟨r, s, hstep, _, hadj⟩ := dantzigStep_edge hN
  have he := ((vertexDictionary _ N).dantzigStep_eq_pivot_iff.mp hstep).1
  obtain ⟨hs, hcost, _, _⟩ := (vertexDictionary _ N).dantzigEntering_eq_some_iff.mp he
  obtain ⟨hpos, hmax⟩ := dantzigStep_maximizes_nonbasic_gradient hN hstep
  have hN' : N < 2 ^ (n + 1) := by omega
  refine ⟨fun _ => adjacent_vertex_unique_nonbasic_pos hN', s, hs, hadj, hpos, ?_, ?_⟩
  · rw [one_mul, nonbasicGradient_eq_scaled_objCoeff hN' hadj hs hpos]
    exact div_pos hcost (scale_pos n)
  intro y hy hne u hu hypos
  simp only [one_mul]
  apply lt_of_le_of_ne (hmax hy u hu hypos)
  intro h
  rw [nonbasicGradient_eq_scaled_objCoeff hN' hy hu hypos,
    nonbasicGradient_eq_scaled_objCoeff hN' hadj hs hpos] at h
  have hc := (div_left_inj₀ (scale_pos n).ne').mp h
  have heq := objCoeff_abs_injective_on_nonbasic hu hs (congrArg abs hc)
  subst u
  exact hne ((adjacent_eq_flip_of_nonbasic_pos hN' hy hs hypos).trans
    (adjacent_eq_flip_of_nonbasic_pos hN' hadj hs hpos).symm)

/-- Reflecting the cube exchanges the lower and upper facet variables at the
last coordinate. The other facet variables keep their values and units. -/
private def reflectVariable (u : Fin ((n + 1) + (n + 1))) : Fin ((n + 1) + (n + 1)) :=
  Fin.addCases (fun i => if i = Fin.last n then Fin.natAdd (n + 1) i else Fin.castAdd (n + 1) i)
    (fun i => if i = Fin.last n then Fin.castAdd (n + 1) i else Fin.natAdd (n + 1) i) u

private theorem reflectVariable_reflectVariable (u : Fin ((n + 1) + (n + 1))) :
    reflectVariable (reflectVariable u) = u := by
  induction u using Fin.addCases <;> rename_i i <;> by_cases hi : i = Fin.last n <;>
    simp only [reflectVariable, Fin.addCases_left, Fin.addCases_right, hi, ite_true, ite_false]

private theorem liftDictionary_reflectLast (y : Fin (n + 1) → ℚ)
    (u : Fin ((n + 1) + (n + 1))) :
    liftDictionary (reflectLast y) (reflectVariable u) = liftDictionary y u := by
  induction u using Fin.addCases <;> rename_i i <;> rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simp only [reflectVariable, Fin.addCases_left, ite_true, liftDictionary_natAdd,
      liftDictionary_castAdd, lowerBound_reflectLast, reflectLast_last]
    ring
  · simp only [reflectVariable, Fin.addCases_left, ite_eq_right hi, liftDictionary_castAdd,
      lowerBound_reflectLast, reflectLast_apply_of_ne _ hi]
  · simp only [reflectVariable, Fin.addCases_right, ite_true, liftDictionary_castAdd,
      liftDictionary_natAdd, lowerBound_reflectLast, reflectLast_last]
    ring
  · simp only [reflectVariable, Fin.addCases_right, ite_eq_right hi, liftDictionary_natAdd,
      lowerBound_reflectLast, reflectLast_apply_of_ne _ hi]

/-- Reversing an edge of the run strictly maximizes the nonbasic gradient
for the negated objective, using the same facet variables as the forward run. -/
theorem reverse_strictGradientStep {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    StrictGradientStep (vertexDictionary (n + 1) (N + 1)) (Fin.last n) (-1) (vertex (n + 1) N) := by
  let M := 2 ^ (n + 1) - 1 - (N + 1)
  have hM : M < 2 ^ (n + 1) - 1 := by dsimp [M]; omega
  have hforward (j : ℕ) (hj : j < 2 ^ (n + 1)) :
      vertex (n + 1) (2 ^ (n + 1) - 1 - j) = reflectLast (vertex (n + 1) j) := by
    rw [← reflectedVertex_eq_dantzig_vertex hj,
      ← reflectedVertex_eq_dantzig_vertex (by omega : 2 ^ (n + 1) - 1 - j < 2 ^ (n + 1))]
    exact reflectedVertex_reverse hj
  have hsrc := hforward (N + 1) (by omega)
  change vertex (n + 1) M = _ at hsrc
  have hdest := hforward N (by omega)
  rw [show 2 ^ (n + 1) - 1 - N = M + 1 by dsimp [M]; omega] at hdest
  have hLift (y : Fin (n + 1) → ℚ) (u : Fin ((n + 1) + (n + 1))) :
      liftDictionary y (reflectVariable u) = liftDictionary (reflectLast y) u := by
    rw [← liftDictionary_reflectLast (reflectLast y) u, reflectLast_involutive n]
  have hvar (u : Fin ((n + 1) + (n + 1))) :
      reflectVariable u ∉ (vertexDictionary (n + 1) (N + 1)).basis ↔
        u ∉ (vertexDictionary (n + 1) M).basis := by
    rw [← liftDictionary_vertex_eq_zero_iff (by omega : N + 1 < 2 ^ (n + 1)),
      ← liftDictionary_vertex_eq_zero_iff (by omega : M < 2 ^ (n + 1)), hsrc, hLift]
  have hgrad (y : Fin (n + 1) → ℚ) (u : Fin ((n + 1) + (n + 1))) :
      nonbasicGradient (vertexDictionary (n + 1) M) (Fin.last n) u (reflectLast y) =
        -nonbasicGradient (vertexDictionary (n + 1) (N + 1)) (Fin.last n) (reflectVariable u) y := by
    unfold nonbasicGradient
    change (reflectLast y (Fin.last n) - vertex (n + 1) M (Fin.last n)) / _ =
      -((y (Fin.last n) - vertex (n + 1) (N + 1) (Fin.last n)) / _)
    rw [hsrc, reflectLast_last, reflectLast_last, ← hLift, ← neg_div]
    congr 1
    ring
  obtain ⟨-, s, hs, _, hpos, himproving, hmax⟩ := dantzigStep_strictGradientStep hM
  obtain ⟨_, _, _, _, hadj⟩ := dantzigStep_edge hN
  have hN' : N + 1 < 2 ^ (n + 1) := by omega
  refine ⟨fun _ => adjacent_vertex_unique_nonbasic_pos hN',
    reflectVariable s, (hvar s).mpr hs, hadj.symm, ?_, ?_, ?_⟩
  · rw [hLift, ← hdest]
    exact hpos
  · rw [one_mul, hdest, hgrad] at himproving
    simpa only [neg_one_mul] using himproving
  intro y hy hne u hu hypos
  have hy' : Adjacent (1 / 10) (vertex (n + 1) M) (reflectLast y) :=
    hsrc ▸ Adjacent.reflectLast tenth_nonneg tenth_lt_half hy
  have hne' : reflectLast y ≠ vertex (n + 1) (M + 1) := by
    rw [hdest]
    exact fun h => hne ((reflectLast_involutive n).injective h)
  have hu' : reflectVariable u ∉ (vertexDictionary (n + 1) M).basis :=
    (hvar _).mp (by simpa only [reflectVariable_reflectVariable] using hu)
  have hypos' : 0 < liftDictionary (reflectLast y) (reflectVariable u) := by
    rw [liftDictionary_reflectLast]
    exact hypos
  have h := hmax hy' hne' (reflectVariable u) hu' hypos'
  rw [one_mul, one_mul, hdest, hgrad, hgrad, reflectVariable_reflectVariable] at h
  simpa only [neg_one_mul] using h

/-- The terminal dictionary projects to the unique maximizer over the whole normalized cube. -/
theorem vertex_terminal_eq_lastUnit (n : ℕ) :
    vertex (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  rw [← reflectedVertex_eq_dantzig_vertex (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
  exact reflectedVertex_terminal (by norm_num) tenth_lt_half n

/-- The normalized objective attains one at the final dictionary. -/
theorem vertex_terminal_last (n : ℕ) : vertex (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 := by
  rw [vertex_terminal_eq_lastUnit, lastUnit_last]

/-- The preceding objective values strictly increase in the normalized units. -/
theorem vertex_last_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 2 ^ (n + 1)) :
    vertex (n + 1) a (Fin.last n) < vertex (n + 1) b (Fin.last n) := by
  have ha : a < 2 ^ (n + 1) := hab.trans hb
  rw [← reflectedVertex_eq_dantzig_vertex ha, ← reflectedVertex_eq_dantzig_vertex hb]
  exact reflectedVertex_last_strictMono (by norm_num : (0 : ℚ) < 1 / 10) tenth_lt_half n
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab

end Chvatal

/-- Chvátal's linear-program optimum transports to the normalized feasible region. -/
theorem isGreatest_normalized (n : ℕ) :
    IsGreatest ((fun y : Fin (n + 1) → ℚ => y (Fin.last n)) '' feasibleSet (1 / 10) (n + 1)) 1 := by
  have hs : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have H := isGreatest_kleeMinty (K := ℚ) n
  refine ⟨⟨Chvatal.vertex (n + 1) (2 ^ (n + 1) - 1),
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

/-- **Klee–Minty normalized worst case.** From the slack dictionary in any dimension,
Dantzig's largest positive reduced-cost rule and the minimum-ratio test visit every geometric
vertex of the normalized cube exactly once, through `2 ^ n - 1` edge pivots. In positive
dimension the terminal point maximizes the last coordinate, with value one. -/
theorem normalized_dantzig_worst_case (n : ℕ) : NormalizedWorstCase n where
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
      (P := fun {m} j => ∀ {y : Fin m → ℚ}, Feasible (1 / 10) y → y j = 0 → y = 0)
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
  pivot_edge {k} hk := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    exact Chvatal.dantzigStep_edge hk
  pivot_gradient {k} hk {r s} hs i hi := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    cases n with
    | zero => exact i.elim0
    | succ n =>
      obtain rfl : i = Fin.last n := Fin.ext (by simpa using hi)
      exact Chvatal.dantzigStep_maximizes_nonbasic_gradient hk hs
  optimal i hi := use_last_coordinate
    (P := fun {m} j => IsGreatest ((fun y : Fin m → ℚ => y j) '' feasibleSet (1 / 10) m) 1)
    isGreatest_normalized i hi
  terminal i hi := by
    rw [normalizedVisit_eq_vertex (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)]
    exact use_last_coordinate (P := fun {m} j => Chvatal.vertex m (2 ^ m - 1) j = 1)
      Chvatal.vertex_terminal_last i hi
  unique_optimum i hi y hy := by
    rw [normalizedVisit_eq_vertex (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)]
    exact use_last_coordinate
      (P := fun {m} j => ∀ {y : Fin m → ℚ}, y ∈ feasibleSet (1 / 10) m →
        (y j = 1 ↔ y = Chvatal.vertex m (2 ^ m - 1))) (fun n _ hy => by
          rw [Chvatal.vertex_terminal_eq_lastUnit]
          exact last_eq_one_iff (by norm_num : (0 : ℚ) < 1 / 10) hy) i hi hy
  improving {a b} hab hb i hi := by
    rw [normalizedVisit_eq_vertex (hab.trans hb), normalizedVisit_eq_vertex hb]
    have h := use_last_coordinate
      (P := fun {n} i => b < 2 ^ n → Chvatal.vertex n a i < Chvatal.vertex n b i)
      (fun _ => Chvatal.vertex_last_lt_of_lt hab) i hi
    exact h hb

/-- The normalized Chvátal trajectory is a symmetric simplex path as in Klee
and Minty, §7, pp. 171–173. It visits every vertex once, strictly increasing
the last coordinate. At each vertex the next vertex uniquely maximizes its
nonbasic gradient, and the previous vertex uniquely maximizes the gradient
of the negated objective, with the same lifted facet variables. -/
theorem normalized_symmetric_simplex_path (n : ℕ) :
    let d := n + 1
    let path := fun k : Fin (2 ^ d) => normalizedVisit d k
    (∀ y, y ∈ (feasibleSet (1 / 10) d).extremePoints ℚ ↔ ∃! k, path k = y) ∧
      StrictMono (fun k => path k (Fin.last n)) ∧
      ∀ k < 2 ^ d - 1,
        StrictGradientStep (Chvatal.vertexDictionary d k) (Fin.last n) 1
          (normalizedVisit d (k + 1)) ∧
        StrictGradientStep (Chvatal.vertexDictionary d (k + 1)) (Fin.last n) (-1)
          (normalizedVisit d k) := by
  have hw := normalized_dantzig_worst_case (n + 1)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [hw.extreme_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk, fun j hj => hw.distinct (hj.trans hk.symm)⟩,
      fun ⟨k, hk, _⟩ => ⟨k, hk⟩⟩
  · intro a b hab
    exact hw.improving hab b.isLt (Fin.last n) rfl
  · intro k hk
    rw [normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ (n + 1)),
      normalizedVisit_eq_vertex (by omega : k < 2 ^ (n + 1))]
    exact ⟨Chvatal.dantzigStep_strictGradientStep hk, Chvatal.reverse_strictGradientStep hk⟩

end UWCommons.KleeMinty
