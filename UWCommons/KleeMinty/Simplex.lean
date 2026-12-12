module

public import Mathlib.Basic.Real.Basic
public import UWCommons.KleeMinty.DictionaryBasis
public import UWCommons.KleeMinty.DictionaryFacets
public import UWCommons.KleeMinty.GeometricSimplex
public import UWCommons.KleeMinty.Pivot
public import UWCommons.KleeMinty.Polytope
public import UWCommons.KleeMinty.ReflectedPath
-- The variable and Gray-bit encodings are unfolded in the translation lemmas.
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Klee–Minty worst case in normalized coordinates

The normalized instance gives the exponential pivot count of Klee and Minty,
*How Good Is the Simplex Algorithm?*, *Inequalities III* (1972), pp. 159–175
([proceedings scan][KleeMinty]), using the program attributed to Chvátal's
*Linear Programming*, Chapter 4, in Samuel Schlesinger's Cslib Frontier
development. The completion record gives inherited proceedings locators.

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
unnormalized optimum. The linear equivalence and lifting lemmas transfer their
solutions and objective to the concrete normalized feasible region over an
ordered field.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set Matrix Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Chvatal

open DeformedCube

namespace Chvatal

/-- The normalized basic point of the dictionary with index `N`. -/
@[expose] def vertex (n N : ℕ) : Fin n → K := dictionaryPoint (vertexDictionary (K := K) n N)

end Chvatal

/-- The normalized basic point returned by Frontier's slack-start Dantzig run
with the given pivot budget. After termination it is the terminal point. -/
@[expose] def normalizedVisit (n fuel : ℕ) : Fin n → K :=
  match (initialDictionary (K := K) n).dantzigRun fuel with
  | .optimal D | .unbounded D _ | .outOfFuel D => dictionaryPoint D

/-- The entire normalized trajectory is the projection of Frontier's actual
run. Budgets past termination still project to the terminal dictionary. -/
theorem normalizedVisit_eq_frontier_dictionary (n fuel : ℕ) :
    normalizedVisit (K := K) n fuel =
      dictionaryPoint (Cslib.Algorithms.Lean.Simplex.KleeMinty.dict n (min fuel (2 ^ n - 1))) := by
  unfold normalizedVisit
  rw [show (initialDictionary (K := K) n).dantzigRun fuel = _ from dantzigRun_kleeMinty n fuel]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (Nat.le_of_not_gt h)]

/-- An improving step with a unique gradient-maximizing neighbor in the lifted
dictionary units. The objective is `orientation` times coordinate `i`. -/
@[expose] def StrictGradientStep {n : ℕ} (D : Dictionary (Fin (n + n)) K)
    (i : Fin n) (orientation : K) (z : Fin n → K) : Prop :=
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

/-- At index `N`, the normalized path uses the Gray-code choices for `N`. -/
abbrev choices (n N : ℕ) : Fin n → Bool := reflectedChoices n N

theorem choices_eq_testBit_xor (i : Fin n) :
    choices n N i = (N.testBit i ^^ N.testBit ((i : ℕ) + 1)) := by
  rw [choices, reflectedChoices, PaperLib.Nat.testBit_grayCode]

private theorem choices_eq_flipped (i : Fin n) : choices n N i = flipped N i := by
  rw [choices_eq_testBit_xor, flipped]

private theorem endpointBasicVariable_eq_var (i : Fin n) (c : Bool) :
    endpointBasicVariable i c = var i c := by
  cases c <;> rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The Gray bit of a coordinate specifies which variable in its pair is basic. -/
theorem endpointBasicVariable_mem_basis_iff (_hN : N < 2 ^ n) (i : Fin n) (c : Bool) :
    endpointBasicVariable i c ∈ (vertexDictionary (K := K) n N).basis ↔ choices n N i = c := by
  rw [endpointBasicVariable_eq_var, mem_dict_basis, choices_eq_flipped, Basic, eq_comm]
  cases c
  · rw [var, ite_eq_right Bool.false_ne_true]
    simp only [pair, isX, Fin.append_right, id_eq]
  · rw [var, ite_eq_left rfl]
    simp only [pair, isX, Fin.append_left, id_eq]

/-- The actual basic solution satisfies the endpoint bound encoded by each Gray bit. -/
theorem vertex_eq_endpointPoint (hN : N < 2 ^ n) :
    vertex (K := K) n N = endpointPointOver (1 / 10 : K) (choices n N) := by
  have hD := equivalent_vertexDictionary (K := K) hN
  apply eq_endpointPoint_of_eq_bound
  intro i
  cases h : choices n N i
  · rw [ite_eq_right Bool.false_ne_true]
    apply dictionaryPoint_eq_lowerBound_of_notMem_basis hD
    rw [← endpointBasicVariable_true i, endpointBasicVariable_mem_basis_iff hN, h]
    exact Bool.false_ne_true
  · rw [ite_eq_left rfl]
    apply dictionaryPoint_eq_upperBound_of_notMem_basis hD
    rw [← endpointBasicVariable_false i, endpointBasicVariable_mem_basis_iff hN, h]
    exact Bool.false_ne_true.symm

theorem vertex_mem_extremePoints (hN : N < 2 ^ n) :
    vertex (K := K) n N ∈ (feasibleSet (1 / 10 : K) n).extremePoints K := by
  rw [vertex_eq_endpointPoint hN]
  exact (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mpr ⟨_, rfl⟩

/-- The preceding objective values strictly increase in the normalized units. -/
theorem vertex_last_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 2 ^ (n + 1)) :
    vertex (K := K) (n + 1) a (Fin.last n) < vertex (K := K) (n + 1) b (Fin.last n) := by
  have ha := hab.trans hb
  have h := objConst_dict_lt_of_lt (K := K) hab (by omega : b ≤ 2 ^ (n + 1) - 1)
  change (vertexDictionary (K := K) (n + 1) a).objConst < (vertexDictionary (K := K) (n + 1) b).objConst at h
  rw [objConst_eq_scale_mul_dictionaryPoint_last (equivalent_vertexDictionary ha),
    objConst_eq_scale_mul_dictionaryPoint_last (equivalent_vertexDictionary hb)] at h
  exact (mul_lt_mul_iff_of_pos_left (scale_pos n)).mp h

/-- The projected dictionary vertices are the Gray-code vertices in the same order. -/
theorem _root_.UWCommons.KleeMinty.reflectedVertex_eq_dantzig_vertex (hN : N < 2 ^ n) :
    reflectedVertex (1 / 10) n N = vertex (K := K) n N :=
  (vertex_eq_endpointPoint hN).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The nonbasic member of a pair uses the complement of its Gray bit. -/
theorem eq_nonbasic_endpointBasicVariable_of_notMem (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    u = endpointBasicVariable (variablePair u) (!choices n N (variablePair u)) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (endpointBasicVariableEquiv n).surjective u
  change endpointBasicVariable i c ∉ (vertexDictionary (K := K) n N).basis at hu
  change endpointBasicVariable i c = endpointBasicVariable (variablePair (endpointBasicVariable i c))
    (!choices n N (variablePair (endpointBasicVariable i c)))
  rw [variablePair_endpointBasicVariable]
  congr 1
  exact Bool.eq_not_iff.mpr (Ne.symm (mt (endpointBasicVariable_mem_basis_iff hN i c).mpr hu))

/-- At each indexed vertex, exactly the nonbasic dictionary variables vanish. -/
theorem liftDictionary_vertex_eq_zero_iff {u : Fin (n + n)} (hN : N < 2 ^ n) :
    liftDictionary (vertex (K := K) n N) u = 0 ↔ u ∉ (vertexDictionary (K := K) n N).basis := by
  rw [vertex_eq_endpointPoint hN]
  induction u using Fin.addCases with
  | left i =>
    rw [← endpointBasicVariable_true i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff hN]
  | right i =>
    rw [← endpointBasicVariable_false i, liftDictionary_var_endpointPoint_eq_zero_iff,
      endpointBasicVariable_mem_basis_iff hN]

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

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Any pivot between two visited dictionaries changes endpoint choices only
in the coordinate of the leaving variable. -/
theorem choices_eq_off_leaving_pair {M : ℕ} (hN : N < 2 ^ n) (hM : M < 2 ^ n)
    {r s : Fin (n + n)} (hp : (vertexDictionary (K := K) n N).pivot r s = vertexDictionary (K := K) n M)
    {i : Fin n} (hi : i ≠ variablePair r) : choices n N i = choices n M i := by
  let v := endpointBasicVariable i (choices n N i)
  have hv : v ∈ (vertexDictionary (K := K) n N).basis := (endpointBasicVariable_mem_basis_iff hN _ _).mpr rfl
  have hvr : v ≠ r := fun he =>
    hi ((variablePair_endpointBasicVariable _ _).symm.trans (congrArg variablePair he))
  have hm : v ∈ (vertexDictionary (K := K) n M).basis := hp ▸
    (vertexDictionary (K := K) n N).mem_pivot_basis.mpr (.inr ⟨hv, hvr⟩)
  exact ((endpointBasicVariable_mem_basis_iff hM _ _).mp hm).symm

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

/-- The leaving and entering variables lie in the pair of the lowest zero bit.
In the normalized geometry this is precisely the endpoint choice that flips. -/
theorem dantzigStep_at_first_zero_bit (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    (vertexDictionary (K := K) n N).dantzigStep =
      .pivot (endpointBasicVariable i (choices n N i)) (endpointBasicVariable i (!choices n N i)) ∧
      choices n (N + 1) = flipChoice (choices n N) i := by
  have hnotTop : N < 2 ^ n - 1 := by
    by_contra! h
    have he : N = 2 ^ n - 1 := by omega
    rw [he, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] at hi
    contradiction
  have hnext : N + 1 < 2 ^ n := by omega
  have hold : choices n (N + 1) i = !choices n N i := by
    simp only [choices_eq_testBit_xor, Nat.testBit_add_one_of_lowest hi hfirst,
      le_rfl, ite_true, ite_eq_right (Nat.not_succ_le_self _), hi]
    cases N.testBit ((i : ℕ) + 1) <;> rfl
  have hadj := adjacent_reflectedVertex_succ (tenth_nonneg (K := K)) tenth_lt_half hnotTop
  rw [reflectedVertex_eq_dantzig_vertex hN, reflectedVertex_eq_dantzig_vertex hnext,
    vertex_eq_endpointPoint hN, vertex_eq_endpointPoint hnext] at hadj
  obtain ⟨j, _, hsame⟩ := (adjacent_endpointPoint_iff tenth_nonneg tenth_lt_half _ _).mp hadj
  have hij : i = j := by
    by_contra hne
    exact Bool.not_ne_self _ (hold.symm.trans (hsame i hne).symm)
  subst j
  have hflip : choices n (N + 1) = flipChoice (choices n N) i := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · simpa only [flipChoice_same] using hold
    · simpa only [flipChoice_of_ne _ hj] using (hsame j hj).symm
  refine ⟨?_, hflip⟩
  rw [endpointBasicVariable_eq_var, endpointBasicVariable_eq_var, choices_eq_flipped,
    Dictionary.dantzigStep_eq_pivot_iff]
  exact ⟨dantzigEntering_dict hN hi hfirst, blandLeaving_dict hi⟩

/-- The selected dictionary ray traverses the geometric edge up to the ratio of its leaving
row. The ratio is strictly positive for every pivot on this trajectory. -/
theorem dantzigStep_sweeps_edge (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    0 < (vertexDictionary (K := K) n N).ratio s r ∧
      segment K (vertex (K := K) n N) (vertex (K := K) n (N + 1)) =
        dictionaryRayPoint (vertexDictionary (K := K) n N) s '' Icc 0 ((vertexDictionary (K := K) n N).ratio s r) := by
  obtain ⟨r', s', hstep', hp, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  obtain ⟨he, hl⟩ := (vertexDictionary (K := K) n N).dantzigStep_eq_pivot_iff.mp hstep
  have hs := ((vertexDictionary (K := K) n N).dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hr, hc, _, _⟩ := (vertexDictionary (K := K) n N).blandLeaving_eq_some_iff.mp hl
  have hfeas := feasible_dict (K := K) (n := n) N
  refine ⟨lt_of_le_of_ne ((vertexDictionary (K := K) n N).ratio_nonneg hfeas hr hc) ?_, ?_⟩
  · intro hzero
    have heq := dictionaryPoint_pivot hr hs hc.ne
    rw [hp, ← hzero, dictionaryRayPoint_zero] at heq
    exact hadj.1 heq.symm
  · have hsegment := segment_dictionaryPoint_dantzigPivot hfeas hstep
    rw [hp] at hsegment
    exact hsegment

/-- The first bound met along the pivot ray is attained in exactly one row.
Every other limiting basic variable remains positive at the next vertex. -/
theorem dantzigStep_strictly_minimizes_ratio (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hstep : (vertexDictionary (K := K) n N).dantzigStep = .pivot r s) :
    let D := vertexDictionary (K := K) n N
    ∀ u ∈ D.basis, u ≠ r → D.coeff u s < 0 → D.ratio s r < D.ratio s u := by
  let D := vertexDictionary (K := K) n N
  change ∀ u ∈ D.basis, u ≠ r → D.coeff u s < 0 → D.ratio s r < D.ratio s u
  obtain ⟨r', s', hstep', hp, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  obtain ⟨he, hl⟩ := D.dantzigStep_eq_pivot_iff.mp hstep
  have hs := (D.dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hr, hc, _, _⟩ := D.blandLeaving_eq_some_iff.mp hl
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

/-- The nonbasic variable that becomes positive on an edge specifies the
unique coordinate to flip at the starting vertex. -/
theorem adjacent_eq_flip_of_nonbasic_pos (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) {s : Fin (n + n)}
    (hs : s ∉ (vertexDictionary (K := K) n N).basis) (hpos : 0 < liftDictionary y s) :
    y = endpointPointOver (1 / 10 : K) (flipChoice (choices n N) (variablePair s)) := by
  obtain ⟨a, b, ha, rfl, i, hne, hsame⟩ :=
    (adjacent_iff_exists_choices tenth_nonneg tenth_lt_half).mp hy
  have ha' := endpointPoint_injective_of_lt_half tenth_nonneg tenth_lt_half n
    (ha.trans (vertex_eq_endpointPoint hN))
  subst a
  have hb : b (variablePair s) = !choices n N (variablePair s) := by
    by_contra h
    apply hpos.ne'
    rw [eq_nonbasic_endpointBasicVariable_of_notMem hN hs, liftDictionary_var_endpointPoint_eq_zero_iff]
    exact h
  have hi : variablePair s = i := by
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
theorem adjacent_vertex_dictionaryRay (hN : N < 2 ^ n) {y : Fin n → K}
    (hy : Adjacent (1 / 10) (vertex (K := K) n N) y) :
    ∃ s, s ∉ (vertexDictionary (K := K) n N).basis ∧ 0 < liftDictionary y s ∧
      y = dictionaryRayPoint (vertexDictionary (K := K) n N) s (liftDictionary y s) ∧
      ∀ u ∉ (vertexDictionary (K := K) n N).basis, u ≠ s → liftDictionary y u = 0 := by
  obtain ⟨a, b, ha, rfl, i, _, hsame⟩ :=
    (adjacent_iff_exists_choices tenth_nonneg tenth_lt_half).mp hy
  have hchoices : a = choices n N := endpointPoint_injective_of_lt_half tenth_nonneg tenth_lt_half n
    (ha.trans (vertex_eq_endpointPoint hN))
  rw [hchoices] at hsame
  let s := endpointBasicVariable i (!choices n N i)
  have hs : s ∉ (vertexDictionary (K := K) n N).basis := fun h =>
    Bool.not_ne_self _ ((endpointBasicVariable_mem_basis_iff hN _ _).mp h).symm
  have hD := equivalent_vertexDictionary (K := K) hN
  have hzero (u : Fin (n + n)) (hu : u ∉ (vertexDictionary (K := K) n N).basis) (hne : u ≠ s) :
      liftDictionary (endpointPointOver (1 / 10 : K) b) u = 0 := by
    have hji : variablePair u ≠ i := fun h => hne ((eq_nonbasic_endpointBasicVariable_of_notMem hN hu).trans (by rw [h]))
    rw [eq_nonbasic_endpointBasicVariable_of_notMem hN hu, liftDictionary_var_endpointPoint_eq_zero_iff, ← hsame _ hji]
    exact (Bool.not_ne_self _).symm
  have hyLine := eq_dictionaryRayPoint_of_other_nonbasic_zero hD hs _ hzero
  have hyFeas := (liftDictionary_mem_feasibleSet_iff hD _).mpr hy.mem_extremePoints.2.1
  have hnonneg := ((vertexDictionary (K := K) n N).mem_feasibleSet.mp hyFeas).2 s
  refine ⟨s, hs, lt_of_le_of_ne hnonneg ?_, hyLine, hzero⟩
  intro hz
  apply hy.1
  rw [hyLine, ← hz, dictionaryRayPoint_zero]
  rfl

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
  let y := endpointPointOver (1 / 10 : K) (flipChoice (choices n N) (variablePair u))
  have hy : Adjacent (1 / 10) (vertex (K := K) n N) y := by
    rw [vertex_eq_endpointPoint hN]
    exact adjacent_flipChoice tenth_nonneg tenth_lt_half _ _
  have hfeas := (liftDictionary_mem_feasibleSet_iff (equivalent_vertexDictionary (K := K) hN) y).mpr
    hy.mem_extremePoints.2.1
  have hnonneg := ((vertexDictionary (K := K) n N).mem_feasibleSet.mp hfeas).2 u
  have hne : liftDictionary y u ≠ 0 := by
    intro hz
    have hz' : liftDictionary y (endpointBasicVariable (variablePair u) (!choices n N (variablePair u))) = 0 := by
      rw [← eq_nonbasic_endpointBasicVariable_of_notMem hN hu]
      exact hz
    exact (liftDictionary_var_endpointPoint_eq_zero_iff _ _ _).mp hz' (flipChoice_same _ _)
  exact ⟨y, ⟨hy, lt_of_le_of_ne hnonneg hne.symm⟩, fun _ hy' =>
    adjacent_eq_flip_of_nonbasic_pos hN hy'.1 hu hy'.2⟩

/-- Each geometric gradient in dictionary units is the reduced cost, divided
by the positive scale used to normalize the last coordinate. -/
theorem nonbasicGradient_eq_scaled_objCoeff {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y =
      (vertexDictionary (K := K) (n + 1) N).objCoeff u / scale n := by
  obtain ⟨s, hs, _, hline, hzero⟩ := adjacent_vertex_dictionaryRay hN hy
  have he : u = s := by
    by_contra hne
    exact hpos.ne' (hzero u hu hne)
  subst s
  exact (congrArg (nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u) hline).trans
    (nonbasicGradient_dictionaryRayPoint (equivalent_vertexDictionary (K := K) hN) hs hpos.ne')

private theorem abs_liftDictionary_endpointPoint_flipChoice (a : Fin n → Bool) (i : Fin n) :
    |liftDictionary (endpointPointOver (1 / 10 : K) (flipChoice a i)) (endpointBasicVariable i (!a i))| =
      scale i * |endpointPointOver (1 / 10 : K) (flipChoice a i) i - endpointPointOver (1 / 10 : K) a i| := by
  let x := endpointPointOver (1 / 10 : K) a
  let y := endpointPointOver (1 / 10 : K) (flipChoice a i)
  change |liftDictionary y (endpointBasicVariable i (!a i))| = scale i * |y i - x i|
  have hx : x i = if a i then 1 - lowerBound (1 / 10) i x else lowerBound (1 / 10) i x :=
    endpointPoint_eq_bound a i
  cases h : a i
  · rw [Bool.not_false, endpointBasicVariable_true, liftDictionary_castAdd,
      lowerBound_endpointPoint_flipChoice, abs_mul, abs_of_pos (scale_pos (K := K) i), hx, h]
    rfl
  · rw [Bool.not_true, endpointBasicVariable_false, liftDictionary_natAdd,
      lowerBound_endpointPoint_flipChoice, abs_mul, abs_of_pos (scale_pos (K := K) i), hx, h]
    exact congrArg (scale i * ·) (abs_sub_comm _ _)

/-- The absolute last-coordinate gradient of every oriented edge, in the units
of its entering facet variable. The coordinate pair indexes the changed bound. -/
theorem abs_nonbasicGradient_eq_pow_div_scale {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) :
    |nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y| =
      10 ^ (n - (variablePair u : ℕ)) / scale n := by
  let i := variablePair u
  let a := choices (n + 1) N
  have hsource := vertex_eq_endpointPoint (K := K) hN
  have htarget := adjacent_eq_flip_of_nonbasic_pos hN hy hu hpos
  have hdenom := abs_liftDictionary_endpointPoint_flipChoice (K := K) a i
  rw [← eq_nonbasic_endpointBasicVariable_of_notMem hN hu, ← htarget, ← hsource, abs_of_pos hpos] at hdenom
  have hne : |y i - vertex (K := K) (n + 1) N i| ≠ 0 := by
    intro hzero
    rw [hdenom, hzero, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hnum : |y (Fin.last n) - vertex (K := K) (n + 1) N (Fin.last n)| =
      (1 / 10) ^ (n - (i : ℕ)) * |y i - vertex (K := K) (n + 1) N i| := by
    simpa only [htarget, hsource, Fin.val_last] using
      abs_sub_endpointPoint_flipChoice tenth_nonneg a i (Fin.last n) (Fin.le_last i)
  have hscale : scale n = scale i * ((10 : K) ^ (n - (i : ℕ))) ^ 2 := by
    calc
      (scale n : K) = scale i * 100 ^ (n - (i : ℕ)) := by
        rw [scale, scale, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change |(y (Fin.last n) - vertex (K := K) (n + 1) N (Fin.last n)) / liftDictionary y u| = _
  rw [abs_div, abs_of_pos hpos, hdenom, hnum, hscale, div_pow, one_pow]
  have hpow : (10 : K) ^ (n - (i : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  change (1 / (10 : K) ^ (n - (i : ℕ)) * |y i - vertex (K := K) (n + 1) N i|) /
    (scale i * |y i - vertex (K := K) (n + 1) N i|) =
    10 ^ (n - (i : ℕ)) / (scale i * (10 ^ (n - (i : ℕ))) ^ 2)
  field_simp [(scale_pos (K := K) i).ne']

/-- Reduced-cost magnitudes follow from the geometric slopes in dictionary units. -/
theorem abs_objCoeff_eq_pow (hN : N < 2 ^ n) {u : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) :
    |(vertexDictionary (K := K) n N).objCoeff u| = 10 ^ (n - 1 - (variablePair u : ℕ)) := by
  cases n with
  | zero => exact u.elim0
  | succ n =>
    obtain ⟨y, ⟨hy, hpos⟩, _⟩ := nonbasic_pos_at_unique_neighbor hN hu
    have h := abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos
    rw [nonbasicGradient_eq_scaled_objCoeff hN hy hu hpos, abs_div, abs_of_pos (scale_pos (K := K) n)] at h
    exact (div_left_inj₀ (scale_pos n).ne').mp h

/-- Distinct nonbasic variables have distinct absolute reduced costs. -/
theorem objCoeff_abs_injective_on_nonbasic (hN : N < 2 ^ n) {u v : Fin (n + n)}
    (hu : u ∉ (vertexDictionary (K := K) n N).basis) (hv : v ∉ (vertexDictionary (K := K) n N).basis)
    (h : |(vertexDictionary (K := K) n N).objCoeff u| = |(vertexDictionary (K := K) n N).objCoeff v|) : u = v := by
  rw [abs_objCoeff_eq_pow hN hu, abs_objCoeff_eq_pow hN hv] at h
  have he := (pow_right_inj₀ (by norm_num : (0 : K) < 10) (by norm_num)).mp h
  have hp : variablePair u = variablePair v := by
    apply Fin.ext
    have := (variablePair u).isLt
    have := (variablePair v).isLt
    omega
  rw [eq_nonbasic_endpointBasicVariable_of_notMem hN hu, eq_nonbasic_endpointBasicVariable_of_notMem hN hv, hp]

/-- Across an edge of the appended interval, the last-coordinate gradient
has magnitude one divided by the scale of its facet variable. -/
theorem abs_nonbasicGradient_eq_inv_scale_of_last {N : ℕ} (hN : N < 2 ^ (n + 1))
    {y : Fin (n + 1) → K} (hy : Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y)
    {u : Fin ((n + 1) + (n + 1))} (hu : u ∉ (vertexDictionary (K := K) (n + 1) N).basis)
    (hpos : 0 < liftDictionary y u) (hlast : variablePair u = Fin.last n) :
    |nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y| = 1 / scale n := by
  rw [abs_nonbasicGradient_eq_pow_div_scale hN hy hu hpos, hlast, Fin.val_last, Nat.sub_self, pow_zero]

/-- In Chvátal's units, every oriented edge changing only the appended choice has smaller absolute
gradient than `1 / 10` times that of every oriented edge in the prefix cube. -/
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

/-- The actual pivot maximizes Klee and Minty's nonbasic gradient among all
geometric neighbors, using the original dictionary variables as units. -/
theorem dantzigStep_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (K := K) (n + 1) N).dantzigStep = .pivot r s) :
    0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s ∧
      ∀ ⦃y⦄, Adjacent (1 / 10) (vertex (K := K) (n + 1) N) y →
        ∀ u ∉ (vertexDictionary (K := K) (n + 1) N).basis, 0 < liftDictionary y u →
          nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) u y ≤
            nonbasicGradient (vertexDictionary (K := K) (n + 1) N) (Fin.last n) s (vertex (K := K) (n + 1) (N + 1)) := by
  obtain ⟨r', s', hs', hp, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hs')
  obtain ⟨he, hl⟩ := (vertexDictionary (K := K) (n + 1) N).dantzigStep_eq_pivot_iff.mp hstep
  obtain ⟨hs, _, hmax, _⟩ := (vertexDictionary (K := K) (n + 1) N).dantzigEntering_eq_some_iff.mp he
  obtain ⟨hr, hc, _, _⟩ := (vertexDictionary (K := K) (n + 1) N).blandLeaving_eq_some_iff.mp hl
  have hD : (initialDictionary (K := K) (n + 1)).Equivalent (vertexDictionary (K := K) (n + 1) N) :=
    equivalent_vertexDictionary (by omega)
  have heq := dictionaryPoint_pivot hr hs hc.ne
  rw [hp] at heq
  have ht := (dantzigStep_sweeps_edge hN hstep).1
  have hpos : 0 < liftDictionary (vertex (K := K) (n + 1) (N + 1)) s := by
    change 0 < liftDictionary (dictionaryPoint (vertexDictionary (K := K) (n + 1) (N + 1))) s
    rw [heq, liftDictionary_dictionaryRayPoint hD hs]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      (vertexDictionary (K := K) (n + 1) N).basicSolution_of_notMem hs,
      (vertexDictionary (K := K) (n + 1) N).ray_self, mul_one, zero_add] using ht
  refine ⟨hpos, ?_⟩
  intro y hy v hv hvpos
  rw [nonbasicGradient_eq_scaled_objCoeff (by omega) hy hv hvpos,
    nonbasicGradient_eq_scaled_objCoeff (by omega) hadj hs hpos]
  exact (div_le_div_iff_of_pos_right (scale_pos n)).mpr (hmax v hv)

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
  obtain ⟨r', s', hstep', _, hadj⟩ := dantzigStep_edge (K := K) hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hstep')
  have he := ((vertexDictionary _ N).dantzigStep_eq_pivot_iff.mp hstep).1
  obtain ⟨hs, hcost, _, _⟩ := (vertexDictionary _ N).dantzigEntering_eq_some_iff.mp he
  obtain ⟨hpos, hmax⟩ := dantzigStep_maximizes_nonbasic_gradient hN hstep
  have hN' : N < 2 ^ (n + 1) := by omega
  refine ⟨hpos, ?_, ?_⟩
  · rw [nonbasicGradient_eq_scaled_objCoeff hN' hadj hs hpos]
    exact div_pos hcost (scale_pos n)
  intro y hy hne u hu hypos
  apply lt_of_le_of_ne (hmax hy u hu hypos)
  intro h
  rw [nonbasicGradient_eq_scaled_objCoeff hN' hy hu hypos,
    nonbasicGradient_eq_scaled_objCoeff hN' hadj hs hpos] at h
  have hc := (div_left_inj₀ (scale_pos n).ne').mp h
  have heq := objCoeff_abs_injective_on_nonbasic hN' hu hs (congrArg abs hc)
  subst u
  obtain ⟨z, _, hunique⟩ := nonbasic_pos_at_unique_neighbor hN' hs
  have hyz : y = z := hunique y ⟨hy, hypos⟩
  have hnext : vertex (K := K) (n + 1) (N + 1) = z := hunique _ ⟨hadj, hpos⟩
  exact hne (hyz.trans hnext.symm)

/-- The selected pivot is a strict geometric gradient step in the dictionary units. -/
theorem dantzigStep_strictGradientStep {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    StrictGradientStep (vertexDictionary (K := K) (n + 1) N) (Fin.last n) 1
      (vertex (K := K) (n + 1) (N + 1)) := by
  obtain ⟨r, s, hstep, _, hadj⟩ := dantzigStep_edge (K := K) hN
  have he := ((vertexDictionary _ N).dantzigStep_eq_pivot_iff.mp hstep).1
  have hs := ((vertexDictionary _ N).dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hpos, hgrad, hmax⟩ := dantzigStep_strictly_maximizes_nonbasic_gradient hN hstep
  refine ⟨fun _ => adjacent_vertex_unique_nonbasic_pos (by omega), s, hs, hadj, hpos, ?_, ?_⟩
  · simpa only [one_mul] using hgrad
  · intro y hy hne u hu hpositive
    simpa only [one_mul] using hmax hy hne u hu hpositive

/-- Reflecting the cube exchanges the lower and upper facet variables at the
last coordinate. The other facet variables keep their values and units. -/
private def reflectVariable (u : Fin ((n + 1) + (n + 1))) : Fin ((n + 1) + (n + 1)) :=
  Fin.addCases (fun i => if i = Fin.last n then Fin.natAdd (n + 1) i else Fin.castAdd (n + 1) i)
    (fun i => if i = Fin.last n then Fin.castAdd (n + 1) i else Fin.natAdd (n + 1) i) u

private theorem reflectVariable_reflectVariable (u : Fin ((n + 1) + (n + 1))) :
    reflectVariable (reflectVariable u) = u := by
  induction u using Fin.addCases <;> rename_i i <;> by_cases hi : i = Fin.last n <;>
    simp only [reflectVariable, Fin.addCases_left, Fin.addCases_right, hi, ite_true, ite_false]

private theorem liftDictionary_reflectLast (y : Fin (n + 1) → K)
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
    StrictGradientStep (vertexDictionary (K := K) (n + 1) (N + 1)) (Fin.last n) (-1) (vertex (K := K) (n + 1) N) := by
  let M := 2 ^ (n + 1) - 1 - (N + 1)
  have hM : M < 2 ^ (n + 1) - 1 := by dsimp [M]; omega
  have hforward (j : ℕ) (hj : j < 2 ^ (n + 1)) :
      vertex (K := K) (n + 1) (2 ^ (n + 1) - 1 - j) = reflectLast (vertex (K := K) (n + 1) j) := by
    rw [← reflectedVertex_eq_dantzig_vertex hj,
      ← reflectedVertex_eq_dantzig_vertex (by omega : 2 ^ (n + 1) - 1 - j < 2 ^ (n + 1))]
    exact reflectedVertex_reverse hj
  have hsrc := hforward (N + 1) (by omega)
  change vertex (K := K) (n + 1) M = _ at hsrc
  have hdest := hforward N (by omega)
  rw [show 2 ^ (n + 1) - 1 - N = M + 1 by dsimp [M]; omega] at hdest
  have hLift (y : Fin (n + 1) → K) (u : Fin ((n + 1) + (n + 1))) :
      liftDictionary y (reflectVariable u) = liftDictionary (reflectLast y) u := by
    rw [← liftDictionary_reflectLast (reflectLast y) u, reflectLast_involutive n]
  have hvar (u : Fin ((n + 1) + (n + 1))) :
      reflectVariable u ∉ (vertexDictionary (K := K) (n + 1) (N + 1)).basis ↔
        u ∉ (vertexDictionary (K := K) (n + 1) M).basis := by
    rw [← liftDictionary_vertex_eq_zero_iff (by omega : N + 1 < 2 ^ (n + 1)),
      ← liftDictionary_vertex_eq_zero_iff (by omega : M < 2 ^ (n + 1)), hsrc, hLift]
  have hgrad (y : Fin (n + 1) → K) (u : Fin ((n + 1) + (n + 1))) :
      nonbasicGradient (vertexDictionary (K := K) (n + 1) M) (Fin.last n) u (reflectLast y) =
        -nonbasicGradient (vertexDictionary (K := K) (n + 1) (N + 1)) (Fin.last n) (reflectVariable u) y := by
    unfold nonbasicGradient
    change (reflectLast y (Fin.last n) - vertex (K := K) (n + 1) M (Fin.last n)) / _ =
      -((y (Fin.last n) - vertex (K := K) (n + 1) (N + 1) (Fin.last n)) / _)
    rw [hsrc, reflectLast_last, reflectLast_last, ← hLift, ← neg_div]
    congr 1
    ring
  obtain ⟨-, s, hs, _, hpos, himproving, hmax⟩ := dantzigStep_strictGradientStep (K := K) hM
  obtain ⟨_, _, _, _, hadj⟩ := dantzigStep_edge (K := K) hN
  have hN' : N + 1 < 2 ^ (n + 1) := by omega
  refine ⟨fun _ => adjacent_vertex_unique_nonbasic_pos hN',
    reflectVariable s, (hvar s).mpr hs, hadj.symm, ?_, ?_, ?_⟩
  · rw [hLift, ← hdest]
    exact hpos
  · rw [one_mul, hdest, hgrad] at himproving
    simpa only [neg_one_mul] using himproving
  intro y hy hne u hu hypos
  have hy' : Adjacent (1 / 10) (vertex (K := K) (n + 1) M) (reflectLast y) :=
    hsrc ▸ Adjacent.reflectLast tenth_nonneg tenth_lt_half hy
  have hne' : reflectLast y ≠ vertex (K := K) (n + 1) (M + 1) := by
    rw [hdest]
    exact fun h => hne ((reflectLast_involutive n).injective h)
  have hu' : reflectVariable u ∉ (vertexDictionary (K := K) (n + 1) M).basis :=
    (hvar _).mp (by simpa only [reflectVariable_reflectVariable] using hu)
  have hypos' : 0 < liftDictionary (reflectLast y) (reflectVariable u) := by
    rw [liftDictionary_reflectLast]
    exact hypos
  have h := hmax hy' hne' (reflectVariable u) hu' hypos'
  rw [one_mul, one_mul, hdest, hgrad, hgrad, reflectVariable_reflectVariable] at h
  simpa only [neg_one_mul] using h

/-- The terminal dictionary projects to the unique maximizer over the whole normalized cube. -/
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
  pivot_edge {k} hk := by
    rw [normalizedVisit_eq_vertex (by omega : k < 2 ^ n),
      normalizedVisit_eq_vertex (by omega : k + 1 < 2 ^ n)]
    exact Chvatal.dantzigStep_edge hk
  pivot_ratio {k} hk {r s} hs :=
    ⟨(Chvatal.dantzigStep_sweeps_edge hk hs).1,
      Chvatal.dantzigStep_strictly_minimizes_ratio hk hs⟩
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

/-- The normalized Chvátal trajectory visits every vertex once, strictly increasing
the last coordinate. At each vertex the next vertex uniquely maximizes its
nonbasic gradient, and the previous vertex uniquely maximizes the gradient
of the negated objective, with the same lifted facet variables. -/
theorem normalized_symmetric_simplex_path (n : ℕ) :
    let d := n + 1
    let path := fun k : Fin (2 ^ d) => normalizedVisit (K := K) d k
    (∀ y, y ∈ (feasibleSet (1 / 10) d).extremePoints K ↔ ∃! k, path k = y) ∧
      StrictMono (fun k => path k (Fin.last n)) ∧
      ∀ k < 2 ^ d - 1,
        StrictGradientStep (Chvatal.vertexDictionary (K := K) d k) (Fin.last n) 1
          (normalizedVisit (K := K) d (k + 1)) ∧
        StrictGradientStep (Chvatal.vertexDictionary (K := K) d (k + 1)) (Fin.last n) (-1)
          (normalizedVisit (K := K) d k) := by
  have hw := normalized_dantzig_worst_case (K := K) (n + 1)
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

/-- The projection of Frontier's Dantzig run is a strict Hamiltonian simplex path.
The feasible region, affine objective and facet variables are those of the
normalized Chvátal cube. -/
theorem normalized_hamiltonian_simplex_path (n : ℕ) :
    HamiltonianSimplexPath (feasibleSet (1 / 10 : K) (n + 1))
      ((LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) (Fin.last n)).toAffineMap)
      dictionaryFacetVariable
      (fun i : Fin (2 ^ (n + 1) - 1 + 1) => normalizedVisit (K := K) (n + 1) i) := by
  let d := n + 1
  let length := 2 ^ d - 1
  let P := feasibleSet (1 / 10 : K) d
  let objective := (LinearMap.proj (R := K) (φ := fun _ : Fin d => K) (Fin.last n)).toAffineMap
  let facetVar (u : Fin (d + d)) := dictionaryFacetVariable (K := K) u
  let path (i : Fin (length + 1)) := normalizedVisit (K := K) d i
  have hsize : length + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
  have hw := normalized_dantzig_worst_case (K := K) d
  have hrange : range path = range (fun i : Fin (2 ^ d) => normalizedVisit (K := K) d i) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hsize i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hsize.symm i, rfl⟩
  have hvisits : range path = P.extremePoints K := by
    rw [hrange]
    ext x
    exact (hw.extreme_iff x).symm
  refine {
    vertices := fun i => hvisits ▸ mem_range_self i
    step := ?_
    full_dimensional := hw.full_dimensional
    polytope := hw.polytope.trans (congrArg (convexHull K) hrange.symm)
    facets := by simpa only [two_mul] using hw.facets
    simple := fun _ hx => hw.simple hx
    presentation := fun x => (forall_dictionaryFacetVariable_nonneg_iff x).symm
    facet_variables := ?_
    visits := hvisits
  }
  · intro i
    have hi : (i : ℕ) < 2 ^ d - 1 := i.isLt
    have h₀ : (i : ℕ) < 2 ^ d := by omega
    have h₁ : (i : ℕ) + 1 < 2 ^ d := by omega
    have hstep := Chvatal.dantzigStep_strictGradientStep (K := K) hi
    have hzero (u : Fin (d + d)) :
        liftDictionary (dictionaryPoint (vertexDictionary (K := K) d i)) u = 0 ↔
          u ∉ (vertexDictionary (K := K) d i).basis :=
      Chvatal.liftDictionary_vertex_eq_zero_iff (K := K) (u := u) h₀
    change IsStrictSimplexStep P objective facetVar (normalizedVisit (K := K) d (i : ℕ))
      (normalizedVisit (K := K) d ((i : ℕ) + 1))
    rw [normalizedVisit_eq_vertex h₀, normalizedVisit_eq_vertex h₁]
    simpa only [IsStrictSimplexStep, StrictGradientStep, facetVar, objective,
      dictionaryFacetVariable_apply, Chvatal.vertex, hzero, Adjacent, P, one_mul, nonbasicGradient,
      LinearMap.coe_toAffineMap, LinearMap.proj_apply, and_imp] using hstep
  · intro F
    simpa only [facetVar, dictionaryFacetVariable_apply, dictionaryFacet, P] using
      (isFacet_iff_existsUnique_dictionaryFacet (F := F))

/-- The normalized run attains the maximum possible length on its cube.
Any strict geometric simplex path on this cube, with any affine objective and
facet variables, is bounded by the same number of vertices minus one. -/
theorem isGreatest_normalized_simplex_path_length (n : ℕ) :
    let d := n + 1
    let P := feasibleSet (1 / 10 : K) d
    IsGreatest {k : ℕ | ∃ (objective : (Fin d → K) →ᵃ[K] K)
        (facetVar : Fin (d + d) → (Fin d → K) →ᵃ[K] K)
        (path : Fin (k + 1) → Fin d → K), GeometricSimplexPath P objective facetVar path}
      (2 ^ d - 1) := by
  dsimp only
  have hw := normalized_dantzig_worst_case (K := K) (n + 1)
  have hrange : (feasibleSet (1 / 10 : K) (n + 1)).extremePoints K =
      range (fun i : Fin (2 ^ (n + 1)) => normalizedVisit (K := K) (n + 1) i) :=
    Set.ext hw.extreme_iff
  have hfinite : ((feasibleSet (1 / 10 : K) (n + 1)).extremePoints K).Finite :=
    hrange.symm ▸ finite_range _
  refine ⟨⟨_, _, _, (normalized_hamiltonian_simplex_path (K := K) n).toGeometricSimplexPath⟩, ?_⟩
  rintro k ⟨_, _, _, hpath⟩
  have hlt := hpath.length_lt_ncard hfinite
  rw [hrange, ncard_range_of_injective hw.distinct, Nat.card_fin] at hlt
  omega

/-- For each positive dimension `d`, a simple real `d`-polytope with `d + d` facets
has a strict Hamiltonian simplex path of length `2 ^ d - 1`. The witness is the
normalized Chvátal cube with its lifted dictionary variables. -/
theorem real_simplex_path_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (facetVar : Fin (d + d) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (length : ℕ)
      (path : Fin (length + 1) → Fin d → ℝ),
      length = 2 ^ d - 1 ∧ HamiltonianSimplexPath P objective facetVar path := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨feasibleSet (1 / 10 : ℝ) (n + 1),
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)).toAffineMap,
    dictionaryFacetVariable, 2 ^ (n + 1) - 1, fun i => normalizedVisit (K := ℝ) (n + 1) i,
    rfl, normalized_hamiltonian_simplex_path n⟩

end UWCommons.KleeMinty
