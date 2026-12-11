module

public import UWCommons.KleeMinty.Graph
public import UWCommons.KleeMinty.Objective
public import UWCommons.KleeMinty.Pivot
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Klee–Minty worst case in normalized coordinates

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970), published in *Inequalities III*
(1972), pp. 159–175 ([original proceedings scan][KleeMinty]). Section 4,
pp. 162–164, gives the successive intervals and increasing path. Section 7,
pp. 170–173, describes Dantzig's rule in terms of the gradient per unit of
the entering nonbasic variable. Section 8, p. 174, equation (36), states
the bound of `2 ^ n - 1` pivots for the cube instance.

In every dimension, starting from the all-slack dictionary, the largest
positive reduced-cost rule with the minimum-ratio test takes exactly
`2 ^ n - 1` pivots and reaches an optimum. The induced path in the normalized
cube at `ε = 1/10` visits each of its `2 ^ n` geometric vertices once and
traverses an edge at every pivot. In positive dimension its objective is the
last coordinate, which strictly increases along the path and ends at one.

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

open Cslib.Algorithms.Lean.Simplex.KleeMinty

/-- The indexed dictionaries supplied by Cslib Frontier, specialized to rational coefficients. -/
abbrev vertexDictionary (n N : ℕ) : Dictionary (Fin (n + n)) ℚ := dict n N

/-- The normalized basic point of the dictionary with index `N`. -/
def vertex (n N : ℕ) : Fin n → ℚ := dictionaryPoint (vertexDictionary n N)

/-- The endpoint choice encoded by the basis at index `N`. -/
@[expose] def choices (n N : ℕ) (i : Fin n) : Bool := flipped N i

end Chvatal

/-- Full normalized worst-case statement for the imported dictionary rule.
The finite visit indices include the initial and terminal vertices. -/
structure NormalizedWorstCase (n : ℕ) : Prop where
  run (fuel : ℕ) :
    (initialDictionary n).dantzigRun fuel =
      if fuel < 2 ^ n - 1 then .outOfFuel (Chvatal.vertexDictionary n fuel)
      else .optimal (Chvatal.vertexDictionary n (2 ^ n - 1))
  start : Chvatal.vertex n 0 = 0
  extreme_iff (y : Fin n → ℚ) :
    y ∈ (feasibleSet (1 / 10) n).extremePoints ℚ ↔
      ∃ i : Fin (2 ^ n), Chvatal.vertex n i = y
  distinct : Function.Injective (fun i : Fin (2 ^ n) => Chvatal.vertex n i)
  pivot_edge {k : ℕ} (hk : k < 2 ^ n - 1) :
    ∃ r s, (Chvatal.vertexDictionary n k).dantzigStep = .pivot r s ∧
      (Chvatal.vertexDictionary n k).pivot r s = Chvatal.vertexDictionary n (k + 1) ∧
      Adjacent (1 / 10) (Chvatal.vertex n k) (Chvatal.vertex n (k + 1))
  optimal (i : Fin n) (hi : i.val + 1 = n) :
    IsGreatest ((fun y : Fin n → ℚ => y i) '' feasibleSet (1 / 10) n) 1
  terminal (i : Fin n) (hi : i.val + 1 = n) :
    Chvatal.vertex n (2 ^ n - 1) i = 1
  improving {a b : ℕ} (hab : a < b) (hb : b < 2 ^ n)
      (i : Fin n) (hi : i.val + 1 = n) :
    Chvatal.vertex n a i < Chvatal.vertex n b i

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

@[simp] theorem castAdd_mem_basis_iff (i : Fin n) :
    Fin.castAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = true := by
  rw [mem_dict_basis, Basic, isX_castAdd, pair_castAdd, choices, eq_comm]

@[simp] theorem natAdd_mem_basis_iff (i : Fin n) :
    Fin.natAdd n i ∈ (vertexDictionary n N).basis ↔ choices n N i = false := by
  rw [mem_dict_basis, Basic, isX_natAdd, pair_natAdd, choices, eq_comm]

/-- The original basic variables encode the upper endpoints and determine the entire basis. -/
theorem basis_eq_of_choices_eq {M : ℕ} (h : choices n N = choices n M) :
    (vertexDictionary n N).basis = (vertexDictionary n M).basis := by
  ext v
  induction v using Fin.addCases with
  | left i => rw [castAdd_mem_basis_iff, castAdd_mem_basis_iff, h]
  | right i => rw [natAdd_mem_basis_iff, natAdd_mem_basis_iff, h]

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

theorem vertex_mem_extremePoints (hN : N < 2 ^ n) :
    vertex n N ∈ (feasibleSet (1 / 10) n).extremePoints ℚ :=
  (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mpr
    ⟨choices n N, (vertex_eq_endpointPoint hN).symm⟩

/-- The dictionary indices enumerate all lower and upper endpoint choices bijectively. -/
theorem choices_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (2 ^ n) => choices n i) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b h => Fin.ext (eq_of_dict_basis_eq a.isLt b.isLt (basis_eq_of_choices_eq h)), ?_⟩
  rw [Fintype.card_fin, Fintype.card_pi_const, Fintype.card_bool]

theorem vertex_injective (n : ℕ) : Function.Injective (fun i : Fin (2 ^ n) => vertex n i) := by
  intro a b h
  change vertex n a = vertex n b at h
  rw [vertex_eq_endpointPoint a.isLt, vertex_eq_endpointPoint b.isLt] at h
  exact (choices_bijective n).1 (endpointPoint_injective_of_lt_half tenth_nonneg tenth_lt_half n h)

/-- Every geometric vertex occurs in the normalized run. -/
theorem mem_extremePoints_iff_visit {y : Fin n → ℚ} :
    y ∈ (feasibleSet (1 / 10) n).extremePoints ℚ ↔
      ∃ i : Fin (2 ^ n), vertex n i = y := by
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := (mem_extremePoints_iff tenth_nonneg tenth_lt_half).mp hy
    obtain ⟨i, hi⟩ := (choices_bijective n).2 a
    exact ⟨i, (vertex_eq_endpointPoint i.isLt).trans (congrArg (endpointPoint (1 / 10)) hi)⟩
  · rintro ⟨i, rfl⟩
    exact vertex_mem_extremePoints i.isLt

@[simp] theorem vertex_zero (n : ℕ) : vertex n 0 = 0 := by
  have hs : (fun i : Fin n => (initialDictionary n).basicSolution (Fin.castAdd n i)) = 0 := by
    funext i
    apply (initialDictionary n).basicSolution_of_notMem
    exact castAdd_notMem_slackDictionary_basis _ _ _ _
  rw [vertex, vertexDictionary_zero]
  change projectDictionary n (initialDictionary n).basicSolution = 0
  rw [projectDictionary_apply, hs,
    ← normalization_apply, map_zero]

private theorem var_mem_basis_iff {M : ℕ} (i : Fin n) (c : Bool) :
    var i c ∈ (vertexDictionary n M).basis ↔ choices n M i = c := by
  cases c
  · simpa only [var, Bool.false_eq_true, ite_false] using (natAdd_mem_basis_iff (N := M) i)
  · simpa only [var, ite_true] using (castAdd_mem_basis_iff (N := M) i)

/-- Any pivot between two of the indexed dictionaries changes endpoint choices only in the
pair of the leaving variable. This uses the basis exchange, independent of the bit order. -/
theorem choices_eq_off_leaving_pair {M : ℕ} {r s : Fin (n + n)}
    (hp : (vertexDictionary n N).pivot r s = vertexDictionary n M)
    {i : Fin n} (hi : i ≠ pair r) : choices n N i = choices n M i := by
  by_contra h
  let v := var i (choices n N i)
  have hv : v ∈ (vertexDictionary n N).basis := (var_mem_basis_iff _ _).mpr rfl
  have hvr : v ≠ r := fun he => hi ((pair_var _ _).symm.trans (congrArg pair he))
  have hm : v ∈ (vertexDictionary n M).basis := hp ▸
    (vertexDictionary n N).mem_pivot_basis.mpr (.inr ⟨hv, hvr⟩)
  exact h ((var_mem_basis_iff _ _).mp hm).symm

/-- A selected pivot at a nonterminal dictionary moves along one geometric edge. -/
theorem adjacency_of_dantzigStep (hN : N < 2 ^ n - 1) {r s : Fin (n + n)}
    (hp : (vertexDictionary n N).pivot r s = vertexDictionary n (N + 1)) :
    Adjacent (1 / 10) (vertex n N) (vertex n (N + 1)) := by
  have hn : N < 2 ^ n := by omega
  have hsucc : N + 1 < 2 ^ n := by omega
  rw [vertex_eq_endpointPoint hn, vertex_eq_endpointPoint hsucc,
    adjacent_endpointPoint_iff tenth_nonneg tenth_lt_half]
  refine ⟨pair r, ?_, fun i hi => choices_eq_off_leaving_pair hp hi⟩
  intro h
  have heq : choices n N = choices n (N + 1) := by
    funext i
    obtain rfl | hi := eq_or_ne i (pair r)
    · exact h
    · exact choices_eq_off_leaving_pair hp hi
  exact (Nat.ne_of_lt (Nat.lt_succ_self N))
    (eq_of_dict_basis_eq hn hsucc (basis_eq_of_choices_eq heq))

/-- An actual step before the terminal dictionary is a pivot to the next geometric vertex. -/
theorem dantzigStep_edge (hN : N < 2 ^ n - 1) :
    ∃ r s, (vertexDictionary n N).dantzigStep = .pivot r s ∧
      (vertexDictionary n N).pivot r s = vertexDictionary n (N + 1) ∧
      Adjacent (1 / 10) (vertex n N) (vertex n (N + 1)) := by
  obtain ⟨r, s, hs, hp⟩ := dantzigStep_dict (K := ℚ) hN
  exact ⟨r, s, hs, hp, adjacency_of_dantzigStep hN hp⟩

/-- The leaving and entering variables lie in the pair of the lowest zero bit.
In the normalized geometry this is precisely the endpoint choice that flips. -/
theorem dantzigStep_at_first_zero_bit (hN : N < 2 ^ n) {i : Fin n}
    (hi : N.testBit i = false) (hfirst : ∀ j < (i : ℕ), N.testBit j = true) :
    (vertexDictionary n N).dantzigStep =
      .pivot (var i (choices n N i)) (var i (!choices n N i)) ∧
      choices n (N + 1) = flipChoice (choices n N) i := by
  constructor
  · rw [Dictionary.dantzigStep_eq_pivot_iff]
    exact ⟨dantzigEntering_dict hN hi hfirst, blandLeaving_dict hi⟩
  · funext j
    rw [choices, flipped_succ hi hfirst]
    obtain rfl | hj := eq_or_ne j i
    · rw [ite_eq_left rfl, flipChoice_same, choices]
    · rw [ite_eq_right (Fin.val_ne_of_ne hj), flipChoice_of_ne _ hj, choices]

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

/-- Each geometric neighbor lies on the line of its unique changed nonbasic variable, which is
positive at that neighbor. The other nonbasic variables stay at zero. -/
theorem adjacent_vertex_dictionaryRay (hN : N < 2 ^ n) {y : Fin n → ℚ}
    (hy : Adjacent (1 / 10) (vertex n N) y) :
    ∃ s ∉ (vertexDictionary n N).basis, 0 < liftDictionary y s ∧
      y = dictionaryRayPoint (vertexDictionary n N) s (liftDictionary y s) := by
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
    have hpair : pair u ≠ i := fun h => hne (eq_var_not_iff.mpr ⟨h, mem_dict_basis.not.mp hu⟩)
    induction u using Fin.addCases with
    | left j =>
      rw [pair_castAdd] at hpair
      have hb : b j = false := (hsame j hpair).symm.trans
        (Bool.eq_false_of_not_eq_true fun h => hu ((castAdd_mem_basis_iff j).mpr h))
      apply (liftDictionary_castAdd_eq_zero_iff _ _).mpr
      simpa only [hb, Bool.false_eq_true, ite_false] using endpointPoint_eq_bound b j
    | right j =>
      rw [pair_natAdd] at hpair
      have hb : b j = true := (hsame j hpair).symm.trans
        (Bool.eq_true_of_not_eq_false fun h => hu ((natAdd_mem_basis_iff j).mpr h))
      apply (liftDictionary_natAdd_eq_zero_iff _ _).mpr
      simpa only [hb, ↓reduceIte] using endpointPoint_eq_bound b j
  have hyLine := eq_dictionaryRayPoint_of_other_nonbasic_zero hD hs _ hzero
  have hyFeas := (liftDictionary_mem_feasibleSet_iff hD _).mpr hy.mem_extremePoints.2.1
  have hnonneg := ((vertexDictionary n N).mem_feasibleSet.mp hyFeas).2 s
  refine ⟨s, hs, lt_of_le_of_ne hnonneg ?_, hyLine⟩
  intro hz
  apply hy.1
  rw [hyLine, ← hz, dictionaryRayPoint_zero]
  rfl

/-- The actual pivot maximizes Klee and Minty's nonbasic gradient among all
geometric neighbors, using the original dictionary variables as units. -/
theorem dantzigStep_maximizes_nonbasic_gradient {N : ℕ} (hN : N < 2 ^ (n + 1) - 1)
    {r s : Fin ((n + 1) + (n + 1))}
    (hstep : (vertexDictionary (n + 1) N).dantzigStep = .pivot r s)
    {y : Fin (n + 1) → ℚ} (hy : Adjacent (1 / 10) (vertex (n + 1) N) y) :
    ∃ u ∉ (vertexDictionary (n + 1) N).basis, 0 < liftDictionary y u ∧
      nonbasicGradient (vertexDictionary (n + 1) N) u y ≤
        nonbasicGradient (vertexDictionary (n + 1) N) s (vertex (n + 1) (N + 1)) := by
  obtain ⟨r', s', hs', hp, _⟩ := dantzigStep_edge hN
  obtain ⟨rfl, rfl⟩ := Step.pivot.inj (hstep.symm.trans hs')
  obtain ⟨he, hl⟩ := (vertexDictionary (n + 1) N).dantzigStep_eq_pivot_iff.mp hstep
  obtain ⟨hs, _, hmax, _⟩ := (vertexDictionary (n + 1) N).dantzigEntering_eq_some_iff.mp he
  obtain ⟨hr, hc, _, _⟩ := (vertexDictionary (n + 1) N).blandLeaving_eq_some_iff.mp hl
  obtain ⟨u, hu, hpos, hline⟩ := adjacent_vertex_dictionaryRay (by omega) hy
  have hD : (initialDictionary (n + 1)).Equivalent (vertexDictionary (n + 1) N) :=
    equivalent_vertexDictionary (by omega)
  have heq := dictionaryPoint_pivot hr hs hc.ne
  rw [hp] at heq
  have ht := (dantzigStep_sweeps_edge hN hstep).1
  refine ⟨u, hu, hpos, ?_⟩
  rw [(congrArg (nonbasicGradient (vertexDictionary (n + 1) N) u) hline).trans
      (nonbasicGradient_dictionaryRayPoint hD hu hpos.ne')]
  change _ ≤ nonbasicGradient _ s (dictionaryPoint (vertexDictionary (n + 1) (N + 1)))
  rw [heq, nonbasicGradient_dictionaryRayPoint hD hs ht.ne']
  exact (div_le_div_iff_of_pos_right (scale_pos n)).mpr (hmax u hu)

/-- The normalized objective attains one at the final dictionary. -/
theorem vertex_terminal_last (n : ℕ) : vertex (n + 1) (2 ^ (n + 1) - 1) (Fin.last n) = 1 := by
  have hN : 2 ^ (n + 1) - 1 < 2 ^ (n + 1) := by
    have : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    omega
  have hv := objConst_eq_scale_mul_dictionaryPoint_last (equivalent_vertexDictionary hN)
  rw [objConst_dict_top] at hv
  apply mul_left_cancel₀ (scale_pos n).ne'
  rw [mul_one]
  exact hv.symm

/-- The terminal dictionary projects to the unique maximizer over the whole normalized cube. -/
theorem vertex_terminal_eq_lastUnit (n : ℕ) :
    vertex (n + 1) (2 ^ (n + 1) - 1) = lastUnit n := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hN : 2 ^ (n + 1) - 1 < 2 ^ (n + 1) := by omega
  exact (last_eq_one_iff (by norm_num : (0 : ℚ) < 1 / 10) (vertex_mem_extremePoints hN).1).mp
    (vertex_terminal_last n)

/-- The preceding objective values strictly increase in the normalized units. -/
theorem vertex_last_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 2 ^ (n + 1)) :
    vertex (n + 1) a (Fin.last n) < vertex (n + 1) b (Fin.last n) := by
  have ha : a < 2 ^ (n + 1) := hab.trans hb
  have h := objConst_dict_lt_of_lt (K := ℚ) hab (by omega : b ≤ 2 ^ (n + 1) - 1)
  rw [objConst_eq_scale_mul_dictionaryPoint_last (equivalent_vertexDictionary ha),
    objConst_eq_scale_mul_dictionaryPoint_last (equivalent_vertexDictionary hb)] at h
  exact lt_of_mul_lt_mul_left h (scale_pos n).le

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
  run := dantzigRun_kleeMinty n
  start := Chvatal.vertex_zero n
  extreme_iff _ := Chvatal.mem_extremePoints_iff_visit
  distinct := Chvatal.vertex_injective n
  pivot_edge := Chvatal.dantzigStep_edge
  optimal i hi := use_last_coordinate
    (P := fun {m} j => IsGreatest ((fun y : Fin m → ℚ => y j) '' feasibleSet (1 / 10) m) 1)
    isGreatest_normalized i hi
  terminal i hi := use_last_coordinate
    (P := fun {m} j => Chvatal.vertex m (2 ^ m - 1) j = 1) Chvatal.vertex_terminal_last i hi
  improving {a b} hab hb i hi := by
    have h := use_last_coordinate
      (P := fun {n} i => b < 2 ^ n → Chvatal.vertex n a i < Chvatal.vertex n b i)
      (fun _ => Chvatal.vertex_last_lt_of_lt hab) i hi
    exact h hb

private theorem exists_lt_pivot_count (C d : ℕ) :
    ∃ n > 0, C * (n + 1) ^ d < 2 ^ n - 1 := by
  let k := C + 2 * d + 5
  let n := 2 ^ (2 * k) - 1
  let m := 2 * k * (d + 1)
  have hk : 0 < k := by dsimp [k]; omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hpow : 0 < 2 ^ (2 * k) := Nat.two_pow_pos _
  have hn : n + 1 = 2 ^ (2 * k) := by dsimp [n]; omega
  have hC : C ≤ 2 ^ (2 * k) := (show C ≤ 2 * k by dsimp [k]; omega).trans Nat.lt_two_pow_self.le
  have hsq : k * k < 2 ^ (2 * k) := by
    have h := Nat.pow_lt_pow_left (n := 2) (Nat.lt_two_pow_self (n := k)) (by decide)
    simpa only [pow_two k, ← pow_mul, Nat.mul_comm k 2] using h
  have hmn : m + 1 ≤ n := by
    have hbound : m + 1 ≤ k * k := calc
      m + 1 ≤ m + k := Nat.add_le_add_left hk m
      _ = k * (2 * (d + 1) + 1) := by dsimp [m]; ring
      _ ≤ k * k := Nat.mul_le_mul_left k (by dsimp [k]; omega)
    dsimp [n]
    omega
  refine ⟨n, by omega, ?_⟩
  calc
    C * (n + 1) ^ d ≤ (2 ^ (2 * k)) ^ (d + 1) := by
      rw [hn, pow_succ']
      exact Nat.mul_le_mul_right _ hC
    _ = 2 ^ m := (pow_mul 2 (2 * k) (d + 1)).symm
    _ < 2 ^ (m + 1) - 1 := by
      have htwo := Nat.one_lt_two_pow hm.ne'
      rw [pow_succ']
      omega
    _ ≤ 2 ^ n - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hmn) _

/-- The two size parameters of the cube family grow linearly in the dimension.
Every polynomial fuel envelope fails on some positive-dimensional instance. -/
theorem polynomial_fuel_exhausted (C d : ℕ) :
    ∃ n > 0, ∀ f ≤ C * (n + 1) ^ d,
      (initialDictionary n).dantzigRun f = .outOfFuel (Chvatal.vertexDictionary n f) := by
  obtain ⟨n, hn, hC⟩ := exists_lt_pivot_count C d
  exact ⟨n, hn, fun f hf =>
    ((normalized_dantzig_worst_case n).run f).trans (ite_eq_left (hf.trans_lt hC))⟩

end UWCommons.KleeMinty
