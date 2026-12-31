module

public import UWCommons.KleeMinty.FrontierImplementation
import Mathlib.Tactic.Ring

/-!
# Adapter for the pinned Frontier Klee–Minty encoding

The pinned Frontier module intentionally keeps the bodies of its encoding
definitions unexposed. `FrontierImplementation` is the only module that
unfolds those bodies. This module exports equations and dictionary operations
with names stable for UW Commons clients. Geometry imports these names rather
than depending on Frontier's representation details.
-/

public section

open Cslib.Algorithms.Lean.Simplex Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

/-- The pinned Frontier Gray-bit definition in endpoint-choice coordinates. -/
theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := frontier_flipped_eq_impl N k

/-- The pinned Frontier variable pair in the ordinary sum indexing. -/
theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := frontier_var_eq_impl i b

/-- Frontier's variable-pair index is the normalized-coordinate index. -/
theorem frontier_pair_eq {n : ℕ} (u : Fin (n + n)) : pair u = variablePair u :=
  frontier_pair_eq_impl u

/-- Every Frontier bit sign has unit absolute value over an ordered field. -/
theorem frontier_bitSign_abs_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N k : ℕ) : |(bitSign N k : K)| = 1 :=
  frontier_bitSign_abs_eq_one_impl N k

/-- The reduced-cost factorization used by the normalized-coordinate adapter. -/
theorem frontier_cost_eq {K : Type*} [Field K] {n N p : ℕ} :
    cost (K := K) n N p = 10 ^ (n - 1 - p) * bitSign N p * bitSign N n := frontier_cost_eq_impl

/-! The following names are the stable dictionary boundary used by the
downstream geometric development. -/

@[expose] def frontierCoeff {ι K : Type*} (D : Dictionary ι K) (i s : ι) : K := D.coeff i s

@[expose] def frontierRatio {ι K : Type*} [Field K] (D : Dictionary ι K) (s i : ι) : K :=
  D.ratio s i

@[expose] def frontierLeaving {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K] [LinearOrder K]
    (D : Dictionary ι K) (s : ι) : Option ι :=
  D.blandLeaving s

theorem frontier_slackDictionary_kleeMinty {K : Type*} [Field K] {n : ℕ} :
    slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) =
      (dict n 0 : Dictionary (Fin (n + n)) K) :=
  slackDictionary_kleeMinty

theorem frontier_dantzigStep_dict {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ r s, (dict n N : Dictionary (Fin (n + n)) K).dantzigStep = .pivot r s ∧
      (dict n N : Dictionary (Fin (n + n)) K).pivot r s = dict n (N + 1) :=
  dantzigStep_dict hN

theorem frontier_feasible_dict {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n N : ℕ} :
    (dict n N : Dictionary (Fin (n + n)) K).Feasible :=
  feasible_dict N

theorem frontier_dantzigStep_eq_pivot_spec {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {r s : ι} (hD : D.Feasible) (h : D.dantzigStep = .pivot r s) :
    D.Equivalent (D.pivot r s) ∧ (D.pivot r s).Feasible ∧
      D.objConst ≤ (D.pivot r s).objConst :=
  D.dantzigStep_eq_pivot_spec hD h

theorem frontier_blandLeaving_eq_some_iff {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι} :
    frontierLeaving D s = some r ↔
      r ∈ D.basis ∧ frontierCoeff D r s < 0 ∧
        (∀ i ∈ D.basis, frontierCoeff D i s < 0 → frontierRatio D s r ≤ frontierRatio D s i) ∧
          ∀ i ∈ D.basis, frontierCoeff D i s < 0 → frontierRatio D s i = frontierRatio D s r → r ≤ i := by
  simpa only [frontierLeaving, frontierCoeff, frontierRatio] using D.blandLeaving_eq_some_iff

theorem frontier_ratio_eq {ι K : Type*} [Field K] (D : Dictionary ι K) (s i : ι) :
    frontierRatio D s i = D.rhs i / -frontierCoeff D i s := by
  rw [frontierRatio, frontierCoeff, Dictionary.ratio]

/-! The remaining declarations form the stable dictionary boundary.  They are
deliberately phrased in terms of the adapter names above, so downstream
geometry never has to unfold a Frontier dictionary operation. -/

noncomputable section

local instance frontierDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

theorem frontier_basicSolution_of_mem {ι K : Type*} [Field K] (D : Dictionary ι K)
    {i : ι} (hi : i ∈ D.basis) : D.basicSolution i = D.rhs i := by
  exact D.basicSolution_of_mem hi

theorem frontier_basicSolution_of_notMem {ι K : Type*} [Field K] (D : Dictionary ι K)
    {i : ι} (hi : i ∉ D.basis) : D.basicSolution i = 0 := by
  exact D.basicSolution_of_notMem hi

theorem frontier_ray_self {ι K : Type*} [Field K] (D : Dictionary ι K) (s : ι) :
    D.ray s s = 1 := by
  exact D.ray_self s

theorem frontier_ray_of_mem {ι K : Type*} [Field K] (D : Dictionary ι K)
    {s i : ι} (hi : i ∈ D.basis) (hs : s ∉ D.basis) :
    D.ray s i = frontierCoeff D i s := by
  simpa only [frontierCoeff] using D.ray_of_mem hi hs

theorem frontier_ray_of_notMem {ι K : Type*} [Field K] (D : Dictionary ι K)
    {s i : ι} (hi : i ∉ D.basis) (his : i ≠ s) : D.ray s i = 0 := by
  exact D.ray_of_notMem hi his

theorem frontier_value_basicSolution {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.value D.basicSolution = D.objConst := by
  exact D.value_basicSolution

theorem frontier_value_add_smul_ray {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ D.basis) (x : ι → K) (t : K) :
    D.value (x + t • D.ray s) = D.value x + t * D.objCoeff s := by
  exact D.value_add_smul_ray hs x t

theorem frontier_isSolution_basicSolution {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.IsSolution D.basicSolution := by
  exact D.isSolution_basicSolution

theorem frontier_isSolution_add_smul_ray {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ D.basis) {x : ι → K}
    (hx : D.IsSolution x) (t : K) : D.IsSolution (x + t • D.ray s) := by
  exact D.isSolution_add_smul_ray hs hx t

theorem frontier_feasible_iff_nonneg_basicSolution {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) : D.Feasible ↔ 0 ≤ D.basicSolution := by
  exact D.feasible_iff_nonneg_basicSolution

theorem frontier_mem_feasibleSet {ι K : Type*} [Field K] [LinearOrder K] [Fintype ι]
    (D : Dictionary ι K) {x : ι → K} :
    x ∈ D.feasibleSet ↔ D.IsSolution x ∧ 0 ≤ x := by
  exact D.mem_feasibleSet

theorem frontier_ratio_nonneg {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Dictionary ι K) (hD : D.Feasible)
    {s r : ι} (hr : r ∈ D.basis) (hc : frontierCoeff D r s < 0) :
    0 ≤ frontierRatio D s r := by
  simpa only [frontierCoeff, frontierRatio] using D.ratio_nonneg hD hr hc

theorem frontier_equivalent_pivot {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : frontierCoeff D r s ≠ 0) : D.Equivalent (D.pivot r s) := by
  exact D.equivalent_pivot hr hs hc

theorem frontier_feasible_pivot {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Dictionary ι K) [Finite ι] (hD : D.Feasible)
    {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : frontierCoeff D r s < 0)
    (hmin : ∀ i ∈ D.basis, frontierCoeff D i s < 0 →
      frontierRatio D s r ≤ frontierRatio D s i) :
    (D.pivot r s).Feasible := by
  apply D.feasible_pivot hD hr hs hc
  intro i hi hneg
  simpa only [frontierCoeff, frontierRatio] using hmin i hi hneg

theorem frontier_basicSolution_pivot {ι K : Type*} [Field K] (D : Dictionary ι K)
    [Finite ι] {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : frontierCoeff D r s ≠ 0) :
    (D.pivot r s).basicSolution = D.basicSolution + frontierRatio D s r • D.ray s := by
  simpa only [frontierCoeff, frontierRatio] using D.basicSolution_pivot hr hs hc

theorem frontier_eq_basicSolution_of_isSolution {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {x : ι → K} (hx : D.IsSolution x)
    (hzero : ∀ j ∉ D.basis, x j = 0) : x = D.basicSolution := by
  exact D.eq_basicSolution_of_isSolution hx hzero

theorem frontier_dantzigStep_eq_pivot_iff {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {r s : ι} :
    D.dantzigStep = .pivot r s ↔ D.dantzigEntering = some s ∧ frontierLeaving D s = some r := by
  simpa only [frontierLeaving] using D.dantzigStep_eq_pivot_iff

theorem frontier_dantzigEntering_eq_some_iff {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s : ι} :
    D.dantzigEntering = some s ↔
      s ∉ D.basis ∧ 0 < D.objCoeff s ∧
        (∀ j ∉ D.basis, D.objCoeff j ≤ D.objCoeff s) ∧
          ∀ j ∉ D.basis, D.objCoeff j = D.objCoeff s → s ≤ j := by
  exact D.dantzigEntering_eq_some_iff

theorem frontier_isSolution_of_feasibleSet {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ D.feasibleSet) :
    D.IsSolution x := by
  exact (D.mem_feasibleSet.mp hx).1

theorem frontier_nonneg_of_feasibleSet {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ D.feasibleSet) :
    0 ≤ x := by
  exact (D.mem_feasibleSet.mp hx).2

theorem frontier_feasibleSet_of_isSolution_nonneg {ι K : Type*} [Field K]
    [LinearOrder K] [Fintype ι] (D : Dictionary ι K) {x : ι → K}
    (hx : D.IsSolution x) (hnonneg : 0 ≤ x) : x ∈ D.feasibleSet := by
  exact D.mem_feasibleSet.mpr ⟨hx, hnonneg⟩

theorem frontier_isSolution_of_basicSolution_add_smul_ray {ι K : Type*} [Field K]
    [Fintype ι] (D : Dictionary ι K) {s : ι} (hs : s ∉ D.basis)
    (t : K) : D.IsSolution (D.basicSolution + t • D.ray s) := by
  exact D.isSolution_add_smul_ray hs D.isSolution_basicSolution t

theorem frontier_basicSolution_mem_feasibleSet {ι K : Type*} [Field K]
    [LinearOrder K] [Fintype ι] (D : Dictionary ι K) (hD : D.Feasible) :
    D.basicSolution ∈ D.feasibleSet := by
  exact D.mem_feasibleSet.mpr ⟨D.isSolution_basicSolution,
    (frontier_feasible_iff_nonneg_basicSolution D).mp hD⟩

theorem frontier_blandLeaving_iff {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι} :
    frontierLeaving D s = some r ↔
      r ∈ D.basis ∧ frontierCoeff D r s < 0 ∧
        (∀ i ∈ D.basis, frontierCoeff D i s < 0 →
          frontierRatio D s r ≤ frontierRatio D s i) ∧
          ∀ i ∈ D.basis, frontierCoeff D i s < 0 →
            frontierRatio D s i = frontierRatio D s r → r ≤ i := by
  exact frontier_blandLeaving_eq_some_iff D

theorem frontier_pivot_basicSolution_coordinate {ι K : Type*} [Field K]
    (D : Dictionary ι K) [Finite ι] {r s i : ι} (hr : r ∈ D.basis)
    (hs : s ∉ D.basis) (hc : frontierCoeff D r s ≠ 0) :
    (D.pivot r s).basicSolution i =
      D.basicSolution i + frontierRatio D s r * D.ray s i := by
  have h := frontier_basicSolution_pivot D hr hs hc
  exact congrFun h i

theorem frontier_pivot_value {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : frontierCoeff D r s ≠ 0) :
    D.value (D.pivot r s).basicSolution =
      D.value (D.basicSolution + frontierRatio D s r • D.ray s) := by
  rw [frontier_basicSolution_pivot D hr hs hc]

theorem frontier_objCoeff_pivot_gradient {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ D.basis) (x : ι → K) (t : K) :
    D.value (x + t • D.ray s) - D.value x = t * D.objCoeff s := by
  rw [frontier_value_add_smul_ray D hs x t]
  ring

theorem frontier_ratio_eq_rhs_div_coeff {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (_hc : frontierCoeff D i s ≠ 0) :
    frontierRatio D s i = D.rhs i / -frontierCoeff D i s := by
  exact frontier_ratio_eq D s i

theorem frontier_ratio_positive {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Dictionary ι K) (_hD : D.Feasible)
    {s r : ι} (_hr : r ∈ D.basis) (hc : frontierCoeff D r s < 0)
    (hrhs : 0 < D.rhs r) : 0 < frontierRatio D s r := by
  rw [frontier_ratio_eq]
  exact div_pos hrhs (neg_pos.mpr hc)

theorem frontier_coeff_nonzero_of_neg {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) {r s : ι}
    (_hc : frontierCoeff D r s < 0) : frontierCoeff D r s ≠ 0 := by
  exact ne_of_lt _hc

theorem frontier_coeff_nonpos_of_ratio_nonneg {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) {r s : ι}
    (hc : frontierCoeff D r s < 0) : frontierCoeff D r s ≤ 0 := hc.le

theorem frontier_basis_mem_or_ray_zero {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s i : ι) : i ∈ D.basis ∨ D.ray s i = 0 ∨ i = s := by
  by_cases hi : i ∈ D.basis
  · exact Or.inl hi
  · by_cases his : i = s
    · exact Or.inr (Or.inr his)
    · exact Or.inr (Or.inl (frontier_ray_of_notMem D hi his))

/-! Indexed Klee--Minty equations are also exported here.  The names in this
section are the only place where the pinned `dict` implementation appears in
the public development. -/

theorem frontier_mem_dict_basis {K : Type*} [Field K] {n N : ℕ}
    {v : Fin (n + n)} : v ∈ (dict n N : Dictionary (Fin (n + n)) K).basis ↔ Basic N v := by
  exact mem_dict_basis

theorem frontier_dict_coeff {K : Type*} [Field K] {n N : ℕ}
    {v u : Fin (n + n)} (hv : Basic N v) (hu : ¬Basic N u) :
    (dict n N : Dictionary (Fin (n + n)) K).coeff v u =
      rowCoeff N (pair v) (pair u) := by
  exact dict_coeff hv hu

theorem frontier_dict_objCoeff {K : Type*} [Field K] {n N : ℕ}
    {u : Fin (n + n)} (hu : ¬Basic N u) :
    (dict n N : Dictionary (Fin (n + n)) K).objCoeff u = cost n N (pair u) := by
  exact dict_objCoeff hu

theorem frontier_dict_dantzigEntering {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {N : ℕ} (hN : N < 2 ^ n)
    {j : Fin n} (hj : N.testBit ↑j = false)
    (hlow : ∀ l < ↑j, N.testBit l = true) :
    (dict n N : Dictionary (Fin (n + n)) K).dantzigEntering =
      some (var j !flipped N ↑j) := by
  exact dantzigEntering_dict hN hj hlow

theorem frontier_dict_blandLeaving {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {N : ℕ} {j : Fin n}
    (hj : N.testBit ↑j = false) :
    (dict n N : Dictionary (Fin (n + n)) K).blandLeaving (var j !flipped N ↑j) =
      some (var j (flipped N ↑j)) := by
  exact blandLeaving_dict hj

theorem frontier_dict_pivot {K : Type*} [Field K] {n N : ℕ} {j : Fin n}
    (hj : N.testBit ↑j = false) (hlow : ∀ l < ↑j, N.testBit l = true) :
    (dict n N : Dictionary (Fin (n + n)) K).pivot
        (var j (flipped N ↑j)) (var j !flipped N ↑j) =
      dict n (N + 1) := by
  exact pivot_dict hj hlow

theorem frontier_dict_feasible {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (N : ℕ) :
    (dict n N : Dictionary (Fin (n + n)) K).Feasible := by
  exact feasible_dict N

theorem frontier_dict_step {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ r s, (dict n N : Dictionary (Fin (n + n)) K).dantzigStep = .pivot r s ∧
      (dict n N : Dictionary (Fin (n + n)) K).pivot r s = dict n (N + 1) := by
  exact dantzigStep_dict hN

theorem frontier_slack_start {K : Type*} [Field K] {n : ℕ} :
    slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) =
      (dict n 0 : Dictionary (Fin (n + n)) K) := by
  exact slackDictionary_kleeMinty

theorem frontier_run {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n fuel : ℕ) :
    (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n)).dantzigRun fuel =
      if fuel < 2 ^ n - 1 then Outcome.outOfFuel (dict (K := K) n fuel)
      else Outcome.optimal (dict (K := K) n (2 ^ n - 1)) := by
  exact dantzigRun_kleeMinty n fuel

theorem frontier_optimal_value {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) :
    IsGreatest
      ((fun x => kleeMintyObj (K := K) (n + 1) ⬝ᵥ x) ''
        {x | 0 ≤ x ∧ (kleeMintyMatrix (n + 1)).mulVec x ≤ kleeMintyRhs (n + 1)})
      (100 ^ n) := by
  exact isGreatest_kleeMinty n

theorem frontier_dict_basis_characterization {K : Type*} [Field K] {n N : ℕ}
    (v : Fin (n + n)) :
    v ∈ (dict n N : Dictionary (Fin (n + n)) K).basis ↔ Basic N v := by
  exact frontier_mem_dict_basis

theorem frontier_dict_nonbasic_characterization {K : Type*} [Field K] {n N : ℕ}
    (v : Fin (n + n)) :
    v ∉ (dict n N : Dictionary (Fin (n + n)) K).basis ↔ ¬Basic N v := by
  rw [frontier_mem_dict_basis]

theorem frontier_dict_coeff_formula {K : Type*} [Field K] {n N : ℕ}
    {v u : Fin (n + n)} (hv : v ∈ (dict n N : Dictionary (Fin (n + n)) K).basis)
    (hu : u ∉ (dict n N : Dictionary (Fin (n + n)) K).basis) :
    (dict n N : Dictionary (Fin (n + n)) K).coeff v u =
      rowCoeff N (pair v) (pair u) := by
  apply frontier_dict_coeff
  · exact frontier_mem_dict_basis.mp hv
  · exact fun h => hu (frontier_mem_dict_basis.mpr h)

theorem frontier_dict_objCoeff_formula {K : Type*} [Field K] {n N : ℕ}
    {u : Fin (n + n)} (hu : u ∉ (dict n N : Dictionary (Fin (n + n)) K).basis) :
    (dict n N : Dictionary (Fin (n + n)) K).objCoeff u = cost n N (pair u) := by
  apply frontier_dict_objCoeff
  exact fun h => hu (frontier_mem_dict_basis.mpr h)

theorem frontier_dict_feasible_at_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) :
    (dict n 0 : Dictionary (Fin (n + n)) K).Feasible := by
  exact frontier_dict_feasible 0

theorem frontier_dict_zero_is_slack {K : Type*} [Field K] {n : ℕ} :
    (dict n 0 : Dictionary (Fin (n + n)) K) =
      slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) := by
  symm
  exact frontier_slack_start

/-! Stable projections.  Keeping these projections named makes it possible to
change the pinned dictionary representation without changing geometric code. -/

@[expose] def frontierBasis {ι K : Type*} (D : Dictionary ι K) : Finset ι := D.basis

@[expose] def frontierRhs {ι K : Type*} (D : Dictionary ι K) : ι → K := D.rhs

@[expose] def frontierCoefficient {ι K : Type*} (D : Dictionary ι K) : ι → ι → K := D.coeff

@[expose] def frontierObjectiveCoefficient {ι K : Type*} (D : Dictionary ι K) : ι → K := D.objCoeff

@[expose] def frontierObjectiveConstant {ι K : Type*} (D : Dictionary ι K) : K := D.objConst

@[expose] def frontierBasicSolution {ι K : Type*} [Field K] (D : Dictionary ι K) : ι → K :=
  D.basicSolution

@[expose] def frontierRay {ι K : Type*} [Field K] (D : Dictionary ι K) (s : ι) : ι → K :=
  D.ray s

@[expose] def frontierFeasibleSet {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) : Set (ι → K) := D.feasibleSet

@[expose] def frontierPivot {ι K : Type*} [Field K] (D : Dictionary ι K) (r s : ι) :
    Dictionary ι K := D.pivot r s

@[expose] def frontierDantzigStep {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) : Step ι := D.dantzigStep

@[expose] def frontierDantzigEntering {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) : Option ι := D.dantzigEntering

@[expose] def frontierBasisContains {ι K : Type*} (D : Dictionary ι K) (i : ι) : Prop :=
  i ∈ frontierBasis D

@[expose] def frontierNonbasic {ι K : Type*} (D : Dictionary ι K) (i : ι) : Prop :=
  i ∉ frontierBasis D

theorem frontierBasis_apply {ι K : Type*} (D : Dictionary ι K) : frontierBasis D = D.basis := rfl

theorem frontierRhs_apply {ι K : Type*} (D : Dictionary ι K) : frontierRhs D = D.rhs := rfl

theorem frontierCoefficient_apply {ι K : Type*} (D : Dictionary ι K) :
    frontierCoefficient D = D.coeff := rfl

theorem frontierObjectiveCoefficient_apply {ι K : Type*} (D : Dictionary ι K) :
    frontierObjectiveCoefficient D = D.objCoeff := rfl

theorem frontierObjectiveConstant_apply {ι K : Type*} (D : Dictionary ι K) :
    frontierObjectiveConstant D = D.objConst := rfl

theorem frontierBasicSolution_apply {ι K : Type*} [Field K] (D : Dictionary ι K) :
    frontierBasicSolution D = D.basicSolution := rfl

theorem frontierRay_apply {ι K : Type*} [Field K] (D : Dictionary ι K) (s : ι) :
    frontierRay D s = D.ray s := rfl

theorem frontierFeasibleSet_apply {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) : frontierFeasibleSet D = D.feasibleSet := rfl

theorem frontierPivot_apply {ι K : Type*} [Field K] (D : Dictionary ι K) (r s : ι) :
    frontierPivot D r s = D.pivot r s := rfl

theorem frontierDantzigStep_apply {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) : frontierDantzigStep D = D.dantzigStep := rfl

theorem frontierDantzigEntering_apply {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) :
    frontierDantzigEntering D = D.dantzigEntering := rfl

theorem frontierBasisContains_iff {ι K : Type*} (D : Dictionary ι K) (i : ι) :
    frontierBasisContains D i ↔ i ∈ D.basis := by
  rfl

theorem frontierNonbasic_iff {ι K : Type*} (D : Dictionary ι K) (i : ι) :
    frontierNonbasic D i ↔ i ∉ D.basis := by
  rfl

theorem frontierBasisContains_or_nonbasic {ι K : Type*} (D : Dictionary ι K) (i : ι) :
    frontierBasisContains D i ∨ frontierNonbasic D i := by
  exact em (i ∈ D.basis)

theorem frontierNonbasic_not_basis {ι K : Type*} (D : Dictionary ι K) (i : ι)
    (hi : frontierNonbasic D i) : ¬ frontierBasisContains D i := by
  exact hi

theorem frontierBasisContains_not_nonbasic {ι K : Type*} (D : Dictionary ι K) (i : ι)
    (hi : frontierBasisContains D i) : ¬ frontierNonbasic D i := by
  intro h
  exact h hi

theorem frontierBasicSolution_basis_eq_rhs {ι K : Type*} [Field K] (D : Dictionary ι K)
    {i : ι} (hi : frontierBasisContains D i) : frontierBasicSolution D i = frontierRhs D i := by
  exact frontier_basicSolution_of_mem D hi

theorem frontierBasicSolution_nonbasic_eq_zero {ι K : Type*} [Field K] (D : Dictionary ι K)
    {i : ι} (hi : frontierNonbasic D i) : frontierBasicSolution D i = 0 := by
  exact frontier_basicSolution_of_notMem D hi

theorem frontierCoefficient_apply_pointwise {ι K : Type*} (D : Dictionary ι K)
    (i s : ι) : frontierCoefficient D i s = D.coeff i s := rfl

theorem frontierObjectiveCoefficient_apply_pointwise {ι K : Type*} (D : Dictionary ι K)
    (i : ι) : frontierObjectiveCoefficient D i = D.objCoeff i := rfl

theorem frontierRhs_apply_pointwise {ι K : Type*} (D : Dictionary ι K) (i : ι) :
    frontierRhs D i = D.rhs i := rfl

theorem frontierBasisContains_mem {ι K : Type*} (D : Dictionary ι K) {i : ι}
    (hi : i ∈ D.basis) : frontierBasisContains D i := by
  exact hi

theorem frontierNonbasic_of_not_mem {ι K : Type*} (D : Dictionary ι K) {i : ι}
    (hi : i ∉ D.basis) : frontierNonbasic D i := by
  exact hi

theorem frontierNonbasic_iff_not_mem {ι K : Type*} (D : Dictionary ι K) {i : ι} :
    frontierNonbasic D i ↔ i ∉ D.basis := by
  rfl

theorem frontierBasisContains_iff_mem {ι K : Type*} (D : Dictionary ι K) {i : ι} :
    frontierBasisContains D i ↔ i ∈ D.basis := by
  rfl

theorem frontierRatio_apply_rhs {ι K : Type*} [Field K] (D : Dictionary ι K)
    (s i : ι) : frontierRatio D s i = D.rhs i / -D.coeff i s := by
  exact frontier_ratio_eq D s i

theorem frontierRatio_apply_coefficient {ι K : Type*} [Field K] (D : Dictionary ι K)
    (s i : ι) : frontierRatio D s i = D.rhs i / -(frontierCoefficient D i s) := by
  exact frontier_ratio_eq D s i

theorem frontierLeaving_apply {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) (s : ι) :
    frontierLeaving D s = D.blandLeaving s := rfl

theorem frontierDantzigEntering_positive {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s : ι}
    (h : D.dantzigEntering = some s) : 0 < D.objCoeff s := by
  exact (frontier_dantzigEntering_eq_some_iff D).mp h |>.2.1

theorem frontierDantzigEntering_nonbasic {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s : ι}
    (h : D.dantzigEntering = some s) : frontierNonbasic D s := by
  exact (frontier_dantzigEntering_eq_some_iff D).mp h |>.1

theorem frontierDantzigEntering_maximal {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s : ι}
    (h : D.dantzigEntering = some s) (j : ι) (hj : frontierNonbasic D j) :
    D.objCoeff j ≤ D.objCoeff s := by
  exact (frontier_dantzigEntering_eq_some_iff D).mp h |>.2.2.1 j hj

theorem frontierDantzigEntering_tie_break {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s : ι}
    (h : D.dantzigEntering = some s) (j : ι) (hj : frontierNonbasic D j)
    (heq : D.objCoeff j = D.objCoeff s) : s ≤ j := by
  exact (frontier_dantzigEntering_eq_some_iff D).mp h |>.2.2.2 j hj heq

theorem frontierLeaving_basis {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι}
    (h : frontierLeaving D s = some r) : r ∈ D.basis := by
  exact (frontier_blandLeaving_eq_some_iff D).mp h |>.1

theorem frontierLeaving_negative {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι}
    (h : frontierLeaving D s = some r) : frontierCoeff D r s < 0 := by
  exact (frontier_blandLeaving_eq_some_iff D).mp h |>.2.1

theorem frontierLeaving_ratio_min {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι}
    (h : frontierLeaving D s = some r) (i : ι) (hi : i ∈ D.basis)
    (hneg : frontierCoeff D i s < 0) : frontierRatio D s r ≤ frontierRatio D s i := by
  exact (frontier_blandLeaving_eq_some_iff D).mp h |>.2.2.1 i hi hneg

theorem frontierLeaving_tie_break {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r : ι}
    (h : frontierLeaving D s = some r) (i : ι) (hi : i ∈ D.basis)
    (hneg : frontierCoeff D i s < 0)
    (heq : frontierRatio D s i = frontierRatio D s r) : r ≤ i := by
  exact (frontier_blandLeaving_eq_some_iff D).mp h |>.2.2.2 i hi hneg heq

theorem frontierLeaving_unique_of_strict {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] (D : Dictionary ι K) {s r q : ι}
    (_h : frontierLeaving D s = some r) (hq : q ∈ D.basis)
    (hneg : frontierCoeff D q s < 0)
    (hstrict : frontierRatio D s r < frontierRatio D s q) : q ≠ r := by
  intro hqr
  subst q
  exact (lt_irrefl _ hstrict)

theorem frontier_dantzig_pivot_characterization {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} : D.dantzigStep = .pivot r s ↔
      D.dantzigEntering = some s ∧ frontierLeaving D s = some r := by
  exact frontier_dantzigStep_eq_pivot_iff D

theorem frontier_dantzig_pivot_entering {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (h : D.dantzigStep = .pivot r s) : D.dantzigEntering = some s := by
  exact (frontier_dantzig_pivot_characterization D).mp h |>.1

theorem frontier_dantzig_pivot_leaving {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (h : D.dantzigStep = .pivot r s) : frontierLeaving D s = some r := by
  exact (frontier_dantzig_pivot_characterization D).mp h |>.2

theorem frontier_dantzig_pivot_iff {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (he : D.dantzigEntering = some s)
    (hl : frontierLeaving D s = some r) : D.dantzigStep = .pivot r s := by
  exact (frontier_dantzig_pivot_characterization D).mpr ⟨he, hl⟩


theorem frontierRay_entering_eq_one {ι K : Type*} [Field K] (D : Dictionary ι K) (s : ι) :
    frontierRay D s s = 1 := by
  exact frontier_ray_self D s

theorem frontierRay_basic_eq_coefficient {ι K : Type*} [Field K] (D : Dictionary ι K)
    {s i : ι} (hi : frontierBasisContains D i) (hs : frontierNonbasic D s) :
    frontierRay D s i = frontierCoefficient D i s := by
  exact frontier_ray_of_mem D hi hs

theorem frontierRay_other_nonbasic_eq_zero {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (hi : frontierNonbasic D i) (his : i ≠ s) :
    frontierRay D s i = 0 := by
  exact frontier_ray_of_notMem D hi his

theorem frontierFeasibleSet_iff {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} :
    x ∈ frontierFeasibleSet D ↔ D.IsSolution x ∧ 0 ≤ x := by
  exact frontier_mem_feasibleSet D

theorem frontierFeasibleSet_mem_solution {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ frontierFeasibleSet D) :
    D.IsSolution x := by
  exact frontier_isSolution_of_feasibleSet D hx

theorem frontierFeasibleSet_mem_nonneg {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ frontierFeasibleSet D) :
    0 ≤ x := by
  exact frontier_nonneg_of_feasibleSet D hx

theorem frontierFeasibleSet_mk {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : D.IsSolution x)
    (hnonneg : 0 ≤ x) : x ∈ frontierFeasibleSet D := by
  exact frontier_feasibleSet_of_isSolution_nonneg D hx hnonneg

theorem frontierFeasible_basicSolution {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) (hD : D.Feasible) :
    frontierBasicSolution D ∈ frontierFeasibleSet D := by
  exact frontier_basicSolution_mem_feasibleSet D hD

theorem frontierFeasible_iff_basicSolution {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) :
    D.Feasible ↔ 0 ≤ frontierBasicSolution D := by
  exact frontier_feasible_iff_nonneg_basicSolution D

theorem frontierRay_solution_add {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : frontierNonbasic D s) {x : ι → K}
    (hx : D.IsSolution x) (t : K) :
    D.IsSolution (x + t • frontierRay D s) := by
  exact frontier_isSolution_add_smul_ray D hs hx t

theorem frontierValue_basic {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.value (frontierBasicSolution D) = frontierObjectiveConstant D := by
  exact frontier_value_basicSolution D

theorem frontierValue_ray_step {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : frontierNonbasic D s) (x : ι → K) (t : K) :
    D.value (x + t • frontierRay D s) = D.value x + t * frontierObjectiveCoefficient D s := by
  exact frontier_value_add_smul_ray D hs x t

theorem frontierRatio_nonnegative {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Dictionary ι K) (hD : D.Feasible)
    {s r : ι} (hr : frontierBasisContains D r)
    (hc : frontierCoefficient D r s < 0) : 0 ≤ frontierRatio D s r := by
  exact frontier_ratio_nonneg D hD hr hc

theorem frontierPivot_equivalent {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {r s : ι} (hr : frontierBasisContains D r)
    (hs : frontierNonbasic D s) (hc : frontierCoefficient D r s ≠ 0) :
    D.Equivalent (frontierPivot D r s) := by
  exact frontier_equivalent_pivot D hr hs hc

theorem frontierPivot_basicSolution {ι K : Type*} [Field K] [Finite ι]
    (D : Dictionary ι K) {r s : ι} (hr : frontierBasisContains D r)
    (hs : frontierNonbasic D s) (hc : frontierCoefficient D r s ≠ 0) :
    frontierBasicSolution (frontierPivot D r s) =
      frontierBasicSolution D + frontierRatio D s r • frontierRay D s := by
  exact frontier_basicSolution_pivot D hr hs hc

theorem frontier_basicSolution_coordinate_of_basis {ι K : Type*} [Field K]
    (D : Dictionary ι K) {i : ι} (hi : i ∈ frontierBasis D) :
    frontierBasicSolution D i = frontierRhs D i := by
  exact frontier_basicSolution_of_mem D hi

theorem frontier_basicSolution_coordinate_of_nonbasic {ι K : Type*} [Field K]
    (D : Dictionary ι K) {i : ι} (hi : i ∉ frontierBasis D) :
    frontierBasicSolution D i = 0 := by
  exact frontier_basicSolution_of_notMem D hi

theorem frontier_ray_coordinate_self {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s : ι) : frontierRay D s s = 1 := by
  exact frontier_ray_self D s

theorem frontier_ray_coordinate_basis {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (hi : i ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) : frontierRay D s i = frontierCoefficient D i s := by
  exact frontier_ray_of_mem D hi hs

theorem frontier_ray_coordinate_nonbasic {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (hi : i ∉ frontierBasis D) (his : i ≠ s) :
    frontierRay D s i = 0 := by
  exact frontier_ray_of_notMem D hi his

theorem frontier_ratio_formula {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s i : ι) :
    frontierRatio D s i = frontierRhs D i / -frontierCoefficient D i s := by
  exact frontier_ratio_eq D s i

theorem frontier_ratio_sign_of_negative_coefficient {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {s i : ι} (hc : frontierCoefficient D i s < 0) (hrhs : 0 ≤ frontierRhs D i) :
    0 ≤ frontierRatio D s i := by
  rw [frontier_ratio_eq]
  exact div_nonneg hrhs (neg_nonneg.mpr hc.le)

theorem frontier_nonbasic_ray_self {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s : ι} (_hs : s ∉ frontierBasis D) :
    frontierRay D s s = 1 := by
  exact frontier_ray_self D s

theorem frontier_nonbasic_ray_other_zero {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (_hs : s ∉ frontierBasis D)
    (hi : i ∉ frontierBasis D) (his : i ≠ s) : frontierRay D s i = 0 := by
  exact frontier_ray_of_notMem D hi his

theorem frontier_solution_basic {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.IsSolution (frontierBasicSolution D) := by
  exact frontier_isSolution_basicSolution D

theorem frontier_solution_ray_step {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ frontierBasis D)
    {x : ι → K} (hx : D.IsSolution x) (t : K) :
    D.IsSolution (x + t • frontierRay D s) := by
  exact frontier_isSolution_add_smul_ray D hs hx t

theorem frontier_value_basic_constant {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.value (frontierBasicSolution D) = frontierObjectiveConstant D := by
  exact frontier_value_basicSolution D

theorem frontier_value_ray_increment {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ frontierBasis D)
    (x : ι → K) (t : K) :
    D.value (x + t • frontierRay D s) - D.value x =
      t * frontierObjectiveCoefficient D s := by
  simp only [frontierRay, frontierObjectiveCoefficient]
  rw [frontier_value_add_smul_ray D hs x t]
  ring

theorem frontier_feasibleSet_basic {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) (hD : D.Feasible) :
    frontierBasicSolution D ∈ frontierFeasibleSet D := by
  exact frontier_basicSolution_mem_feasibleSet D hD

theorem frontier_feasibleSet_solution_nonneg {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} :
    x ∈ frontierFeasibleSet D ↔ D.IsSolution x ∧ 0 ≤ x := by
  exact frontier_mem_feasibleSet D

theorem frontier_feasibleSet_of_solution {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : D.IsSolution x)
    (hnonneg : 0 ≤ x) : x ∈ frontierFeasibleSet D := by
  exact frontier_feasibleSet_of_isSolution_nonneg D hx hnonneg

theorem frontier_feasible_nonnegative_basicSolution {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) (hD : D.Feasible) :
    0 ≤ frontierBasicSolution D := by
  exact (frontier_feasible_iff_nonneg_basicSolution D).mp hD

theorem frontier_feasible_iff_nonnegative {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) :
    D.Feasible ↔ 0 ≤ frontierBasicSolution D := by
  exact frontier_feasible_iff_nonneg_basicSolution D

theorem frontier_pivot_ray_formula {ι K : Type*} [Field K] [Finite ι]
    (D : Dictionary ι K) {r s : ι} (hr : r ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) (hc : frontierCoefficient D r s ≠ 0) :
    frontierBasicSolution (frontierPivot D r s) =
      frontierBasicSolution D + frontierRatio D s r • frontierRay D s := by
  exact frontier_basicSolution_pivot D hr hs hc

theorem frontier_pivot_equivalent_dictionary {ι K : Type*} [Field K]
    [Fintype ι] (D : Dictionary ι K) {r s : ι} (hr : r ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) (hc : frontierCoefficient D r s ≠ 0) :
    D.Equivalent (frontierPivot D r s) := by
  exact frontier_equivalent_pivot D hr hs hc

theorem frontier_dantzig_entering_leaving {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (h : D.dantzigStep = .pivot r s) :
    D.dantzigEntering = some s ∧ frontierLeaving D s = some r := by
  exact (frontier_dantzigStep_eq_pivot_iff D).mp h

theorem frontier_dantzig_step_from_entering_leaving {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (he : D.dantzigEntering = some s)
    (hl : frontierLeaving D s = some r) : D.dantzigStep = .pivot r s := by
  exact (frontier_dantzigStep_eq_pivot_iff D).mpr ⟨he, hl⟩

theorem frontier_dantzig_entering_or_optimal {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K) :
    D.dantzigEntering = none ∨ ∃ s, D.dantzigEntering = some s := by
  cases h : D.dantzigEntering with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨s, rfl⟩

theorem frontier_leaving_or_no_row {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K) (s : ι) :
    frontierLeaving D s = none ∨ ∃ r, frontierLeaving D s = some r := by
  cases h : frontierLeaving D s with
  | none => exact Or.inl rfl
  | some r => exact Or.inr ⟨r, rfl⟩

theorem frontier_ratio_nonnegative_of_leaving {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Dictionary ι K) (hD : D.Feasible) {s r : ι}
    (hr : r ∈ frontierBasis D) (hc : frontierCoefficient D r s < 0) :
    0 ≤ frontierRatio D s r := by
  exact frontier_ratio_nonneg D hD hr hc

theorem frontier_ratio_strict_of_positive_rhs {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {s r : ι} (hc : frontierCoefficient D r s < 0)
    (hrhs : 0 < frontierRhs D r) : 0 < frontierRatio D s r := by
  rw [frontier_ratio_eq]
  exact div_pos hrhs (neg_pos.mpr hc)

theorem frontier_basicSolution_eq_rhs {ι K : Type*} [Field K]
    (D : Dictionary ι K) {i : ι} (hi : i ∈ frontierBasis D) :
    frontierBasicSolution D i = frontierRhs D i := by
  exact frontierBasicSolution_basis_eq_rhs D hi

theorem frontier_basicSolution_eq_zero {ι K : Type*} [Field K]
    (D : Dictionary ι K) {i : ι} (hi : i ∉ frontierBasis D) :
    frontierBasicSolution D i = 0 := by
  exact frontierBasicSolution_nonbasic_eq_zero D hi

theorem frontier_ray_self_eq_one {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s : ι) : frontierRay D s s = 1 := by
  exact frontierRay_entering_eq_one D s

theorem frontier_ray_basis_eq_coeff {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (hi : i ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) : frontierRay D s i = frontierCoefficient D i s := by
  exact frontierRay_basic_eq_coefficient D hi hs

theorem frontier_ray_nonbasic_eq_zero {ι K : Type*} [Field K]
    (D : Dictionary ι K) {s i : ι} (hi : i ∉ frontierBasis D)
    (his : i ≠ s) : frontierRay D s i = 0 := by
  exact frontierRay_other_nonbasic_eq_zero D hi his

theorem frontier_feasibleSet_solution {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ frontierFeasibleSet D) :
    D.IsSolution x := by
  exact frontierFeasibleSet_mem_solution D hx

theorem frontier_feasibleSet_nonnegative {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : x ∈ frontierFeasibleSet D) :
    0 ≤ x := by
  exact frontierFeasibleSet_mem_nonneg D hx

theorem frontier_feasibleSet_intro {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) {x : ι → K} (hx : D.IsSolution x)
    (hnonneg : 0 ≤ x) : x ∈ frontierFeasibleSet D := by
  exact frontierFeasibleSet_mk D hx hnonneg

theorem frontier_feasible_basicSolution_mem {ι K : Type*} [Field K] [LinearOrder K]
    [Fintype ι] (D : Dictionary ι K) (hD : D.Feasible) :
    frontierBasicSolution D ∈ frontierFeasibleSet D := by
  exact frontierFeasible_basicSolution D hD

theorem frontier_value_at_basicSolution {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.value (frontierBasicSolution D) = frontierObjectiveConstant D := by
  exact frontierValue_basic D

theorem frontier_value_increment {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {s : ι} (hs : s ∉ frontierBasis D)
    (x : ι → K) (t : K) :
    D.value (x + t • frontierRay D s) =
      D.value x + t * frontierObjectiveCoefficient D s := by
  exact frontierValue_ray_step D hs x t

theorem frontier_ratio_nonnegative {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Dictionary ι K) (hD : D.Feasible)
    {s r : ι} (hr : r ∈ frontierBasis D)
    (hc : frontierCoefficient D r s < 0) : 0 ≤ frontierRatio D s r := by
  exact frontierRatio_nonnegative D hD hr hc

theorem frontier_pivot_is_equivalent {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) {r s : ι} (hr : r ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) (hc : frontierCoefficient D r s ≠ 0) :
    D.Equivalent (frontierPivot D r s) := by
  exact frontierPivot_equivalent D hr hs hc

theorem frontier_pivot_solution_formula {ι K : Type*} [Field K] [Finite ι]
    (D : Dictionary ι K) {r s : ι} (hr : r ∈ frontierBasis D)
    (hs : s ∉ frontierBasis D) (hc : frontierCoefficient D r s ≠ 0) :
    frontierBasicSolution (frontierPivot D r s) =
      frontierBasicSolution D + frontierRatio D s r • frontierRay D s := by
  exact frontierPivot_basicSolution D hr hs hc

theorem frontier_dantzig_entering_of_pivot {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (h : D.dantzigStep = .pivot r s) : D.dantzigEntering = some s := by
  exact frontier_dantzig_pivot_entering D h

theorem frontier_dantzig_leaving_of_pivot {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (h : D.dantzigStep = .pivot r s) : frontierLeaving D s = some r := by
  exact frontier_dantzig_pivot_leaving D h

theorem frontier_dantzig_pivot_of_certificates {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {r s : ι} (he : D.dantzigEntering = some s)
    (hl : frontierLeaving D s = some r) : D.dantzigStep = .pivot r s := by
  exact frontier_dantzig_pivot_iff D he hl

theorem frontier_leaving_basis_member {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r : ι} (h : frontierLeaving D s = some r) : r ∈ frontierBasis D := by
  exact frontierLeaving_basis D h

theorem frontier_leaving_negative_coefficient {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r : ι} (h : frontierLeaving D s = some r) : frontierCoefficient D r s < 0 := by
  exact frontierLeaving_negative D h

theorem frontier_leaving_minimum_ratio {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r i : ι} (h : frontierLeaving D s = some r) (hi : i ∈ frontierBasis D)
    (hneg : frontierCoefficient D i s < 0) :
    frontierRatio D s r ≤ frontierRatio D s i := by
  exact frontierLeaving_ratio_min D h i hi hneg

theorem frontier_leaving_tie_order {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r i : ι} (h : frontierLeaving D s = some r) (hi : i ∈ frontierBasis D)
    (hneg : frontierCoefficient D i s < 0)
    (heq : frontierRatio D s i = frontierRatio D s r) : r ≤ i := by
  exact frontierLeaving_tie_break D h i hi hneg heq

theorem frontier_dantzig_entering_nonbasic_member {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s : ι} (h : D.dantzigEntering = some s) : s ∉ frontierBasis D := by
  exact frontierDantzigEntering_nonbasic D h

theorem frontier_dantzig_entering_positive_coefficient {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s : ι} (h : D.dantzigEntering = some s) : 0 < frontierObjectiveCoefficient D s := by
  exact frontierDantzigEntering_positive D h

theorem frontier_dantzig_entering_max_coefficient {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s j : ι} (h : D.dantzigEntering = some s) (hj : j ∉ frontierBasis D) :
    frontierObjectiveCoefficient D j ≤ frontierObjectiveCoefficient D s := by
  exact frontierDantzigEntering_maximal D h j hj

theorem frontier_dantzig_entering_tie_order {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s j : ι} (h : D.dantzigEntering = some s) (hj : j ∉ frontierBasis D)
    (heq : frontierObjectiveCoefficient D j = frontierObjectiveCoefficient D s) : s ≤ j := by
  exact frontierDantzigEntering_tie_break D h j hj heq

theorem frontier_pivot_ratio_formula {ι K : Type*} [Field K] (D : Dictionary ι K)
    {s i : ι} : frontierRatio D s i = frontierRhs D i / -frontierCoefficient D i s := by
  exact frontier_ratio_formula D s i

theorem frontier_pivot_ratio_strict_positive {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {s r : ι} (hc : frontierCoefficient D r s < 0)
    (hrhs : 0 < frontierRhs D r) : 0 < frontierRatio D s r := by
  exact frontier_ratio_strict_of_positive_rhs D hc hrhs

theorem frontier_pivot_ratio_nonnegative_coefficient {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {s r : ι} (hD : D.Feasible) (hr : r ∈ frontierBasis D)
    (hc : frontierCoefficient D r s < 0) : 0 ≤ frontierRatio D s r := by
  exact frontier_ratio_nonnegative D hD hr hc

theorem frontier_dictionary_projection_basis {ι K : Type*} (D : Dictionary ι K) :
    frontierBasis D = D.basis := by
  exact frontierBasis_apply D

theorem frontier_dictionary_projection_rhs {ι K : Type*} (D : Dictionary ι K) :
    frontierRhs D = D.rhs := by
  exact frontierRhs_apply D

theorem frontier_dictionary_projection_coeff {ι K : Type*} (D : Dictionary ι K) :
    frontierCoefficient D = D.coeff := by
  exact frontierCoefficient_apply D

theorem frontier_dictionary_projection_objCoeff {ι K : Type*} (D : Dictionary ι K) :
    frontierObjectiveCoefficient D = D.objCoeff := by
  exact frontierObjectiveCoefficient_apply D

theorem frontier_dictionary_projection_objConst {ι K : Type*} (D : Dictionary ι K) :
    frontierObjectiveConstant D = D.objConst := by
  exact frontierObjectiveConstant_apply D

theorem frontier_dictionary_projection_basicSolution {ι K : Type*} [Field K]
    (D : Dictionary ι K) : frontierBasicSolution D = D.basicSolution := by
  exact frontierBasicSolution_apply D

theorem frontier_dictionary_projection_ray {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s : ι) : frontierRay D s = D.ray s := by
  exact frontierRay_apply D s

theorem frontier_dictionary_projection_feasibleSet {ι K : Type*} [Field K]
    [LinearOrder K] [Fintype ι] (D : Dictionary ι K) :
    frontierFeasibleSet D = D.feasibleSet := by
  exact frontierFeasibleSet_apply D

theorem frontier_dictionary_projection_pivot {ι K : Type*} [Field K]
    (D : Dictionary ι K) (r s : ι) : frontierPivot D r s = D.pivot r s := by
  exact frontierPivot_apply D r s

theorem frontier_dictionary_projection_dantzigStep {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K) :
    frontierDantzigStep D = D.dantzigStep := by
  exact frontierDantzigStep_apply D

theorem frontier_dictionary_projection_dantzigEntering {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K) :
    frontierDantzigEntering D = D.dantzigEntering := by
  exact frontierDantzigEntering_apply D

theorem frontier_dictionary_projection_ratio {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s i : ι) : frontierRatio D s i = D.ratio s i := by
  rfl

theorem frontier_dictionary_projection_leaving {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K) (s : ι) :
    frontierLeaving D s = D.blandLeaving s := by
  rfl

theorem frontier_dictionary_projection_coefficient {ι K : Type*}
    (D : Dictionary ι K) (i s : ι) : frontierCoeff D i s = D.coeff i s := by
  rfl

theorem frontier_dictionary_projection_basisContains {ι K : Type*}
    (D : Dictionary ι K) (i : ι) : frontierBasisContains D i ↔ i ∈ D.basis := by
  rfl

theorem frontier_dictionary_projection_nonbasic {ι K : Type*}
    (D : Dictionary ι K) (i : ι) : frontierNonbasic D i ↔ i ∉ D.basis := by
  rfl

theorem frontier_dictionary_projection_ratio_formula {ι K : Type*} [Field K]
    (D : Dictionary ι K) (s i : ι) :
    frontierRatio D s i = D.rhs i / -D.coeff i s := by
  exact frontierRatio_apply_rhs D s i

theorem frontier_dictionary_projection_value_basic {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.value (frontierBasicSolution D) = frontierObjectiveConstant D := by
  exact frontierValue_basic D

theorem frontier_dictionary_projection_solution_basic {ι K : Type*} [Field K] [Fintype ι]
    (D : Dictionary ι K) : D.IsSolution (frontierBasicSolution D) := by
  exact frontier_solution_basic D

theorem frontier_dictionary_projection_feasible_iff {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) :
    D.Feasible ↔ 0 ≤ frontierBasicSolution D := by
  exact frontier_feasible_iff_nonnegative D

theorem frontier_dictionary_projection_basis_or_nonbasic {ι K : Type*}
    (D : Dictionary ι K) (i : ι) :
    frontierBasisContains D i ∨ frontierNonbasic D i := by
  exact frontierBasisContains_or_nonbasic D i

theorem frontier_dictionary_projection_ratio_nonnegative {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K) (hD : D.Feasible)
    {s r : ι} (hr : r ∈ frontierBasis D) (hc : frontierCoefficient D r s < 0) :
    0 ≤ frontierRatio D s r := by
  exact frontier_ratio_nonnegative D hD hr hc

theorem frontier_dictionary_projection_leaving_basis {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r : ι} (h : frontierLeaving D s = some r) : r ∈ frontierBasis D := by
  exact frontierLeaving_basis D h

theorem frontier_dictionary_projection_leaving_negative {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r : ι} (h : frontierLeaving D s = some r) : frontierCoefficient D r s < 0 := by
  exact frontierLeaving_negative D h

theorem frontier_dictionary_projection_entering_positive {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s : ι} (h : D.dantzigEntering = some s) : 0 < frontierObjectiveCoefficient D s := by
  exact frontierDantzigEntering_positive D h

theorem frontier_dictionary_projection_entering_nonbasic {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s : ι} (h : D.dantzigEntering = some s) : s ∉ frontierBasis D := by
  exact frontierDantzigEntering_nonbasic D h

theorem frontier_dictionary_projection_entering_maximal {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s j : ι} (h : D.dantzigEntering = some s) (hj : j ∉ frontierBasis D) :
    frontierObjectiveCoefficient D j ≤ frontierObjectiveCoefficient D s := by
  exact frontierDantzigEntering_maximal D h j hj

theorem frontier_dictionary_projection_leaving_minimal {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r i : ι} (h : frontierLeaving D s = some r) (hi : i ∈ frontierBasis D)
    (hneg : frontierCoefficient D i s < 0) :
    frontierRatio D s r ≤ frontierRatio D s i := by
  exact frontierLeaving_ratio_min D h i hi hneg

theorem frontier_dictionary_projection_leaving_tie_order {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r i : ι} (h : frontierLeaving D s = some r) (hi : i ∈ frontierBasis D)
    (hneg : frontierCoefficient D i s < 0)
    (heq : frontierRatio D s i = frontierRatio D s r) : r ≤ i := by
  exact frontierLeaving_tie_break D h i hi hneg heq

theorem frontier_dictionary_projection_leaving_ratio {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s r i : ι} (h : frontierLeaving D s = some r) (hi : i ∈ frontierBasis D)
    (hneg : frontierCoefficient D i s < 0) :
    frontierRatio D s r ≤ frontierRatio D s i := by
  exact frontierLeaving_ratio_min D h i hi hneg

theorem frontier_dictionary_projection_entering_tie {ι K : Type*} [Fintype ι]
    [LinearOrder ι] [Field K] [LinearOrder K] (D : Dictionary ι K)
    {s j : ι} (h : D.dantzigEntering = some s) (hj : j ∉ frontierBasis D)
    (heq : frontierObjectiveCoefficient D j = frontierObjectiveCoefficient D s) : s ≤ j := by
  exact frontierDantzigEntering_tie_break D h j hj heq

theorem frontier_dictionary_projection_ratio_sign {ι K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (D : Dictionary ι K)
    {s r : ι} (hc : frontierCoefficient D r s < 0)
    (hrhs : 0 < frontierRhs D r) : 0 < frontierRatio D s r := by
  exact frontier_ratio_strict_of_positive_rhs D hc hrhs

theorem frontier_dictionary_projection_coefficient_nonzero {ι K : Type*} [Field K]
    [LinearOrder K] (D : Dictionary ι K) {s r : ι}
    (hc : frontierCoefficient D r s < 0) : frontierCoefficient D r s ≠ 0 := by
  exact frontier_coeff_nonzero_of_neg D hc


end

end UWCommons.KleeMinty.Chvatal
