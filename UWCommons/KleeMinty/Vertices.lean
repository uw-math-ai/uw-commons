module

public import Mathlib.Analysis.Convex.Extreme
public import UWCommons.KleeMinty.DeformedCube
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Vertices and edges of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970). The proceedings version appeared in
*Inequalities III* (1972), pp. 159–175. [Proceedings scan][KleeMinty].

This is UW Commons milestone **2. Vertices and edges** in `roadmaps/KleeMinty.md`.
The normalized rational model of the simplex lower-bound construction uses
`[0, 1]` for the first coordinate and `[ε * x, 1 - ε * x]` for each subsequent
coordinate, where `x` is its predecessor. Every vertex is obtained by making
one endpoint choice per coordinate (`mem_extremePoints_iff`). Two vertices span
a nondegenerate segment that is a face exactly when their choices differ at
one index (`adjacent_endpointPoint_iff`). The proofs apply for `0 ≤ ε < 1 / 2`,
including the undeformed cube and dimension zero.

The finite half-space presentation uses Tau Ceti's polyhedron API. The
coordinate recurrence determines a point from its tight endpoint bounds,
with one free coordinate along an edge.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set

/-- In a finite intersection of half-spaces, one can extrapolate a short distance from `x`
away from any point `y` satisfying all the equations active at `x`. -/
private theorem exists_mem_openSegment_of_activeSet_subset
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x y : E}
    (hx : x ∈ TauCeti.polyhedron f c) (hactive : TauCeti.activeSet f c x ⊆ TauCeti.activeSet f c y) :
    ∃ z ∈ TauCeti.polyhedron f c, x ∈ openSegment 𝕜 y z := by
  obtain ⟨t, ht, hstep⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (x - y)
  have hz := hstep t (abs_of_pos ht).le fun j hj => by
    rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp (hactive hj),
      sub_self, mul_zero]
  have hden : 0 < 1 + t := add_pos zero_lt_one ht
  have hsum : t / (1 + t) + 1 / (1 + t) = 1 := by
    rw [← add_div, add_comm t 1, div_self hden.ne']
  refine ⟨x + t • (x - y), hz, t / (1 + t), 1 / (1 + t), div_pos ht hden,
    div_pos zero_lt_one hden, hsum, ?_⟩
  rw [smul_add, smul_smul, mul_comm (1 / (1 + t)) t, mul_one_div, smul_sub]
  rw [← add_sub_assoc, add_comm ((t / (1 + t)) • y), sub_add_cancel,
    ← add_smul, add_comm (1 / (1 + t)), hsum, one_smul]

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- The vertices `x` and `y` are adjacent if their segment is a nondegenerate face of the cube.
A segment is convex, so Mathlib's open-segment face condition suffices. -/
@[expose] def Adjacent (ε : ℚ) (x y : Fin n → ℚ) : Prop :=
  x ≠ y ∧ IsExtreme ℚ (feasibleSet ε n) (segment ℚ x y)

private def lowerBound (ε : ℚ) : {n : ℕ} → Fin n → Module.Dual ℚ (Fin n → ℚ)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases 0 (fun j => ε • LinearMap.proj j.castSucc) i

private def normal (ε : ℚ) (j : Fin n × Bool) : Module.Dual ℚ (Fin n → ℚ) :=
  if j.2 then -lowerBound ε j.1 - LinearMap.proj j.1
  else LinearMap.proj j.1 - lowerBound ε j.1

private def threshold (j : Fin n × Bool) : ℚ := if j.2 then -1 else 0

private def slack (ε : ℚ) (x : Fin n → ℚ) (i : Fin n) (upper : Bool) : ℚ :=
  normal ε (i, upper) x - threshold (i, upper)

private theorem slack_eq (x : Fin n → ℚ) (i : Fin n) (upper : Bool) :
    slack ε x i upper =
      if upper then 1 - lowerBound ε i x - x i else x i - lowerBound ε i x := by
  cases upper <;> simp [slack, normal, threshold]
  ring

private theorem feasible_iff_bounds {x : Fin n → ℚ} :
    Feasible ε x ↔ ∀ i, x i ∈ Icc (lowerBound ε i x) (1 - lowerBound ε i x) := by
  cases n with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => feasible_zero ε x⟩
  | succ n =>
    simp only [Fin.forall_fin_succ, feasible_succ_iff, lowerBound, Fin.cases_zero, Fin.cases_succ,
      LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sub_zero,
      upperEndpoint, lowerEndpoint]

private theorem feasibleSet_eq_polyhedron :
    feasibleSet ε n = TauCeti.polyhedron (normal ε) threshold := by
  ext x
  rw [mem_feasibleSet, feasible_iff_bounds, TauCeti.mem_polyhedron, Prod.forall]
  have hb (i : Fin n) (c : Bool) :
      threshold (i, c) ≤ normal ε (i, c) x ↔ 0 ≤ slack ε x i c := sub_nonneg.symm
  simp only [hb, Bool.forall_bool, slack_eq, mem_Icc, Bool.false_eq_true, ite_false, ite_true,
    sub_nonneg]

private theorem active_iff {x : Fin n → ℚ} {j : Fin n × Bool} :
    j ∈ TauCeti.activeSet (normal ε) threshold x ↔ slack ε x j.1 j.2 = 0 :=
  TauCeti.mem_activeSet.trans sub_eq_zero.symm

private theorem slack_combo (x y : Fin n → ℚ) {a b : ℚ} (hab : a + b = 1)
    (i : Fin n) (c : Bool) :
    slack ε (a • x + b • y) i c = a * slack ε x i c + b * slack ε y i c := by
  simp only [slack, map_add, map_smul, smul_eq_mul]
  linear_combination threshold (i, c) * hab

/-- The feasibility inequalities are affine, so the deformed cube is convex. -/
theorem convex_feasibleSet (ε : ℚ) (n : ℕ) : Convex ℚ (feasibleSet ε n) := by
  rw [feasibleSet_eq_polyhedron]
  exact TauCeti.convex_polyhedron

private theorem slack_eq_zero_of_mem_openSegment {x y z : Fin n → ℚ}
    (hx : x ∈ feasibleSet ε n) (hy : y ∈ feasibleSet ε n) (hz : z ∈ openSegment ℚ x y)
    {i : Fin n} {c : Bool} (h : slack ε z i c = 0) :
    slack ε x i c = 0 ∧ slack ε y i c = 0 := by
  rw [feasibleSet_eq_polyhedron] at hx hy
  have hactive : (i, c) ∈ TauCeti.activeSet (normal ε) threshold z := active_iff.mpr h
  obtain ⟨h₁, h₂⟩ := TauCeti.mem_activeSet_of_mem_openSegment hx hy hz hactive
  exact ⟨active_iff.mp h₁, active_iff.mp h₂⟩

private theorem exists_mem_openSegment_of_tight {x y : Fin n → ℚ}
    (hx : x ∈ feasibleSet ε n)
    (htight : ∀ i c, slack ε x i c = 0 → slack ε y i c = 0) :
    ∃ z ∈ feasibleSet ε n, x ∈ openSegment ℚ y z := by
  rw [feasibleSet_eq_polyhedron] at hx ⊢
  exact exists_mem_openSegment_of_activeSet_subset hx fun j hj =>
    active_iff.mpr (htight j.1 j.2 (active_iff.mp hj))

private theorem endpointPoint_eq_bound (choices : Fin n → Bool) (i : Fin n) :
    endpointPoint ε choices i =
      if choices i then 1 - lowerBound ε i (endpointPoint ε choices)
      else lowerBound ε i (endpointPoint ε choices) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp only [endpointPoint_zero, lowerBound, Fin.cases_zero, LinearMap.zero_apply, sub_zero]
    | succ i => simp only [endpointPoint_succ, lowerBound, Fin.cases_succ, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, lowerEndpoint, upperEndpoint]

private theorem slack_endpointPoint (choices : Fin n → Bool) (i : Fin n) :
    slack ε (endpointPoint ε choices) i (choices i) = 0 := by
  rw [slack_eq, endpointPoint_eq_bound]
  cases choices i <;> simp

private theorem lowerBound_lt_upperBound (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) (i : Fin n) :
    lowerBound ε i x < 1 - lowerBound ε i x := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simpa only [lowerBound, Fin.cases_zero, LinearMap.zero_apply, sub_zero] using
        (zero_lt_one : (0 : ℚ) < 1)
    | succ j =>
      exact lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε
        (hx.mem_unitInterval_of_nonneg hε₀ j.castSucc)

private theorem choice_eq_of_slack_eq_zero {x : Fin n → ℚ} {i : Fin n}
    (hwidth : lowerBound ε i x < 1 - lowerBound ε i x) {a b : Bool}
    (ha : slack ε x i a = 0) (hb : slack ε x i b = 0) : a = b := by
  cases a <;> cases b <;> simp [slack_eq] at ha hb ⊢ <;> linarith

-- Work from the first coordinate to i. A common tight bound determines the next
-- coordinate once its predecessor is known.
private theorem coord_eq_of_tight {x y : Fin n → ℚ} (i : Fin n)
    (h : ∀ j ≤ i, x j = y j ∨ ∃ c, slack ε x j c = 0 ∧ slack ε y j c = 0) :
    x i = y i := by
  have step (j : Fin n) (hb : lowerBound ε j x = lowerBound ε j y)
      (hj : x j = y j ∨ ∃ c, slack ε x j c = 0 ∧ slack ε y j c = 0) : x j = y j := by
    rcases hj with heq | ⟨c, hx, hy⟩
    · exact heq
    · cases c <;> simp [slack_eq, hb] at hx hy <;> linarith
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => exact step 0 rfl (h 0 le_rfl)
    | succ i ih =>
      have hp := ih (fun j hj => h j (hj.trans Fin.castSucc_lt_succ.le))
      exact step i.succ (congrArg (lowerEndpoint ε) hp) (h i.succ le_rfl)

private theorem lowerBound_eq_of_tight_before {x y : Fin n → ℚ} (i : Fin n)
    (h : ∀ j < i, ∃ c, slack ε x j c = 0 ∧ slack ε y j c = 0) :
    lowerBound ε i x = lowerBound ε i y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrArg (lowerEndpoint ε) (coord_eq_of_tight i.castSucc
        (fun j hj => Or.inr (h j (hj.trans_lt Fin.castSucc_lt_succ))))

/-- The extreme points of the deformed cube are exactly the endpoint points. -/
theorem mem_extremePoints_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → ℚ} :
    x ∈ (feasibleSet ε n).extremePoints ℚ ↔ ∃ choices, endpointPoint ε choices = x := by
  constructor
  · intro hx
    let choices (i : Fin n) : Bool := if slack ε x i false = 0 then false else true
    have htight (i : Fin n) (c : Bool) (hc : slack ε x i c = 0) :
        slack ε (endpointPoint ε choices) i c = 0 := by
      have hchoice : choices i = c := by
        cases c with
        | false => exact ite_eq_left hc
        | true =>
          apply ite_eq_right
          intro hlower
          have hwidth := lowerBound_lt_upperBound hε₀ hε hx.1 i
          exact Bool.false_ne_true (choice_eq_of_slack_eq_zero hwidth hlower hc)
      simpa only [hchoice] using slack_endpointPoint (ε := ε) choices i
    have hy := endpointPoint_feasible_of_lt_half hε₀ hε choices
    obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_tight hx.1 htight
    exact ⟨choices, hx.2 hy hz hseg⟩
  · rintro ⟨choices, rfl⟩
    refine ⟨endpointPoint_feasible_of_lt_half hε₀ hε choices, ?_⟩
    intro y hy z hz hseg
    funext i
    apply coord_eq_of_tight i
    intro j _
    have h := slack_endpointPoint (ε := ε) choices j
    exact Or.inr ⟨choices j, (slack_eq_zero_of_mem_openSegment hy hz hseg h).1, h⟩

private theorem slack_endpointPoint_eq_zero_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    slack ε (endpointPoint ε a) i c = 0 ↔ a i = c := by
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  exact ⟨choice_eq_of_slack_eq_zero (lowerBound_lt_upperBound hε₀ hε hx i)
      (slack_endpointPoint a i), fun h => h ▸ slack_endpointPoint a i⟩

private theorem segment_eq_of_one_choice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Bool} {k : Fin n} (hk : a k ≠ b k)
    (hsame : ∀ i ≠ k, a i = b i) :
    segment ℚ (endpointPoint ε a) (endpointPoint ε b) =
      {z ∈ feasibleSet ε n | ∀ i ≠ k, slack ε z i (a i) = 0} := by
  let x := endpointPoint ε a
  let y := endpointPoint ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  have hleft {z : Fin n → ℚ} (hz : z ∈ segment ℚ x y) :
      z ∈ feasibleSet ε n ∧ ∀ i ≠ k, slack ε z i (a i) = 0 := by
    refine ⟨(convex_feasibleSet ε n).segment_subset hx hy hz, ?_⟩
    intro i hi
    obtain ⟨r, s, _, _, hrs, rfl⟩ := hz
    rw [slack_combo x y hrs, slack_endpointPoint a i, hsame i hi, slack_endpointPoint b i]
    simp
  refine Subset.antisymm (fun _ => hleft) ?_
  rintro z ⟨hz, htight⟩
  change z ∈ segment ℚ x y
  have hybound : lowerBound ε k y = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi => ⟨a i,
      (hsame i hi.ne) ▸ slack_endpointPoint b i, slack_endpointPoint a i⟩
  have hzbound : lowerBound ε k z = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi =>
      ⟨a i, htight i hi.ne, slack_endpointPoint a i⟩
  have hwidth : lowerBound ε k x ≤ 1 - lowerBound ε k x :=
    (lowerBound_lt_upperBound hε₀ hε hx k).le
  have hzk : z k ∈ segment ℚ (x k) (y k) := by
    have hz' := feasible_iff_bounds.mp hz k
    rw [hzbound] at hz'
    have ha := endpointPoint_eq_bound (ε := ε) a k
    have hb := endpointPoint_eq_bound (ε := ε) b k
    change x k = (if a k then 1 - lowerBound ε k x else lowerBound ε k x) at ha
    change y k = (if b k then 1 - lowerBound ε k y else lowerBound ε k y) at hb
    rw [segment_eq_Icc', ha, hb, hybound]
    cases hka : a k <;> cases hkb : b k
    · exact (hk (hka.trans hkb.symm)).elim
    · simpa only [Bool.false_eq_true, ite_false, ite_true, min_eq_left hwidth, max_eq_right hwidth]
        using hz'
    · simpa only [Bool.false_eq_true, ite_false, ite_true, min_eq_right hwidth, max_eq_left hwidth]
        using hz'
    · exact (hk (hka.trans hkb.symm)).elim
  obtain ⟨r, s, hr, hs, hrs, hcoord⟩ := hzk
  let w : Fin n → ℚ := r • x + s • y
  have hw : w ∈ segment ℚ x y := ⟨r, s, hr, hs, hrs, rfl⟩
  have hzw : w = z := by
    funext i
    apply coord_eq_of_tight i
    intro j _
    obtain rfl | hj := eq_or_ne j k
    · exact Or.inl hcoord
    · exact Or.inr ⟨a j, (hleft hw).2 j hj, htight j hj⟩
  exact hzw ▸ hw

/-- Endpoint vertices are adjacent exactly when their endpoint choices differ at one index. -/
theorem adjacent_endpointPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a b : Fin n → Bool) :
    Adjacent ε (endpointPoint ε a) (endpointPoint ε b) ↔
      ∃ k, a k ≠ b k ∧ ∀ i ≠ k, a i = b i := by
  let x := endpointPoint ε a
  let y := endpointPoint ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  have hinj := endpointPoint_injective_of_lt_half hε₀ hε n
  change Adjacent ε x y ↔ _
  constructor
  · intro hadj
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! h
      exact hadj.1 (congrArg (endpointPoint ε) (funext h))
    refine ⟨k, hk, fun i hi => ?_⟩
    by_contra hne
    let c := Function.update a k (b k)
    let w := endpointPoint ε c
    have hwx : w ≠ x := hinj.ne fun h => hk (by simpa [c] using (congrFun h k).symm)
    have hwy : w ≠ y := hinj.ne fun h => hne (by simpa [c, hi] using congrFun h i)
    let : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
    let m := midpoint ℚ x y
    have hm₀ : m ∈ openSegment ℚ x y := midpoint_mem_openSegment x y
    have hm := openSegment_subset_segment ℚ x y hm₀
    have hw := endpointPoint_feasible_of_lt_half hε₀ hε c
    have htight (j : Fin n) (d : Bool) (hd : slack ε m j d = 0) : slack ε w j d = 0 := by
      obtain ⟨hxd, hyd⟩ := slack_eq_zero_of_mem_openSegment hx hy hm₀ hd
      apply (slack_endpointPoint_eq_zero_iff hε₀ hε c j d).mpr
      obtain rfl | hj := eq_or_ne j k
      · simpa [c] using (slack_endpointPoint_eq_zero_iff hε₀ hε b j d).mp hyd
      · simpa [c, hj] using (slack_endpointPoint_eq_zero_iff hε₀ hε a j d).mp hxd
    obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_tight (hadj.2.subset hm) htight
    have hwmem := hadj.2.left_mem_of_mem_openSegment hw hz hm hseg
    have hext := (mem_extremePoints_iff hε₀ hε).mpr ⟨c, rfl⟩
    exact hwx (hext.2 hx hy (mem_openSegment_of_ne_left_right hwx.symm hwy.symm hwmem)).symm
  · rintro ⟨k, hk, hsame⟩
    refine ⟨hinj.ne (fun h => hk (congrFun h k)), ?_⟩
    change IsExtreme ℚ (feasibleSet ε n) (segment ℚ (endpointPoint ε a) (endpointPoint ε b))
    rw [segment_eq_of_one_choice hε₀ hε hk hsame]
    refine ⟨fun _ hz => hz.1, ?_⟩
    intro u hu v hv z hz hseg
    exact ⟨hu, fun i hi => (slack_eq_zero_of_mem_openSegment hu hv hseg (hz.2 i hi)).1⟩

end UWCommons.KleeMinty.DeformedCube
