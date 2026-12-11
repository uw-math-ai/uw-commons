module

public import Mathlib.Analysis.Convex.Extreme
public import UWCommons.KleeMinty.Convex
import Mathlib.Analysis.Convex.Segment

/-!
# Vertices and edges of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970). The proceedings version appeared in
*Inequalities III* (1972), pp. 159–175. The definitions of vertices and edges
are in §2, p. 160. The deformed cube appears in §4, pp. 162–164.
[Proceedings scan][KleeMinty].

This is UW Commons milestone **2. Vertices and edges** in `roadmaps/KleeMinty.md`.
The roadmap's normalized rational model of the Klee–Minty construction uses
`[0, 1]` for the first coordinate and `[ε * x, 1 - ε * x]` for each subsequent
coordinate, where `x` is its predecessor. Every vertex is obtained by making
one endpoint choice per coordinate (`mem_extremePoints_iff`). Two vertices span
a nondegenerate segment that is a face exactly when their choices differ at
one index (`adjacent_endpointPoint_iff`). The proofs apply for `0 ≤ ε < 1 / 2`,
including the undeformed cube and dimension zero.

The finite half-space presentation uses Tau Ceti's polyhedron API. Along an edge,
the shared choices give tight endpoint bounds, leaving one coordinate free
(`segment_eq_of_one_choice`).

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

private abbrev Tight (ε : ℚ) (x : Fin n → ℚ) (i : Fin n) (c : Bool) : Prop :=
  (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x

/-- A feasible point can be extended away from any point satisfying its active bounds.
This places it in the open segment from that point to a feasible point. -/
theorem exists_mem_openSegment_of_activeBounds_subset {x y : Fin n → ℚ}
    (hx : x ∈ feasibleSet ε n)
    (hy : TauCeti.activeSet (constraintNormal ε) constraintThreshold x ⊆
      TauCeti.activeSet (constraintNormal ε) constraintThreshold y) :
    ∃ z ∈ feasibleSet ε n, x ∈ openSegment ℚ y z := by
  rw [feasibleSet_eq_polyhedron] at hx ⊢
  exact exists_mem_openSegment_of_activeSet_subset hx hy

private theorem tight_of_mem_openSegment {x y z : Fin n → ℚ}
    (hx : x ∈ feasibleSet ε n) (hy : y ∈ feasibleSet ε n) (hz : z ∈ openSegment ℚ x y)
    {i : Fin n} {c : Bool} (h : Tight ε z i c) : Tight ε x i c ∧ Tight ε y i c := by
  rw [feasibleSet_eq_polyhedron] at hx hy
  exact TauCeti.mem_activeSet_of_mem_openSegment hx hy hz h

private theorem exists_mem_openSegment_of_tight {x y : Fin n → ℚ}
    (hx : x ∈ feasibleSet ε n)
    (htight : ∀ i c, Tight ε x i c → Tight ε y i c) :
    ∃ z ∈ feasibleSet ε n, x ∈ openSegment ℚ y z := by
  exact exists_mem_openSegment_of_activeBounds_subset hx fun j hj => htight j.1 j.2 hj

/-- Each endpoint point satisfies the bound selected at each coordinate. -/
theorem endpointPoint_eq_bound (choices : Fin n → Bool) (i : Fin n) :
    endpointPoint ε choices i =
      if choices i then 1 - lowerBound ε i (endpointPoint ε choices)
      else lowerBound ε i (endpointPoint ε choices) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp only [endpointPoint_zero, lowerBound_zero, sub_zero]
    | succ i => simp only [endpointPoint_succ, lowerBound_succ, upperEndpoint]

private theorem tight_endpointPoint (choices : Fin n → Bool) (i : Fin n) :
    Tight ε (endpointPoint ε choices) i (choices i) :=
  mem_activeSet_iff_bound.mpr (endpointPoint_eq_bound choices i)

/-- Each feasible coordinate has distinct lower and upper bounds. -/
theorem lowerBound_lt_upperBound (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) (i : Fin n) :
    lowerBound ε i x < 1 - lowerBound ε i x := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp only [lowerBound_zero, sub_zero, zero_lt_one]
    | succ j =>
      simpa only [lowerBound_succ, upperEndpoint] using
        lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε
          (hx.mem_unitInterval_of_nonneg hε₀ j.castSucc)

private theorem choice_eq_of_tight {x : Fin n → ℚ} {i : Fin n}
    (hwidth : lowerBound ε i x < 1 - lowerBound ε i x) {a b : Bool}
    (ha : Tight ε x i a) (hb : Tight ε x i b) : a = b := by
  have heq := (mem_activeSet_iff_bound.mp ha).symm.trans (mem_activeSet_iff_bound.mp hb)
  cases a <;> cases b
  · rfl
  · exact (hwidth.ne heq).elim
  · exact (hwidth.ne' heq).elim
  · rfl

-- Work from the first coordinate to i. A common tight bound determines the next
-- coordinate once its predecessor is known.
private theorem coord_eq_of_tight {x y : Fin n → ℚ} (i : Fin n)
    (h : ∀ j ≤ i, x j = y j ∨ ∃ c, Tight ε x j c ∧ Tight ε y j c) :
    x i = y i := by
  have step (j : Fin n) (hb : lowerBound ε j x = lowerBound ε j y)
      (hj : x j = y j ∨ ∃ c, Tight ε x j c ∧ Tight ε y j c) : x j = y j := by
    rcases hj with heq | ⟨c, hx, hy⟩
    · exact heq
    · have hbound := mem_activeSet_iff_bound.mp hx
      rw [hb] at hbound
      exact hbound.trans (mem_activeSet_iff_bound.mp hy).symm
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => exact step 0 (by simp only [lowerBound_zero]) (h 0 le_rfl)
    | succ i ih =>
      have hp := ih (fun j hj => h j (hj.trans Fin.castSucc_lt_succ.le))
      exact step i.succ (by simp only [lowerBound_succ, hp]) (h i.succ le_rfl)

private theorem lowerBound_eq_of_tight_before {x y : Fin n → ℚ} (i : Fin n)
    (h : ∀ j < i, ∃ c, Tight ε x j c ∧ Tight ε y j c) :
    lowerBound ε i x = lowerBound ε i y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simp only [lowerBound_zero]
    | succ i =>
      rw [lowerBound_succ, lowerBound_succ]
      exact congrArg (lowerEndpoint ε) (coord_eq_of_tight i.castSucc
        (fun j hj => Or.inr (h j (hj.trans_lt Fin.castSucc_lt_succ))))

/-- Tightness at all the selected bounds determines the endpoint point. -/
theorem eq_endpointPoint_of_eq_bound {x : Fin n → ℚ} (choices : Fin n → Bool)
    (h : ∀ i, x i = if choices i then 1 - lowerBound ε i x else lowerBound ε i x) :
    x = endpointPoint ε choices := by
  funext i
  exact coord_eq_of_tight i fun j _ =>
    Or.inr ⟨choices j, mem_activeSet_iff_bound.mpr (h j), tight_endpointPoint choices j⟩

/-- The extreme points of the deformed cube are exactly the endpoint points. -/
theorem mem_extremePoints_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → ℚ} :
    x ∈ (feasibleSet ε n).extremePoints ℚ ↔ ∃ choices, endpointPoint ε choices = x := by
  constructor
  · intro hx
    let choices (i : Fin n) : Bool := decide (x i ≠ lowerBound ε i x)
    have htight (i : Fin n) (c : Bool) (hc : Tight ε x i c) :
        Tight ε (endpointPoint ε choices) i c := by
      have hchoice : choices i = c := by
        cases c with
        | false =>
          have h := mem_activeSet_iff_bound.mp hc
          simp [choices, h]
        | true =>
          have hwidth := lowerBound_lt_upperBound hε₀ hε hx.1 i
          have h := mem_activeSet_iff_bound.mp hc
          change x i = 1 - lowerBound ε i x at h
          exact decide_eq_true (h.trans_ne hwidth.ne')
      simpa only [hchoice] using tight_endpointPoint (ε := ε) choices i
    have hy := endpointPoint_feasible_of_lt_half hε₀ hε choices
    obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_tight hx.1 htight
    exact ⟨choices, hx.2 hy hz hseg⟩
  · rintro ⟨choices, rfl⟩
    refine ⟨endpointPoint_feasible_of_lt_half hε₀ hε choices, ?_⟩
    intro y hy z hz hseg
    funext i
    apply coord_eq_of_tight i
    intro j _
    have h := tight_endpointPoint (ε := ε) choices j
    exact Or.inr ⟨choices j, (tight_of_mem_openSegment hy hz hseg h).1, h⟩

/-- An endpoint point has exactly the selected bound active at each coordinate. -/
theorem tight_endpointPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold (endpointPoint ε a) ↔
      a i = c := by
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  exact ⟨choice_eq_of_tight (lowerBound_lt_upperBound hε₀ hε hx i)
      (tight_endpointPoint a i), fun h => h ▸ tight_endpointPoint a i⟩

/-- For endpoint points whose choices differ only at `k`, their segment consists of
the feasible points at which each shared endpoint constraint is active. -/
theorem segment_eq_of_one_choice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Bool} {k : Fin n} (hk : a k ≠ b k)
    (hsame : ∀ i ≠ k, a i = b i) :
    segment ℚ (endpointPoint ε a) (endpointPoint ε b) =
      {z ∈ feasibleSet ε n | ∀ i ≠ k,
        (i, a i) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold z} := by
  let x := endpointPoint ε a
  let y := endpointPoint ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  have hleft {z : Fin n → ℚ} (hz : z ∈ segment ℚ x y) :
      z ∈ feasibleSet ε n ∧ ∀ i ≠ k, Tight ε z i (a i) := by
    refine ⟨(convex_feasibleSet ε n).segment_subset hx hy hz, ?_⟩
    intro i hi
    have hxt := TauCeti.mem_activeSet.mp (tight_endpointPoint (ε := ε) a i)
    have hyt : Tight ε y i (a i) := (hsame i hi).symm ▸ tight_endpointPoint b i
    obtain ⟨r, s, _, _, hrs, rfl⟩ := hz
    apply TauCeti.mem_activeSet.mpr
    change constraintNormal ε (i, a i) (r • x + s • y) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxt,
      TauCeti.mem_activeSet.mp hyt, ← add_mul, hrs, one_mul]
  refine Subset.antisymm (fun _ => hleft) ?_
  rintro z ⟨hz, htight⟩
  change z ∈ segment ℚ x y
  have hybound : lowerBound ε k y = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi => ⟨a i,
      (hsame i hi.ne).symm ▸ tight_endpointPoint b i, tight_endpointPoint a i⟩
  have hzbound : lowerBound ε k z = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi =>
      ⟨a i, htight i hi.ne, tight_endpointPoint a i⟩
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
    have htight (j : Fin n) (d : Bool) (hd : Tight ε m j d) : Tight ε w j d := by
      obtain ⟨hxd, hyd⟩ := tight_of_mem_openSegment hx hy hm₀ hd
      apply (tight_endpointPoint_iff hε₀ hε c j d).mpr
      obtain rfl | hj := eq_or_ne j k
      · simpa [c] using (tight_endpointPoint_iff hε₀ hε b j d).mp hyd
      · simpa [c, hj] using (tight_endpointPoint_iff hε₀ hε a j d).mp hxd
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
    exact ⟨hu, fun i hi => (tight_of_mem_openSegment hu hv hseg (hz.2 i hi)).1⟩

end UWCommons.KleeMinty.DeformedCube
