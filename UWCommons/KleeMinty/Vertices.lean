module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
public import UWCommons.KleeMinty.Convex

/-!
# Vertices of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970). The proceedings version appeared in
*Inequalities III* (1972), pp. 159–175 ([source scan][KleeMinty]). The inherited
locators, unverified against the scan, are §2, p. 160, for vertices and
§4, pp. 162–164, for the deformed cube.

The first coordinate varies over `[0, 1]` and each subsequent coordinate over
`[ε * x, 1 - ε * x]`, where `x` is its predecessor. Every extreme point is
obtained by choosing one endpoint per coordinate (`mem_extremePoints_iff`).
The proof uses Tau Ceti's finite half-space presentation and active-normal
criterion. The segment face characterization is in `UWCommons.KleeMinty.Graph`.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

private abbrev Tight (ε : K) (x : Fin n → K) (i : Fin n) (c : Bool) : Prop :=
  (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The selected constraint is active at an endpoint point. -/
theorem endpointPoint_bound_active (choices : Fin n → Bool) (i : Fin n) :
    (i, choices i) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold
      (endpointPointOver ε choices) :=
  mem_activeSet_iff_bound.mpr (endpointPoint_eq_bound choices i)

omit [IsStrictOrderedRing K] in
private theorem choice_eq_of_tight {x : Fin n → K} {i : Fin n}
    (hwidth : lowerBound ε i x < 1 - lowerBound ε i x) {a b : Bool}
    (ha : Tight ε x i a) (hb : Tight ε x i b) : a = b := by
  have heq := (mem_activeSet_iff_bound.mp ha).symm.trans (mem_activeSet_iff_bound.mp hb)
  cases a <;> cases b
  · rfl
  · exact (hwidth.ne heq).elim
  · exact (hwidth.ne' heq).elim
  · rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- To determine a coordinate, it suffices that each coordinate up to it
agrees or has a common active bound. -/
theorem coord_eq_of_eq_or_activeBounds {x y : Fin n → K} (i : Fin n)
    (h : ∀ j ≤ i, x j = y j ∨ ∃ c,
      (j, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ∧
      (j, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold y) :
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

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A common tight bound at every earlier coordinate determines the lower bound here. -/
theorem lowerBound_eq_of_tight_before {x y : Fin n → K} (i : Fin n)
    (h : ∀ j < i, ∃ c, (j, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ∧
      (j, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold y) :
    lowerBound ε i x = lowerBound ε i y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simp only [lowerBound_zero]
    | succ i =>
      rw [lowerBound_succ, lowerBound_succ]
      exact congrArg (lowerEndpointOver ε) (coord_eq_of_eq_or_activeBounds i.castSucc
        (fun j hj => Or.inr (h j (hj.trans_lt Fin.castSucc_lt_succ))))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Tightness at all the selected bounds determines the endpoint point. -/
theorem eq_endpointPoint_of_eq_bound {x : Fin n → K} (choices : Fin n → Bool)
    (h : ∀ i, x i = if choices i then 1 - lowerBound ε i x else lowerBound ε i x) :
    x = endpointPointOver ε choices := by
  funext i
  exact coord_eq_of_eq_or_activeBounds i fun j _ =>
    Or.inr ⟨choices j, mem_activeSet_iff_bound.mpr (h j), endpointPoint_bound_active choices j⟩

/-- The extreme points of the deformed cube are exactly the endpoint points. -/
theorem mem_extremePoints_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → K} :
    x ∈ (feasibleSet ε n).extremePoints K ↔ ∃ choices, endpointPointOver ε choices = x := by
  rw [feasibleSet_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff,
    ← feasibleSet_eq_polyhedron]
  constructor
  · rintro ⟨hx, hkernel⟩
    let choices (i : Fin n) : Bool := decide (x i ≠ lowerBound ε i x)
    refine ⟨choices, sub_eq_zero.mp (hkernel (endpointPointOver ε choices - x) ?_)⟩
    rintro ⟨i, c⟩ hc
    have htight : Tight ε (endpointPointOver ε choices) i c := by
      have hchoice : choices i = c := by
        cases c with
        | false =>
          have h := mem_activeSet_iff_bound.mp hc
          simp [choices, h]
        | true =>
          have hwidth := lowerBound_lt_upperBound hε₀ hε hx i
          have h := mem_activeSet_iff_bound.mp hc
          change x i = 1 - lowerBound ε i x at h
          exact decide_eq_true (h.trans_ne hwidth.ne')
      simpa only [hchoice] using endpointPoint_bound_active (ε := ε) choices i
    rw [map_sub, TauCeti.mem_activeSet.mp htight, TauCeti.mem_activeSet.mp hc, sub_self]
  · rintro ⟨choices, rfl⟩
    refine ⟨endpointPoint_feasible_of_lt_half hε₀ hε choices, fun w hw => ?_⟩
    -- A displacement in the common kernel preserves all the selected bounds.
    have h : endpointPointOver ε choices + w = endpointPointOver ε choices := by
      apply eq_endpointPoint_of_eq_bound choices
      intro i
      have hi := endpointPoint_bound_active (ε := ε) choices i
      apply mem_activeSet_iff_bound.mp
      rw [TauCeti.mem_activeSet, map_add, hw _ hi, add_zero, TauCeti.mem_activeSet.mp hi]
    exact add_eq_left.mp h

/-- Endpoint choices parametrize the extreme points of the deformed cube. -/
noncomputable def endpointVertexEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    (Fin n → Bool) ≃ (feasibleSet ε n).extremePoints K :=
  Equiv.ofBijective
    (fun a => ⟨endpointPointOver ε a, (mem_extremePoints_iff hε₀ hε).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => endpointPoint_injective_of_lt_half hε₀ hε n (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨a, ha⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
        exact ⟨a, Subtype.ext ha⟩⟩

@[simp] theorem endpointVertexEquiv_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    (endpointVertexEquiv hε₀ hε a).val = endpointPointOver ε a := by
  unfold endpointVertexEquiv
  rfl

/-- The extreme points form a finite set. -/
theorem finite_extremePoints (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ((feasibleSet ε n).extremePoints K).Finite := by
  let : Finite ((feasibleSet ε n).extremePoints K) := Finite.of_equiv _ (endpointVertexEquiv hε₀ hε)
  exact Set.toFinite _

/-- There are two endpoint choices at each coordinate, giving exactly `2 ^ n` vertices. -/
theorem ncard_extremePoints (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ((feasibleSet ε n).extremePoints K).ncard = 2 ^ n := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (endpointVertexEquiv hε₀ hε),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- For the normalized successive-interval construction, the
chosen bound is active in Tau Ceti's sense, and positive interval width
excludes the opposite bound. -/
theorem tight_endpointPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) (c : Bool) :
    (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold (endpointPointOver ε a) ↔
      a i = c := by
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  exact ⟨choice_eq_of_tight (lowerBound_lt_upperBound hε₀ hε hx i)
      (endpointPoint_bound_active a i), fun h => h ▸ endpointPoint_bound_active a i⟩

end UWCommons.KleeMinty.DeformedCube
