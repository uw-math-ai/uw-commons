module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Operator.Banach
public import UWCommons.MichaelSelections.HausdorffSelections

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Continuous affine separation of convex sets

Let two nonempty convex sets in a real normed space vary continuously in the
Hausdorff topology. If their distance is positive, they admit an affine
separator whose linear part has norm at most one, with any positive margin
strictly less than half the distance on either side. On a paracompact Hausdorff
parameter space, the separator can be chosen continuously and can extend
compatible continuous separator data on a closed subset.

This is a consequence of Theorem 3.2″ and Example 1.3* of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>. The space of separator coefficients is the
norm dual times the real line. The geometric Hahn–Banach theorem supplies
strictly feasible coefficients at each parameter. A separator with a strict
margin remains feasible when the sets move by less than the margin slack.
Convex interpolation with a strictly feasible separator proves lower
hemicontinuity at each feasible coefficient, including boundary coefficients.
At the exact maximal margin, geometric Hahn–Banach still gives pointwise
existence. A pair of singleton families in the plane shows that continuous
selection can fail at this margin. With a uniformly convex norm on the dual,
the optimal separator is unique and varies continuously in both coefficients.
-/

public section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal Pointwise

namespace UWCommons.MichaelSelections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance between two sets, expressed as the distance from zero
to their pointwise difference. For nonempty sets this is the infimum of
the pairwise distances. -/
noncomputable def setSeparationDistance (A B : Set E) : ℝ := infDist (0 : E) (B - A)

/-- An affine separator is specified by a linear part of norm at most one
and the level of the separating hyperplane. -/
def affineSeparators (A B : Set E) (r : ℝ) : Set (StrongDual ℝ E × ℝ) :=
  {q | ‖q.1‖ ≤ 1 ∧ (∀ a ∈ A, q.1 a ≤ q.2 - r) ∧ ∀ b ∈ B, q.2 + r ≤ q.1 b}

omit [NormedSpace ℝ E] in
theorem le_setSeparationDistance_iff {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ} :
    d ≤ setSeparationDistance A B ↔ ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b := by
  rw [setSeparationDistance, le_infDist (hB.sub hA)]
  constructor
  · intro h a ha b hb
    simpa [dist_eq_norm] using h (sub_mem_sub hb ha)
  · rintro h _ ⟨b, hb, a, ha, rfl⟩
    simpa [dist_eq_norm] using h a ha b hb

theorem isClosed_affineSeparators (A B : Set E) (r : ℝ) :
    IsClosed (affineSeparators A B r) := by
  have hEval (x : E) : Continuous (fun q : StrongDual ℝ E × ℝ ↦ q.1 x) :=
    continuous_fst.clm_apply continuous_const
  let L (a : A) : Set (StrongDual ℝ E × ℝ) := {q | q.1 a ≤ q.2 - r}
  let R (b : B) : Set (StrongDual ℝ E × ℝ) := {q | q.2 + r ≤ q.1 b}
  have heq : affineSeparators A B r =
      {q | ‖q.1‖ ≤ 1} ∩ (⋂ a, L a) ∩ (⋂ b, R b) := by
    ext q
    simp [affineSeparators, L, R, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_fst.norm continuous_const).inter
    (isClosed_iInter fun a : A ↦ isClosed_le (hEval a) (continuous_snd.sub continuous_const))).inter
    (isClosed_iInter fun b : B ↦ isClosed_le (continuous_snd.add continuous_const) (hEval b))

private theorem affineSeparators_blend {A B : Set E} {r s : ℝ}
    {p q : StrongDual ℝ E × ℝ} (hp : p ∈ affineSeparators A B r)
    (hq : q ∈ affineSeparators A B s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • p + t • q ∈ affineSeparators A B ((1 - t) * r + t * s) := by
  have hcoeff : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨?_, ?_, ?_⟩
  · change ‖(1 - t) • p.1 + t • q.1‖ ≤ 1
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg hcoeff p.1, norm_smul_of_nonneg ht.1 q.1]
    have hp' := mul_le_mul_of_nonneg_left hp.1 hcoeff
    have hq' := mul_le_mul_of_nonneg_left hq.1 ht.1
    linarith
  · intro a ha
    change ((1 - t) • p.1 + t • q.1) a ≤
      (1 - t) • p.2 + t • q.2 - ((1 - t) * r + t * s)
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hp.2.1 a ha) hcoeff,
      mul_le_mul_of_nonneg_left (hq.2.1 a ha) ht.1]
  · intro b hb
    change (1 - t) • p.2 + t • q.2 + ((1 - t) * r + t * s) ≤
      ((1 - t) • p.1 + t • q.1) b
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hp.2.2 b hb) hcoeff,
      mul_le_mul_of_nonneg_left (hq.2.2 b hb) ht.1]

theorem convex_affineSeparators (A B : Set E) (r : ℝ) :
    Convex ℝ (affineSeparators A B r) := by
  intro p hp q hq s t hs ht hst
  have hs' : s = 1 - t := by linarith
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hm : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
  simpa only [← hs', hm] using affineSeparators_blend hp hq ht'

private theorem twice_margin_le_norm_mul_setSeparationDistance {A B : Set E}
    (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} (hr : 0 < r)
    {q : StrongDual ℝ E × ℝ} (hq : q ∈ affineSeparators A B r) :
    2 * r ≤ ‖q.1‖ * setSeparationDistance A B := by
  have hdiff (a b : E) : q.1 b - q.1 a ≤ ‖q.1‖ * dist a b := by
    have h := q.1.dist_le_opNorm b a
    rw [dist_comm b a] at h
    exact (le_abs_self _).trans h
  have hnorm : 0 < ‖q.1‖ := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    by_contra! h
    have hz : ‖q.1‖ = 0 := le_antisymm h (norm_nonneg _)
    have hle := hdiff a b
    rw [hz, zero_mul] at hle
    linarith [hq.2.1 a ha, hq.2.2 b hb]
  rw [mul_comm ‖q.1‖, ← div_le_iff₀ hnorm, le_setSeparationDistance_iff hA hB]
  intro a ha b hb
  rw [div_le_iff₀ hnorm, mul_comm]
  linarith [hdiff a b, hq.2.1 a ha, hq.2.2 b hb]

/-- The margin on each side of a contractive affine separator is at most
half the distance between the sets. -/
theorem twice_margin_le_setSeparationDistance {A B : Set E} (hA : A.Nonempty)
    (hB : B.Nonempty) {r : ℝ} {q : StrongDual ℝ E × ℝ} (hq : q ∈ affineSeparators A B r) :
    2 * r ≤ setSeparationDistance A B := by
  by_cases hr : 0 < r
  · exact (twice_margin_le_norm_mul_setSeparationDistance hA hB hr hq).trans
      (mul_le_of_le_one_left infDist_nonneg hq.1)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hr)).trans infDist_nonneg

private theorem norm_mul_le_of_forall_apply_lt {f : StrongDual ℝ E} {r c : ℝ}
    (hr : 0 < r) (h : ∀ x ∈ ball (0 : E) r, f x < c) : r * ‖f‖ ≤ c := by
  have hc : 0 < c := by simpa using h 0 (mem_ball_self hr)
  have hball : closedBall (0 : E) r ⊆ {x | f x ≤ c} := by
    rw [← closure_ball _ hr.ne']
    exact closure_minimal (fun x hx ↦ (h x hx).le) (isClosed_le f.continuous continuous_const)
  have hnorm : ‖f‖ ≤ c / r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hc.le hr.le)
    intro x hx
    rw [Real.norm_eq_abs, le_div_iff₀ hr, ← abs_of_nonneg hr.le, ← abs_mul, abs_le]
    have hplus := hball (show r • x ∈ closedBall (0 : E) r by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg hr.le, hx, mul_one])
    have hminus := hball (show r • (-x) ∈ closedBall (0 : E) r by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg hr.le, norm_neg, hx, mul_one])
    change f (r • x) ≤ c at hplus
    change f (r • (-x)) ≤ c at hminus
    simp only [map_smul, map_neg, smul_eq_mul] at hplus hminus
    constructor <;> linarith
  exact by simpa only [mul_comm r] using (le_div_iff₀ hr).mp hnorm

/-- The pointwise maximal positive margin is attained. This does not require
compactness or attainment of the distance between the sets. -/
theorem affineSeparators_nonempty_of_twice_margin_le {A B : Set E} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    {r : ℝ} (hr : 0 < r) (hd : 2 * r ≤ setSeparationDistance A B) :
    (affineSeparators A B r).Nonempty := by
  let U := A + ball (0 : E) r
  let V := B + ball (0 : E) r
  have hdist := (le_setSeparationDistance_iff hA hB).mp hd
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, u, hu, rfl⟩ ⟨b, hb, v, hv, heq⟩
    have hab : a - b = v - u := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm v b] using heq.symm
    have hnorm : ‖a - b‖ ≤ ‖v‖ + ‖u‖ := hab ▸ norm_sub_le v u
    rw [mem_ball_zero_iff] at hu hv
    have hl := hdist a ha b hb
    rw [dist_eq_norm] at hl
    linarith
  obtain ⟨f, c, hfA, hfB⟩ := geometric_hahn_banach_open_open
    (hAc.add (convex_ball _ _)) (isOpen_ball.add_left)
    (hBc.add (convex_ball _ _)) (isOpen_ball.add_left) hdisj
  have hfne : f ≠ 0 := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hU := hfA (a + 0) (add_mem_add ha (mem_ball_self hr))
    have hV := hfB (b + 0) (add_mem_add hb (mem_ball_self hr))
    intro heq
    simp only [heq, zero_apply] at hU hV
    exact hU.not_gt hV
  have hnorm : 0 < ‖f‖ := norm_pos_iff.mpr hfne
  let p : StrongDual ℝ E := ‖f‖⁻¹ • f
  refine ⟨(p, c / ‖f‖), ?_, ?_, ?_⟩
  · change ‖‖f‖⁻¹ • f‖ ≤ 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hnorm.le) f, inv_mul_cancel₀ hnorm.ne']
  · intro a ha
    have hleft : r * ‖f‖ ≤ c - f a := by
      apply norm_mul_le_of_forall_apply_lt hr
      intro x hx
      have hax := hfA (a + x) (add_mem_add ha hx)
      rw [map_add] at hax
      linarith
    change p a ≤ c / ‖f‖ - r
    rw [show p a = f a / ‖f‖ by simp [p, div_eq_inv_mul], le_sub_iff_add_le,
      add_comm (f a / ‖f‖) r, add_div_eq_mul_add_div r (f a) hnorm.ne',
      div_le_div_iff_of_pos_right hnorm]
    linarith
  · intro b hb
    have hright : r * ‖f‖ ≤ f b - c := by
      apply norm_mul_le_of_forall_apply_lt hr
      intro x hx
      have hbx := hfB (b + -x) (add_mem_add hb (by simpa [mem_ball_zero_iff] using hx))
      rw [map_add, map_neg] at hbx
      linarith
    change c / ‖f‖ + r ≤ p b
    rw [show p b = f b / ‖f‖ by simp [p, div_eq_inv_mul],
      add_comm (c / ‖f‖) r, add_div_eq_mul_add_div r c hnorm.ne',
      div_le_div_iff_of_pos_right hnorm]
    linarith

private theorem affineSeparators_of_approximation {A A' B B' : Set E} {r r' ε : ℝ}
    {q : StrongDual ℝ E × ℝ} (hq : q ∈ affineSeparators A B r) (hε : r' + ε ≤ r)
    (hA : ∀ a' ∈ A', ∃ a ∈ A, dist a' a < ε)
    (hB : ∀ b' ∈ B', ∃ b ∈ B, dist b' b < ε) :
    q ∈ affineSeparators A' B' r' := by
  have hcontractive (x y : E) : dist (q.1 x) (q.1 y) ≤ dist x y :=
    (q.1.dist_le_opNorm x y).trans (mul_le_of_le_one_left dist_nonneg hq.1)
  refine ⟨hq.1, ?_, ?_⟩
  · intro a' ha'
    obtain ⟨a, ha, hd⟩ := hA a' ha'
    have hdiff : q.1 a' - q.1 a ≤ dist (q.1 a') (q.1 a) := by
      rw [Real.dist_eq]
      exact le_abs_self _
    linarith [hq.2.1 a ha, hcontractive a' a]
  · intro b' hb'
    obtain ⟨b, hb, hd⟩ := hB b' hb'
    have hdiff : q.1 b - q.1 b' ≤ dist (q.1 b') (q.1 b) := by
      rw [dist_comm, Real.dist_eq]
      exact le_abs_self _
    linarith [hq.2.2 b hb, hcontractive b' b]

omit [NormedSpace ℝ E] in
private theorem eventually_edist_closeds_lt {X : Type*} [TopologicalSpace X]
    {A : X → Closeds E} (hA : Continuous A) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, edist (A y) (A x) < ENNReal.ofReal ε :=
  EMetric.tendsto_nhds.mp hA.continuousAt _ (ENNReal.ofReal_pos.mpr hε)

omit [NormedSpace ℝ E] in
private theorem exists_dist_lt_of_edist_closeds_lt {A B : Closeds E} {ε : ℝ}
    (h : edist A B < ENNReal.ofReal ε) {a : E} (ha : a ∈ (A : Set E)) :
    ∃ b ∈ (B : Set E), dist a b < ε := by
  rw [Closeds.edist_eq] at h
  obtain ⟨b, hb, hab⟩ := exists_edist_lt_of_hausdorffEDist_lt ha h
  exact ⟨b, hb, edist_lt_ofReal.mp hab⟩

omit [NormedSpace ℝ E] in
private theorem separationDistance_le_add_of_approximation {A A' B B' : Set E} {ε : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hnearA : ∀ a ∈ A, ∃ a' ∈ A', dist a a' < ε)
    (hnearB : ∀ b ∈ B, ∃ b' ∈ B', dist b b' < ε) :
    setSeparationDistance A' B' ≤ setSeparationDistance A B + 2 * ε := by
  rw [← sub_le_iff_le_add]
  apply (le_setSeparationDistance_iff hA hB).mpr
  intro a ha b hb
  obtain ⟨a', ha', hda⟩ := hnearA a ha
  obtain ⟨b', hb', hdb⟩ := hnearB b hb
  have hbound := (le_setSeparationDistance_iff hA' hB').mp le_rfl a' ha' b' hb'
  have hdist : dist a' b' ≤ dist a' a + dist a b + dist b b' := dist_triangle4 _ _ _ _
  rw [dist_comm a' a] at hdist
  linarith

section Families

variable {X : Type*} [TopologicalSpace X]

omit [NormedSpace ℝ E] in
/-- The set distance is continuous for two Hausdorff-continuous families
of nonempty closed subsets, including unbounded sets. -/
theorem continuous_setSeparationDistance {A B : X → Closeds E}
    (hA : Continuous A) (hB : Continuous B)
    (hAne : ∀ x, (A x : Set E).Nonempty) (hBne : ∀ x, (B x : Set E).Nonempty) :
    Continuous (fun x ↦ setSeparationDistance (A x : Set E) (B x : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [eventually_edist_closeds_lt hA x hε, eventually_edist_closeds_lt hB x hε]
    with y hAx hBx
  have hxy := separationDistance_le_add_of_approximation (hAne y) (hBne y) (hAne x) (hBne x)
    (fun _ ha ↦ exists_dist_lt_of_edist_closeds_lt hAx ha)
    (fun _ hb ↦ exists_dist_lt_of_edist_closeds_lt hBx hb)
  rw [edist_comm] at hAx hBx
  have hyx := separationDistance_le_add_of_approximation (hAne x) (hBne x) (hAne y) (hBne y)
    (fun _ ha ↦ exists_dist_lt_of_edist_closeds_lt hAx ha)
    (fun _ hb ↦ exists_dist_lt_of_edist_closeds_lt hBx hb)
  rw [Real.dist_eq, abs_lt]
  dsimp [ε] at hxy hyx
  constructor <;> linarith

/-- The separator correspondence is lower hemicontinuous under one-sided
Hausdorff control of the sets, with slack in the distance and an upper
semicontinuous target margin. -/
theorem lowerHemicontinuous_affineSeparators_of_upperSemicontinuous {A B : X → Set E}
    {r : X → ℝ} (hr : UpperSemicontinuous r)
    (hAnear : ∀ x ε, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ a ∈ A y, ∃ a₀ ∈ A x, dist a a₀ < ε)
    (hBnear : ∀ x ε, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ b ∈ B y, ∃ b₀ ∈ B x, dist b b₀ < ε)
    (hA : ∀ x, (A x).Nonempty) (hB : ∀ x, (B x).Nonempty)
    (hAc : ∀ x, Convex ℝ (A x)) (hBc : ∀ x, Convex ℝ (B x))
    (hrpos : ∀ x, 0 < r x) (hrgap : ∀ x, 2 * r x < setSeparationDistance (A x) (B x)) :
    LowerHemicontinuous (fun x ↦ affineSeparators (A x) (B x) (r x)) := by
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  intro U hU hhit
  obtain ⟨p, hp, hpU⟩ := hhit
  let s := setSeparationDistance (A x) (B x) / 2
  have hrs : r x < s := by dsimp [s]; linarith [hrgap x]
  have hs : 0 < s := (hrpos x).trans hrs
  obtain ⟨q, hq⟩ := affineSeparators_nonempty_of_twice_margin_le (hA x) (hB x)
    (hAc x) (hBc x) hs (by dsimp [s]; linarith)
  let blend (t : ℝ) := (1 - t) • p + t • q
  have hblend : Continuous blend :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  obtain ⟨t, htU, ht⟩ := _root_.mem_closure_iff.mp h0 (blend ⁻¹' U)
    (hU.preimage hblend) (by simpa [blend] using hpU)
  let m := (1 - t) * r x + t * s
  have hms : r x < m := by
    have hprod := mul_pos ht.1 (sub_pos.mpr hrs)
    dsimp [m]
    linarith
  let ε := (m - r x) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hms)
  have hfeasible : blend t ∈ affineSeparators (A x) (B x) m :=
    affineSeparators_blend hp hq (Ioo_subset_Icc_self ht)
  filter_upwards [hAnear x ε hε, hBnear x ε hε,
    (hr x) (r x + ε) (lt_add_of_pos_right _ hε)] with y hAy hBy hry
  refine ⟨blend t, affineSeparators_of_approximation hfeasible ?_ hAy hBy, htU⟩
  dsimp [ε] at hry ⊢
  linarith

/-- Norm-closed convex separator fibers vary lower hemicontinuously in the
Hausdorff topology whenever the prescribed margin is strictly feasible. -/
theorem lowerHemicontinuous_affineSeparators {A B : X → HausdorffClosedConvex E}
    (hA : Continuous A) (hB : Continuous B) {r : X → ℝ} (hr : UpperSemicontinuous r)
    (hrpos : ∀ x, 0 < r x)
    (hrgap : ∀ x, 2 * r x < setSeparationDistance ((A x).val : Set E) ((B x).val : Set E)) :
    LowerHemicontinuous (fun x ↦ affineSeparators ((A x).val : Set E) ((B x).val : Set E)
      (r x)) := by
  refine lowerHemicontinuous_affineSeparators_of_upperSemicontinuous hr ?_ ?_
    (fun x ↦ (A x).property.1) (fun x ↦ (B x).property.1)
    (fun x ↦ (A x).property.2) (fun x ↦ (B x).property.2) hrpos hrgap
  · intro x ε hε
    filter_upwards [eventually_edist_closeds_lt (continuous_subtype_val.comp hA) x hε]
      with y hy a ha using exists_dist_lt_of_edist_closeds_lt hy ha
  · intro x ε hε
    filter_upwards [eventually_edist_closeds_lt (continuous_subtype_val.comp hB) x hε]
      with y hy b hb using exists_dist_lt_of_edist_closeds_lt hy hb

/-- A continuous prescription of affine separators extends from any closed
subset of a paracompact Hausdorff parameter space. The norm cap and margin
hold everywhere, including at all prescribed parameters. -/
theorem exists_affineSeparator_extend [T2Space X] [ParacompactSpace X]
    {A B : X → HausdorffClosedConvex E} (hA : Continuous A) (hB : Continuous B)
    {r : X → ℝ} (hr : UpperSemicontinuous r) (hrpos : ∀ x, 0 < r x)
    (hrgap : ∀ x, 2 * r x < setSeparationDistance ((A x).val : Set E) ((B x).val : Set E))
    {S : Set X} (hS : IsClosed S) {g : C(S, StrongDual ℝ E × ℝ)}
    (hg : ∀ x : S, g x ∈ affineSeparators ((A x.val).val : Set E)
      ((B x.val).val : Set E) (r x.val)) :
    ∃ f : C(X, StrongDual ℝ E × ℝ),
      (∀ x, f x ∈ affineSeparators ((A x).val : Set E) ((B x).val : Set E) (r x)) ∧
      f.restrict S = g :=
  exists_continuous_selection_extend (lowerHemicontinuous_affineSeparators hA hB hr hrpos hrgap)
    (fun x ↦ affineSeparators_nonempty_of_twice_margin_le (A x).property.1 (B x).property.1
      (A x).property.2 (B x).property.2 (hrpos x) (hrgap x).le)
    (fun _ ↦ isClosed_affineSeparators _ _ _) (fun _ ↦ convex_affineSeparators _ _ _) hS hg

/-- For every positive fraction below one, the separator can continuously
realize that fraction of the pointwise optimal margin while retaining
the closed-set prescription. -/
theorem exists_affineSeparator_extend_of_fraction [T2Space X] [ParacompactSpace X]
    {A B : X → HausdorffClosedConvex E} (hA : Continuous A) (hB : Continuous B)
    (hgap : ∀ x, 0 < setSeparationDistance ((A x).val : Set E) ((B x).val : Set E))
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {S : Set X} (hS : IsClosed S) {g : C(S, StrongDual ℝ E × ℝ)}
    (hg : ∀ x : S, g x ∈ affineSeparators ((A x.val).val : Set E)
      ((B x.val).val : Set E)
        (c * setSeparationDistance ((A x.val).val : Set E) ((B x.val).val : Set E) / 2)) :
    ∃ f : C(X, StrongDual ℝ E × ℝ),
      (∀ x, f x ∈ affineSeparators ((A x).val : Set E) ((B x).val : Set E)
        (c * setSeparationDistance ((A x).val : Set E) ((B x).val : Set E) / 2)) ∧
      f.restrict S = g := by
  have hd := continuous_setSeparationDistance (continuous_subtype_val.comp hA)
    (continuous_subtype_val.comp hB) (fun x ↦ (A x).property.1) (fun x ↦ (B x).property.1)
  refine exists_affineSeparator_extend hA hB
    ((continuous_const.mul hd).div_const 2).upperSemicontinuous
    (fun x ↦ half_pos (mul_pos hc.1 (hgap x))) (fun x ↦ ?_) hS hg
  change 2 * (c * setSeparationDistance ((A x).val : Set E) ((B x).val : Set E) / 2) < _
  linarith [mul_lt_mul_of_pos_right hc.2 (hgap x)]

/-- Pairs of nonempty closed convex sets at positive distance, with the
topology from the product of the two Hausdorff spaces. -/
abbrev PositivelySeparatedClosedConvexPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {p : HausdorffClosedConvex E × HausdorffClosedConvex E //
    0 < setSeparationDistance (p.1.val : Set E) (p.2.val : Set E)}

/-- A jointly continuous separator for all positively separated pairs. For a
fixed fraction below one the same map works for every family of pairs,
including families whose parameter space is arbitrary. -/
theorem exists_joint_affineSeparator_of_fraction {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ f : C(PositivelySeparatedClosedConvexPair E, StrongDual ℝ E × ℝ), ∀ p,
      f p ∈ affineSeparators (p.val.1.val : Set E) (p.val.2.val : Set E)
        (c * setSeparationDistance (p.val.1.val : Set E) (p.val.2.val : Set E) / 2) := by
  let P := PositivelySeparatedClosedConvexPair E
  have hfst : Continuous (fun p : P ↦ p.val.1) := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun p : P ↦ p.val.2) := continuous_snd.comp continuous_subtype_val
  obtain ⟨f, hf, _⟩ := exists_affineSeparator_extend_of_fraction hfst hsnd
    (fun p ↦ p.property) hc (S := ∅) isClosed_empty
    (g := ContinuousMap.const (↑(∅ : Set P)) 0) (fun p ↦ p.property.elim)
  exact ⟨f, hf⟩

end Families

section UniformlyConvexDual

variable [UniformConvexSpace (StrongDual ℝ E)]

private theorem exists_fraction_of_optimalSeparator_fst_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ {A B : Set E}, A.Nonempty → B.Nonempty →
      ∀ {d : ℝ}, 0 < d → d = setSeparationDistance A B →
      ∀ {p q : StrongDual ℝ E × ℝ},
        p ∈ affineSeparators A B (d / 2) → q ∈ affineSeparators A B (c * d / 2) →
        dist p.1 q.1 < ε := by
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub (StrongDual ℝ E) hε
  let η : ℝ := min (δ / 2) (1 / 2)
  let c := 1 - η
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hc₀ : 0 < c := by dsimp [c]; linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
  have hc₁ : c < 1 := sub_lt_self _ hη
  refine ⟨c, ⟨hc₀, hc₁⟩, ?_⟩
  intro A B hA hB d hd hD p q hp hq
  by_contra! hdist
  have hbound := hUC hp.1 hq.1 (by rwa [← dist_eq_norm])
  let m := (1 - (1 / 2 : ℝ)) * (d / 2) + (1 / 2 : ℝ) * (c * d / 2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmid := affineSeparators_blend hp hq (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hlow := twice_margin_le_norm_mul_setSeparationDistance hA hB hm hmid
  have hfst : ((1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • q).1 =
      (1 / 2 : ℝ) • (p.1 + q.1) := by
    change (1 - (1 / 2 : ℝ)) • p.1 + (1 / 2 : ℝ) • q.1 = _
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, smul_add]
  rw [hfst, norm_smul_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (p.1 + q.1), ← hD] at hlow
  have hcancel : (1 + c) / 2 ≤ (1 / 2 : ℝ) * ‖p.1 + q.1‖ := by
    apply (le_of_mul_le_mul_right ?_ hd)
    dsimp [m] at hlow
    linear_combination hlow
  dsimp [c] at hcancel
  linarith

omit [UniformConvexSpace (StrongDual ℝ E)] in
private theorem affineSeparators_level_le_of_fst_eq {A B : Set E} (hA : A.Nonempty)
    (hB : B.Nonempty) {d : ℝ} (hd : d = setSeparationDistance A B)
    {p q : StrongDual ℝ E × ℝ} (hp : p ∈ affineSeparators A B (d / 2))
    (hq : q ∈ affineSeparators A B (d / 2)) (heq : p.1 = q.1) : q.2 ≤ p.2 := by
  have hle : d + (q.2 - p.2) ≤ setSeparationDistance A B := by
    apply (le_setSeparationDistance_iff hA hB).mpr
    intro a ha b hb
    have hdiff : q.1 b - q.1 a ≤ dist a b := calc
      q.1 b - q.1 a ≤ dist (q.1 b) (q.1 a) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ ‖q.1‖ * dist b a := q.1.dist_le_opNorm _ _
      _ ≤ dist a b := by
        rw [dist_comm b a]
        exact mul_le_of_le_one_left dist_nonneg hq.1
    have hpa := hp.2.1 a ha
    rw [heq] at hpa
    linarith [hq.2.2 b hb]
  linarith

/-- A uniformly convex norm on the continuous dual makes the optimal
positive-margin affine separator unique. -/
theorem existsUnique_optimal_affineSeparator {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : Convex ℝ A) (hBc : Convex ℝ B) (hd : 0 < setSeparationDistance A B) :
    ∃! q : StrongDual ℝ E × ℝ, q ∈ affineSeparators A B (setSeparationDistance A B / 2) := by
  set d := setSeparationDistance A B with hD
  obtain ⟨p, hp⟩ := affineSeparators_nonempty_of_twice_margin_le hA hB hAc hBc (half_pos hd)
    (by rw [← hD]; linarith)
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have heq : p.1 = q.1 := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨c, hc, hclose⟩ := exists_fraction_of_optimalSeparator_fst_dist_lt (E := E) hε
    have hr : c * d / 2 ≤ d / 2 := by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_left hd.le hc.2.le
    have hq' : q ∈ affineSeparators A B (c * d / 2) :=
      ⟨hq.1, fun a ha ↦ (hq.2.1 a ha).trans (by linarith),
        fun b hb ↦ le_trans (by linarith) (hq.2.2 b hb)⟩
    simpa using hclose hA hB hd hD hp hq'
  exact Prod.ext heq.symm (le_antisymm (affineSeparators_level_le_of_fst_eq hA hB hD hp hq heq)
    (affineSeparators_level_le_of_fst_eq hA hB hD hq hp heq.symm))

omit [NormedSpace ℝ E] [UniformConvexSpace (StrongDual ℝ E)] in
private theorem exists_pair_dist_lt {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    {r : ℝ} (hr : setSeparationDistance A B < r) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b < r := by
  obtain ⟨_, ⟨b, hb, a, ha, rfl⟩, hd⟩ := (infDist_lt_iff (hB.sub hA)).mp hr
  exact ⟨a, ha, b, hb, by simpa [dist_eq_norm] using hd⟩

/-- With a uniformly convex dual, the unique optimal affine separator of
each pair varies continuously in its operator norm and level. The
parameter space can be any topological space, and uniqueness ensures
agreement with every prescription of optimal separators. -/
theorem existsUnique_continuous_optimal_affineSeparator {X : Type*} [TopologicalSpace X]
    {A B : X → HausdorffClosedConvex E} (hA : Continuous A) (hB : Continuous B)
    (hgap : ∀ x, 0 < setSeparationDistance ((A x).val : Set E) ((B x).val : Set E)) :
    ∃! f : C(X, StrongDual ℝ E × ℝ), ∀ x,
      f x ∈ affineSeparators ((A x).val : Set E) ((B x).val : Set E)
        (setSeparationDistance ((A x).val : Set E) ((B x).val : Set E) / 2) := by
  classical
  let d (x : X) := setSeparationDistance ((A x).val : Set E) ((B x).val : Set E)
  let r (x : X) := d x / 2
  have hd : Continuous d := continuous_setSeparationDistance (continuous_subtype_val.comp hA)
    (continuous_subtype_val.comp hB) (fun x ↦ (A x).property.1) (fun x ↦ (B x).property.1)
  have hr : Continuous r := hd.div_const 2
  have hopt (x : X) := existsUnique_optimal_affineSeparator (A x).property.1 (B x).property.1
    (A x).property.2 (B x).property.2 (hgap x)
  choose p hp huniq using hopt
  change ∀ x, p x ∈ affineSeparators ((A x).val : Set E) ((B x).val : Set E) (r x) at hp
  have hcoeff : Continuous (fun x ↦ (p x).1) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨c, hc, hclose⟩ := exists_fraction_of_optimalSeparator_fst_dist_lt (E := E) hε
    let ρ := (r x - c * d x / 2) / 2
    have hρ : 0 < ρ := by
      have hcx := mul_lt_mul_of_pos_right hc.2 (hgap x)
      change c * d x < 1 * d x at hcx
      dsimp [ρ, r]
      linarith
    have hwidth : Continuous (fun y ↦ c * d y / 2) := (continuous_const.mul hd).div_const 2
    have hnear : ∀ᶠ y in 𝓝 x, c * d y / 2 < r x - ρ :=
      hwidth.continuousAt.eventually_lt continuousAt_const (by dsimp [ρ] at hρ ⊢; linarith)
    filter_upwards [hnear, eventually_edist_closeds_lt (continuous_subtype_val.comp hA) x hρ,
      eventually_edist_closeds_lt (continuous_subtype_val.comp hB) x hρ] with y hy hAy hBy
    have hpx : p x ∈ affineSeparators ((A y).val : Set E) ((B y).val : Set E) (c * d y / 2) :=
      affineSeparators_of_approximation (hp x) (by linarith)
        (fun _ ha ↦ exists_dist_lt_of_edist_closeds_lt hAy ha)
        (fun _ hb ↦ exists_dist_lt_of_edist_closeds_lt hBy hb)
    exact hclose (A y).property.1 (B y).property.1 (hgap y) rfl (hp y) hpx
  have hlevel : Continuous (fun x ↦ (p x).2) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let ρ := ε / 8
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_dist_lt (A x).property.1 (B x).property.1
      (show d x < d x + ρ from lt_add_of_pos_right _ hρ)
    have hdist (y : X) (v w : E) : (p y).1 v - (p y).1 w ≤ dist v w := by
      refine (le_abs_self _).trans (((p y).1.dist_le_opNorm v w).trans ?_)
      exact mul_le_of_le_one_left dist_nonneg (hp y).1
    have hdiff := hdist x b a
    rw [dist_comm b a] at hdiff
    have hnA : Continuous (fun y ↦ (p y).1 a) := hcoeff.clm_apply continuous_const
    have hnB : Continuous (fun y ↦ (p y).1 b) := hcoeff.clm_apply continuous_const
    filter_upwards [Metric.tendsto_nhds.mp hnA.continuousAt ρ hρ,
      Metric.tendsto_nhds.mp hnB.continuousAt ρ hρ, Metric.tendsto_nhds.mp hr.continuousAt ρ hρ,
      eventually_edist_closeds_lt (continuous_subtype_val.comp hA) x hρ,
      eventually_edist_closeds_lt (continuous_subtype_val.comp hB) x hρ]
      with y hEa hEb hR hAy hBy
    rw [edist_comm] at hAy hBy
    obtain ⟨a', ha', haa'⟩ := exists_dist_lt_of_edist_closeds_lt hAy ha
    obtain ⟨b', hb', hbb'⟩ := exists_dist_lt_of_edist_closeds_lt hBy hb
    have hnearA := hdist y a a'
    have hnearB := hdist y b' b
    rw [dist_comm b' b] at hnearB
    rw [Real.dist_eq, abs_lt] at hEa hEb hR ⊢
    have hrel : d x = 2 * r x := by dsimp [r]; ring
    dsimp [ρ] at *
    constructor <;> linarith [hEa.1, hEa.2, hEb.1, hEb.2, hR.1, hR.2,
      (hp y).2.1 a' ha', (hp y).2.2 b' hb', (hp x).2.1 a ha, (hp x).2.2 b hb]
  exact ⟨⟨p, hcoeff.prodMk hlevel⟩, hp, fun g hg ↦ ContinuousMap.ext (fun x ↦ huniq x (g x) (hg x))⟩

end UniformlyConvexDual

section OptimalMargin

private theorem normingFunctional_vanishes {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1)
    {x w : E} (hx : f x = ‖x‖) (hadd : ‖x + w‖ ≤ ‖x‖) (hsub : ‖x - w‖ ≤ ‖x‖) :
    f w = 0 := by
  have hle (v : E) : f v ≤ ‖v‖ := (le_abs_self _).trans
    ((f.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hf))
  have ha := (hle (x + w)).trans hadd
  have hs := (hle (x - w)).trans hsub
  rw [map_add, hx] at ha
  rw [map_sub, hx] at hs
  linarith

omit [NormedSpace ℝ E] in
private theorem setSeparationDistance_singleton (x y : E) :
    setSeparationDistance {x} {y} = dist x y := by
  refine le_antisymm ?_ ?_
  · exact (le_setSeparationDistance_iff (singleton_nonempty x) (singleton_nonempty y)).mp le_rfl
      x (mem_singleton _) y (mem_singleton _)
  · apply (le_setSeparationDistance_iff (singleton_nonempty x) (singleton_nonempty y)).mpr
    simp

private theorem normingFunctional_snd_eq_zero {f : StrongDual ℝ (ℝ × ℝ)} (hf : ‖f‖ ≤ 1)
    {z : ℝ} (hz : 0 < z) (heq : f (1 + z, 1) = ‖((1 + z, 1) : ℝ × ℝ)‖) :
    f (0, 1) = 0 := by
  have hx : ‖((1 + z, 1) : ℝ × ℝ)‖ = 1 + z := by
    change max ‖(1 + z : ℝ)‖ ‖(1 : ℝ)‖ = 1 + z
    rw [Real.norm_of_nonneg (by positivity), norm_one]
    exact max_eq_left (by linarith)
  have h₁ : ‖((1 + z, 1) : ℝ × ℝ) + (0, z)‖ ≤ ‖((1 + z, 1) : ℝ × ℝ)‖ := by
    rw [hx, Prod.norm_def]
    simp [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + z)]
  have h₂ : ‖((1 + z, 1) : ℝ × ℝ) - (0, z)‖ ≤ ‖((1 + z, 1) : ℝ × ℝ)‖ := by
    rw [hx, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
    apply max_le (abs_le.mpr ⟨by linarith, le_rfl⟩)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz' : f (0, z) = 0 := normingFunctional_vanishes hf heq h₁ h₂
  have hvec : (0, z) = z • ((0, 1) : ℝ × ℝ) := by simp [smul_eq_mul]
  rw [hvec, map_smul, smul_eq_mul] at hz'
  exact (mul_eq_zero.mp hz').resolve_left hz.ne'

private theorem normingFunctional_fst_eq_zero {f : StrongDual ℝ (ℝ × ℝ)} (hf : ‖f‖ ≤ 1)
    {z : ℝ} (hz : 0 < z) (heq : f (1, 1 + z) = ‖((1, 1 + z) : ℝ × ℝ)‖) :
    f (1, 0) = 0 := by
  let swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hswap (w : ℝ × ℝ) : ‖swap w‖ = ‖w‖ := max_comm _ _
  have hnorm : ‖f.comp swap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [ContinuousLinearMap.comp_apply, ← hswap w]
    exact f.le_of_opNorm_le hf _
  have heq' : (f.comp swap) (1 + z, 1) = ‖((1 + z, 1) : ℝ × ℝ)‖ :=
    heq.trans (hswap (1 + z, 1))
  exact normingFunctional_snd_eq_zero hnorm hz heq'

/-- The exact pointwise optimal margin can prevent continuous selection.
This holds even for a singleton moving continuously in the real plane with
the maximum norm, and another singleton fixed at zero. -/
theorem exists_singletonFamilies_no_optimal_affineSeparator :
    ∃ b : C(ℝ, ℝ × ℝ),
      (∀ t, 0 < setSeparationDistance {0} {b t}) ∧
      (∀ t, (affineSeparators {0} {b t} (setSeparationDistance {0} {b t} / 2)).Nonempty) ∧
      ¬ ∃ f : C(ℝ, StrongDual ℝ (ℝ × ℝ) × ℝ),
        ∀ t, f t ∈ affineSeparators {0} {b t} (setSeparationDistance {0} {b t} / 2) := by
  let b : C(ℝ, ℝ × ℝ) :=
    ⟨fun t ↦ (1 + max t 0, 1 + max (-t) 0),
      (continuous_const.add (continuous_id.max continuous_const)).prodMk
        (continuous_const.add (continuous_id.neg.max continuous_const))⟩
  have hb (t : ℝ) : b t ≠ 0 := by
    intro heq
    have hx : 1 + max t 0 = 0 := congrArg Prod.fst heq
    linarith [le_max_right t 0]
  have hd (t : ℝ) : setSeparationDistance {0} {b t} = ‖b t‖ := by
    rw [setSeparationDistance_singleton, dist_zero_left]
  have hpos (t : ℝ) : 0 < setSeparationDistance {0} {b t} := by
    rw [hd]
    exact norm_pos_iff.mpr (hb t)
  refine ⟨b, hpos, ?_, ?_⟩
  · intro t
    exact affineSeparators_nonempty_of_twice_margin_le (singleton_nonempty _) (singleton_nonempty _)
      (convex_singleton _) (convex_singleton _) (half_pos (hpos t)) (by linarith)
  rintro ⟨f, hf⟩
  have hnorming (t : ℝ) : (f t).1 (b t) = ‖b t‖ := by
    have hleft := (hf t).2.1 _ (mem_singleton (0 : ℝ × ℝ))
    have hright := (hf t).2.2 _ (mem_singleton (b t))
    rw [hd, map_zero] at hleft
    rw [hd] at hright
    have hnorm := (le_abs_self ((f t).1 (b t))).trans ((f t).1.le_of_opNorm_le (hf t).1 (b t))
    simp only [one_mul] at hnorm
    linarith
  have hright (t : ℝ) (ht : 0 < t) : (f t).1 (0, 1) = 0 := by
    have hb' : b t = (1 + t, 1) := by
      change (1 + max t 0, 1 + max (-t) 0) = _
      simp [max_eq_left ht.le, max_eq_right (neg_nonpos.mpr ht.le)]
    exact normingFunctional_snd_eq_zero (hf t).1 ht (hb' ▸ hnorming t)
  have hleft (t : ℝ) (ht : t < 0) : (f t).1 (1, 0) = 0 := by
    have hb' : b t = (1, 1 + -t) := by
      change (1 + max t 0, 1 + max (-t) 0) = _
      simp [max_eq_right ht.le, max_eq_left (neg_nonneg.mpr ht.le)]
    exact normingFunctional_fst_eq_zero (hf t).1 (neg_pos.mpr ht) (hb' ▸ hnorming t)
  have hclosed (w : ℝ × ℝ) : IsClosed {t | (f t).1 w = 0} :=
    isClosed_eq (f.continuous.fst.clm_apply continuous_const) continuous_const
  have h0right : (f 0).1 (0, 1) = 0 :=
    closure_minimal (s := Ioi (0 : ℝ)) (fun _ ht ↦ hright _ ht) (hclosed (0, 1)) (by rw [closure_Ioi]; exact self_mem_Ici)
  have h0left : (f 0).1 (1, 0) = 0 :=
    closure_minimal (s := Iio (0 : ℝ)) (fun _ ht ↦ hleft _ ht) (hclosed (1, 0)) (by rw [closure_Iio]; exact self_mem_Iic)
  have hb₀ : b 0 = (1, 1) := by simp [b]
  have h₀ := hnorming 0
  rw [hb₀, ← show ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) by simp, map_add, h0left,
    h0right, add_zero] at h₀
  have hn : ‖((1, 0) : ℝ × ℝ) + (0, 1)‖ = 1 := by simp [Prod.norm_def]
  exact zero_ne_one (h₀.trans hn)

end OptimalMargin

end UWCommons.MichaelSelections
