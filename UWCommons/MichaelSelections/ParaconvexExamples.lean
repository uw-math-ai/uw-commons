module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import UWCommons.MichaelSelections.ParaconvexSelections

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circular arcs and the letter U

In *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376, p. 373,
Example 1.1, Ernest Michael states that a circular arc subtending an
angle less than π is paraconvex and that its best paraconvexity constant
approaches one as the angle approaches π. Example 1.2 states that
an arc subtending an angle at least π and a U-shaped polygonal arc need
not be paraconvex. <https://doi.org/10.7146/math.scand.a-10583>

For the arc of the complex unit circle in `a ≤ re z`, with `0 < a < 1`,
the optimal constant is `sqrt ((1 - a) / (1 + a))`. The upper bound uses
radial projection. The midpoint of the endpoint chord proves optimality.
For `a ≤ 0`, the arc contains the antipodal pair `I` and `-I`. Their
midpoint is at unit distance from the arc. The endpoints of the U have
the same obstruction at their midpoint.

Michael also states that the examples are compact one-dimensional absolute
retracts. Every nondegenerate proper circular arc in this family is
homeomorphic to its compact interval of arguments. The U is homeomorphic
to a compact interval by tracing its three edges at unit speed. Consequently
both are absolute retracts, including when no paraconvexity bound below one
holds.
-/

public section

open Complex Filter Metric Set Topology

namespace UWCommons.MichaelSelections

/-- The portion of the complex unit circle on the right of a vertical line. -/
def unitCircleArc (a : ℝ) : Set ℂ := {z | ‖z‖ = 1 ∧ a ≤ z.re}

theorem isCompact_unitCircleArc (a : ℝ) : IsCompact (unitCircleArc a) := by
  apply (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
  · exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  · intro z hz
    exact mem_sphere_zero_iff_norm.mpr hz.1

/-- The arguments of a proper circular arc form the interval with endpoints
`-arccos a` and `arccos a`. This includes the singleton at `a = 1`. -/
noncomputable def unitCircleArcHomeomorphIcc {a : ℝ} (ha : -1 < a) (ha1 : a ≤ 1) :
    Icc (-Real.arccos a) (Real.arccos a) ≃ₜ unitCircleArc a := by
  let θ := Real.arccos a
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr ha
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hcos : Real.cos θ = a := Real.cos_arccos ha.le ha1
  have harg (t : ℝ) (ht : t ∈ Icc (-θ) θ) :
      Complex.arg (Circle.exp t : ℂ) = t :=
    Circle.arg_exp ((neg_lt_neg hθπ).trans_le ht.1) (ht.2.trans hθπ.le)
  have hforward (t : Icc (-θ) θ) : (Circle.exp t : ℂ) ∈ unitCircleArc a := by
    refine ⟨(Circle.exp t).norm_coe, ?_⟩
    have ht : |(t : ℝ)| ≤ θ := abs_le.mpr t.property
    have hp : Real.cos θ ≤ Real.cos |(t : ℝ)| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, ht.trans hθπ.le⟩ ⟨hθ0, hθπ.le⟩ ht
    rw [Real.cos_abs, hcos] at hp
    simpa [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos] using hp
  have hback (z : unitCircleArc a) : Complex.arg z ∈ Icc (-θ) θ := by
    have hz0 : (z : ℂ) ≠ 0 := by
      intro hz
      simpa [hz] using z.property.1
    have hcosz : a ≤ Real.cos |Complex.arg z| := by
      rw [Real.cos_abs, Complex.cos_arg hz0, z.property.1, div_one]
      exact z.property.2
    apply abs_le.mp
    refine (Real.strictAntiOn_cos.le_iff_ge ⟨hθ0, hθπ.le⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩).mp ?_
    rwa [hcos]
  let e : Icc (-θ) θ ≃ unitCircleArc a :=
    { toFun := fun t ↦ ⟨(Circle.exp t : ℂ), hforward t⟩
      invFun := fun z ↦ ⟨Complex.arg z, hback z⟩
      left_inv := fun t ↦ Subtype.ext (harg t t.property)
      right_inv := fun z ↦ Subtype.ext (congrArg (fun w : Circle ↦ (w : ℂ))
        (Circle.exp_arg ⟨z.val, mem_sphere_zero_iff_norm.mpr z.property.1⟩)) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_subtype_val)).subtype_mk _)

/-- Every nonempty proper circular arc is an absolute retract, as stated
for the circular examples in Michael's *Paraconvex Sets*, p. 373. -/
theorem isAbsoluteRetractForMetrizable_unitCircleArc {a : ℝ} (ha : -1 < a) (ha1 : a ≤ 1) :
    TopologicalSpace.IsAbsoluteRetractForMetrizable (unitCircleArc a) := by
  have hθ := Real.arccos_nonneg a
  have hne : (Icc (-Real.arccos a) (Real.arccos a)).Nonempty := ⟨0, neg_nonpos.mpr hθ, hθ⟩
  exact (TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex
    hne (convex_Icc _ _)).of_homeomorph (unitCircleArcHomeomorphIcc ha ha1)

private theorem complex_dist_sq (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem norm_sq_coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [dist_zero_right] using complex_dist_sq z 0

private theorem chord_midpoint_infDist_unitCircleArc {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    infDist (a : ℂ) (unitCircleArc a) = 1 - a := by
  have hone : (1 : ℂ) ∈ unitCircleArc a := by exact ⟨norm_one, by simpa⟩
  have hnorm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
  apply le_antisymm
  · refine (infDist_le_dist_of_mem hone).trans_eq ?_
    rw [← Complex.ofReal_one, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr ha1)]
    ring
  · refine (le_infDist ⟨1, hone⟩).mpr fun z hz ↦ ?_
    have hd := norm_sub_norm_le z (a : ℂ)
    rw [hz.1, hnorm, ← dist_eq_norm, dist_comm] at hd
    exact hd

private theorem hull_circle_ball_sq_bound {a r : ℝ} {c z : ℂ}
    (hr : 0 ≤ r) (hz : z ∈ convexHull ℝ (unitCircleArc a ∩ ball c r)) :
    1 - ‖z‖ ^ 2 ≤ r ^ 2 := by
  let L : ℂ →ₗ[ℝ] ℝ := c.re • Complex.reLm + c.im • Complex.imLm
  let k := (1 + ‖c‖ ^ 2 - r ^ 2) / 2
  have hL (w : ℂ) : L w = w.re * c.re + w.im * c.im := by
    simp [L, mul_comm]
  have hidentity (w : ℂ) : dist w c ^ 2 = ‖w‖ ^ 2 + ‖c‖ ^ 2 - 2 * L w := by
    rw [complex_dist_sq, norm_sq_coordinates w, norm_sq_coordinates c, hL]
    ring
  have hsub : unitCircleArc a ∩ ball c r ⊆ L ⁻¹' Ioi k := by
    intro w hw
    change k < L w
    have hd := (sq_lt_sq₀ dist_nonneg hr).mpr (mem_ball.mp hw.2)
    rw [hidentity, hw.1.1] at hd
    dsimp [k]
    linarith
  have hzL : k < L z := convexHull_min hsub ((convex_Ioi k).linear_preimage L) hz
  have hsq : 0 ≤ dist z c ^ 2 := sq_nonneg _
  rw [hidentity] at hsq
  dsimp [k] at hzL
  linarith

private theorem infDist_arc_le_of_re {a : ℝ} {z : ℂ}
    (ha : 0 < a) (hz : a ≤ z.re) (hnorm : ‖z‖ ≤ 1) :
    infDist z (unitCircleArc a) ≤ 1 - ‖z‖ := by
  have hnormPos : 0 < ‖z‖ := ha.trans_le (hz.trans ((le_abs_self _).trans (abs_re_le_norm _)))
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ unitCircleArc a := by
    refine ⟨?_, ?_⟩
    · change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnormPos.le), inv_mul_cancel₀ hnormPos.ne']
    · have hre : w.re = z.re / ‖z‖ := by
        rw [show w = ‖z‖⁻¹ • z from rfl, Complex.real_smul, Complex.re_ofReal_mul, mul_comm,
          ← div_eq_mul_inv]
      rw [hre, le_div_iff₀ hnormPos]
      exact (mul_le_of_le_one_right ha.le hnorm).trans hz
  refine (infDist_le_dist_of_mem hw).trans_eq ?_
  rw [dist_comm, dist_eq_norm]
  change ‖‖z‖⁻¹ • z - z‖ = _
  have heq : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by rw [sub_smul, one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hnormPos).mpr hnorm)),
    sub_mul, inv_mul_cancel₀ hnormPos.ne', one_mul]

/-- The upper bound for the optimal paraconvexity constant of a minor
circular arc. -/
theorem isParaconvex_unitCircleArc {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsParaconvex (Real.sqrt ((1 - a) / (1 + a))) (unitCircleArc a) := by
  intro c r h z hz
  have hr := nonempty_ball.mp (h.mono inter_subset_right)
  have haz : a ≤ z.re := convexHull_min
    (show unitCircleArc a ∩ ball c r ⊆ Complex.reLm ⁻¹' Ici a from fun _ hw ↦ hw.1.2)
    ((convex_Ici a).linear_preimage Complex.reLm) hz
  have hza : a ≤ ‖z‖ := haz.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (convexHull_min
    (show unitCircleArc a ∩ ball c r ⊆ closedBall 0 1 from
      fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.1.1.le)
    (convex_closedBall 0 1) hz)
  refine (infDist_arc_le_of_re ha haz hz1).trans (le_of_sq_le_sq ?_ (by positivity))
  have hvar := hull_circle_ball_sq_bound hr.le hz
  have hratio : (1 - ‖z‖) / (1 + ‖z‖) ≤ (1 - a) / (1 + a) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hratio0 : 0 ≤ (1 - ‖z‖) / (1 + ‖z‖) := div_nonneg (sub_nonneg.mpr hz1) (by positivity)
  have haRatio0 : 0 ≤ (1 - a) / (1 + a) := div_nonneg (sub_nonneg.mpr ha1) (by positivity)
  calc
    (1 - ‖z‖) ^ 2 = (1 - ‖z‖) / (1 + ‖z‖) * (1 - ‖z‖ ^ 2) := by
      field_simp
      ring
    _ ≤ (1 - a) / (1 + a) * r ^ 2 := mul_le_mul hratio hvar (by nlinarith) haRatio0
    _ = (Real.sqrt ((1 - a) / (1 + a)) * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt haRatio0]

/-- The midpoint of two points on the boundary of a ball gives a lower
bound for the paraconvexity constant by letting the radius decrease. -/
theorem infDist_le_mul_of_midpoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {α r : ℝ} {x y : E}
    (hx : x ∈ S) (hy : y ∈ S)
    (hx' : dist x (midpoint ℝ x y) ≤ r) (hy' : dist y (midpoint ℝ x y) ≤ r)
    (hS : IsParaconvex α S) :
    infDist (midpoint ℝ x y) S ≤ α * r := by
  apply le_mul_of_forall_lt₀
  intro β hβ s hs
  let c := midpoint ℝ x y
  have hxball : x ∈ S ∩ ball c s := ⟨hx, mem_ball.mpr (hx'.trans_lt hs)⟩
  have hyball : y ∈ S ∩ ball c s := ⟨hy, mem_ball.mpr (hy'.trans_lt hs)⟩
  have hc : c ∈ convexHull ℝ (S ∩ ball c s) :=
    (convex_convexHull _ _).midpoint_mem (subset_convexHull ℝ _ hxball) (subset_convexHull ℝ _ hyball)
  have hs0 := nonempty_ball.mp ⟨x, hxball.2⟩
  exact (hS c s ⟨x, hxball⟩ c hc).trans (mul_le_mul_of_nonneg_right hβ.le hs0.le)

/-- For the short circular arc the best constant is attained, and the
midpoint of the chord between the arc's endpoints realizes its lower bound. -/
theorem isParaconvex_unitCircleArc_iff {a α : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsParaconvex α (unitCircleArc a) ↔ Real.sqrt ((1 - a) / (1 + a)) ≤ α := by
  constructor
  · intro h
    have haSq : 0 < 1 - a ^ 2 := by nlinarith
    let b := Real.sqrt (1 - a ^ 2)
    let x : ℂ := ⟨a, b⟩
    let y : ℂ := ⟨a, -b⟩
    have hb : 0 < b := Real.sqrt_pos_of_pos haSq
    have hbSq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt haSq.le
    have hnorm {z : ℂ} (hRe : z.re = a) (hIm : z.im ^ 2 = b ^ 2) : ‖z‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_sq_coordinates, hRe, hIm, hbSq]
      ring
    have hx : x ∈ unitCircleArc a := ⟨hnorm rfl rfl, le_rfl⟩
    have hy : y ∈ unitCircleArc a := ⟨hnorm rfl (neg_sq _), le_rfl⟩
    have hm : midpoint ℝ x y = (a : ℂ) := by
      apply Complex.ext
      · simp [midpoint_eq_smul_add, x, y]
        ring
      · simp [midpoint_eq_smul_add, x, y]
    have hdist (z : ℂ) (hre : z.re = a) (him : z.im ^ 2 = b ^ 2) : dist z (a : ℂ) ≤ b := by
      apply le_of_sq_le_sq _ hb.le
      simp [complex_dist_sq, hre, him]
    have hd := infDist_le_mul_of_midpoint hx hy
      (hm ▸ hdist x rfl rfl) (hm ▸ hdist y rfl (neg_sq _)) h
    rw [hm, chord_midpoint_infDist_unitCircleArc ha.le ha1.le] at hd
    have hα0 : 0 ≤ α := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr ha1.le).trans hd) hb
    apply le_of_sq_le_sq _ hα0
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity : 0 < 1 + a)]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha1)
    calc
      (1 - a) * (1 - a) = (1 - a) ^ 2 := by ring
      _ ≤ (α * b) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) hd 2
      _ = α ^ 2 * (1 + a) * (1 - a) := by rw [mul_pow, hbSq]; ring
  · intro h c r hr z hz
    apply (isParaconvex_unitCircleArc ha ha1.le c r hr z hz).trans
    exact mul_le_mul_of_nonneg_right h (nonempty_ball.mp (hr.mono inter_subset_right)).le

/-- The best constants tend to one as the arc grows to a semicircle. -/
theorem tendsto_unitCircleArc_paraconvexity :
    Filter.Tendsto (fun a : ℝ ↦ Real.sqrt ((1 - a) / (1 + a))) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun a : ℝ ↦ Real.sqrt ((1 - a) / (1 + a))) 0 :=
    Real.continuous_sqrt.continuousAt.comp (f := fun a : ℝ ↦ (1 - a) / (1 + a))
      ((continuous_const.sub continuous_id).continuousAt.div
        (continuous_const.add continuous_id).continuousAt (by norm_num))
  simpa using h.tendsto.mono_left
    (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)

/-- A semicircle and every longer arc fails the bound for every `α < 1`.
The antipodal endpoints of the semicircle already suffice. -/
theorem not_isParaconvex_unitCircleArc_of_nonpos {a α : ℝ} (ha : a ≤ 0) (hα : α < 1) :
    ¬ IsParaconvex α (unitCircleArc a) := by
  intro h
  have hI : (I : ℂ) ∈ unitCircleArc a := ⟨norm_I, by simpa⟩
  have hnI : -I ∈ unitCircleArc a := ⟨by simp, by simpa⟩
  have hm : midpoint ℝ (I : ℂ) (-I) = 0 := by simp [midpoint_eq_smul_add]
  have hI' : dist I (midpoint ℝ I (-I)) ≤ 1 := by simp [hm]
  have hnI' : dist (-I) (midpoint ℝ I (-I)) ≤ 1 := by simp [hm]
  have hd := infDist_le_mul_of_midpoint hI hnI hI' hnI' h
  have hdist : 1 ≤ infDist (0 : ℂ) (unitCircleArc a) :=
    (le_infDist ⟨I, hI⟩).mpr fun z hz ↦ by simpa [dist_zero_left] using hz.1.ge
  rw [hm, mul_one] at hd
  exact hα.not_ge (hdist.trans hd)

/-- A U-shaped polygonal arc with tips at `-1` and `1` and its
horizontal edge at height two. -/
def letterU : Set ℂ :=
  {z | z.re ∈ Icc (-1) 1 ∧ z.im ∈ Icc 0 2 ∧ (z.re = -1 ∨ z.re = 1 ∨ z.im = 2)}

theorem isCompact_letterU : IsCompact letterU := by
  apply (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
  · exact ((isClosed_Icc.preimage Complex.continuous_re).inter
      ((isClosed_Icc.preimage Complex.continuous_im).inter
        ((isClosed_eq Complex.continuous_re continuous_const).union
          ((isClosed_eq Complex.continuous_re continuous_const).union
            (isClosed_eq Complex.continuous_im continuous_const)))))
  · intro z hz
    apply mem_closedBall_zero_iff.mpr
    exact (norm_le_abs_re_add_abs_im z).trans
      (by linarith [abs_le.mpr hz.1, abs_of_nonneg hz.2.1.1, hz.2.1.2])

/-- Trace the left edge, the top, and the right edge of the U consecutively
at unit speed for `-3 ≤ t ≤ 3`. -/
private noncomputable def traceLetterU (t : ℝ) : ℂ :=
  ⟨max (-1) (min 1 t), min 2 (3 - |t|)⟩

private theorem traceLetterU_of_le {t : ℝ} (ht : t ≤ -1) :
    traceLetterU t = ⟨-1, 3 + t⟩ := by
  have hneg := ht.trans (by norm_num : (-1 : ℝ) ≤ 0)
  simp [traceLetterU, min_eq_right (ht.trans (by norm_num : (-1 : ℝ) ≤ 1)),
    max_eq_left ht, abs_of_nonpos hneg, min_eq_right (show 3 + t ≤ 2 by linarith)]

private theorem traceLetterU_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    traceLetterU t = ⟨t, 2⟩ := by
  simp [traceLetterU, min_eq_right ht.2, max_eq_right ht.1,
    min_eq_left (show 2 ≤ 3 - |t| by linarith [abs_le.mpr ht])]

private theorem traceLetterU_of_ge {t : ℝ} (ht : 1 ≤ t) :
    traceLetterU t = ⟨1, 3 - t⟩ := by
  simp [traceLetterU, min_eq_left ht, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans ht),
    min_eq_right (show 3 - t ≤ 2 by linarith)]

/-- The U-shape of Example 1.2 is a polygonal arc with three edges. -/
noncomputable def letterUHomeomorphIcc : Icc (-3 : ℝ) 3 ≃ₜ letterU := by
  have htrace (t : Icc (-3 : ℝ) 3) : traceLetterU t ∈ letterU := by
    obtain ⟨htlo, hthi⟩ := t.property
    by_cases hleft : (t : ℝ) ≤ -1
    · rw [traceLetterU_of_le hleft]
      exact ⟨⟨le_rfl, by norm_num⟩, ⟨by change 0 ≤ 3 + (t : ℝ); linarith,
        by change 3 + (t : ℝ) ≤ 2; linarith⟩, Or.inl rfl⟩
    by_cases hright : 1 ≤ (t : ℝ)
    · rw [traceLetterU_of_ge hright]
      exact ⟨⟨by norm_num, le_rfl⟩, ⟨by change 0 ≤ 3 - (t : ℝ); linarith,
        by change 3 - (t : ℝ) ≤ 2; linarith⟩, Or.inr (Or.inl rfl)⟩
    have ht : (t : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hleft, le_of_not_ge hright⟩
    rw [traceLetterU_of_mem_Icc ht]
    exact ⟨ht, ⟨by norm_num, le_rfl⟩, Or.inr (Or.inr rfl)⟩
  let arcLength (z : ℂ) := z.re * (3 - z.im)
  have hlen (z : letterU) : arcLength z ∈ Icc (-3 : ℝ) 3 := by
    have hz := z.property
    apply abs_le.mp
    change |z.val.re * (3 - z.val.im)| ≤ 3
    rw [abs_mul, abs_of_nonneg (by linarith [hz.2.1.2] : 0 ≤ 3 - z.val.im)]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hz.1) (by linarith [hz.2.1.2])).trans
      (by linarith [hz.2.1.1])
  let e : Icc (-3 : ℝ) 3 ≃ letterU :=
    { toFun := fun t ↦ ⟨traceLetterU t, htrace t⟩
      invFun := fun z ↦ ⟨arcLength z, hlen z⟩
      left_inv := fun t ↦ Subtype.ext (show arcLength (traceLetterU t) = t by
        by_cases hleft : (t : ℝ) ≤ -1
        · rw [traceLetterU_of_le hleft]
          simp [arcLength]
        by_cases hright : 1 ≤ (t : ℝ)
        · rw [traceLetterU_of_ge hright]
          simp [arcLength]
        rw [traceLetterU_of_mem_Icc ⟨le_of_not_ge hleft, le_of_not_ge hright⟩]
        norm_num [arcLength])
      right_inv := fun z ↦ Subtype.ext (show traceLetterU (arcLength z) = z by
        have hzim := z.property.2.1
        rcases z.property.2.2 with hl | hr | ht
        · have he : arcLength z = z.val.im - 3 := by simp [arcLength, hl]
          rw [he, traceLetterU_of_le (by linarith [hzim.2])]
          exact Complex.ext hl.symm (by dsimp; ring)
        · have he : arcLength z = 3 - z.val.im := by simp [arcLength, hr]
          rw [he, traceLetterU_of_ge (by linarith [hzim.2])]
          exact Complex.ext hr.symm (by dsimp; ring)
        · have he : arcLength z = z.val.re := by norm_num [arcLength, ht]
          rw [he, traceLetterU_of_mem_Icc z.property.1]
          exact Complex.ext rfl ht.symm) }
  have hcont : Continuous traceLetterU := by
    change Continuous (fun t : ℝ ↦ Complex.equivRealProdCLM.symm
      (max (-1) (min 1 t), min 2 (3 - |t|)))
    fun_prop
  exact hcont.comp continuous_subtype_val |>.subtype_mk htrace |>.homeoOfEquivCompactToT2 (f := e)

/-- The U is an absolute retract for metrizable spaces, even though its
midpoint obstruction rules out paraconvexity below one. -/
theorem isAbsoluteRetractForMetrizable_letterU :
    TopologicalSpace.IsAbsoluteRetractForMetrizable letterU :=
  (TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex
    ⟨0, by norm_num⟩ (convex_Icc (-3) 3)).of_homeomorph letterUHomeomorphIcc

/-- Michael's U-shaped arc fails every paraconvexity bound below one. -/
theorem not_isParaconvex_letterU {α : ℝ} (hα : α < 1) : ¬ IsParaconvex α letterU := by
  intro h
  have hx : (-1 : ℂ) ∈ letterU := by norm_num [letterU]
  have hy : (1 : ℂ) ∈ letterU := by norm_num [letterU]
  have hm : midpoint ℝ (-1 : ℂ) 1 = 0 := by simp [midpoint_eq_smul_add]
  have hx' : dist (-1 : ℂ) (midpoint ℝ (-1 : ℂ) 1) ≤ 1 := by simp [hm]
  have hy' : dist (1 : ℂ) (midpoint ℝ (-1 : ℂ) 1) ≤ 1 := by simp [hm]
  have hd := infDist_le_mul_of_midpoint hx hy hx' hy' h
  have hdist : 1 ≤ infDist (0 : ℂ) letterU := by
    refine (le_infDist ⟨1, hy⟩).mpr fun z hz ↦ ?_
    rw [dist_zero_left]
    rcases hz.2.2 with hleft | hright | hbase
    · simpa [hleft] using abs_re_le_norm z
    · simpa [hright] using abs_re_le_norm z
    · exact (by norm_num : (1 : ℝ) ≤ |2|).trans (hbase ▸ abs_im_le_norm z)
  rw [hm, mul_one] at hd
  exact hα.not_ge (hdist.trans hd)

end UWCommons.MichaelSelections
