module

public import UWCommons.MichaelSelections.HausdorffSelections
public import UWCommons.MichaelSelections.OperatorFamilySections
public import Mathlib.Analysis.Convex.Uniform
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Topology.Hyperspace.Wijsman

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Continuous exact nearest-point selections

Let `X` be a topological space, `E` a uniformly convex real Banach space,
and `F` a lower hemicontinuous correspondence from `X` to `E` with
nonempty closed convex fibers. Given a continuous center `c : X → E`,
there is a continuous selection `p` with
`dist (c x) (p x) = Metric.infDist (c x) (F x)` for every `x` if and
only if the distance to the fibers is continuous. The selection is
unique, so it retains any prescribed family of exact nearest points. In
particular, there is a jointly continuous projection in the point and the
nonempty closed convex set. For such families, joint continuity of the
nearest-point projection characterizes continuity in the Wijsman topology,
which tests distances to fixed points. A closed-subspace
quotient of a uniformly convex Banach space has a unique continuous
homogeneous section preserving the quotient norm.

These conclusions strengthen the moving-ball selection consequence of
Proposition 2.5 and Theorem 3.2″ and the homogeneous right inverse of
Proposition 7.2 of Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.
Uniform convexity makes the diameters of the near-minimizer sets tend to
zero, uniformly for bounded distances. This controls the limit at exact
minimizers. The construction reuses Mathlib's uniform convexity estimate and
PaperLib's best-approximation predicate.
-/

public section

open Set Filter Topology TopologicalSpace

namespace UWCommons.MichaelSelections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

/-- When the distance to a convex set is at most `R`, any two points whose
distances are within a sufficiently small additive error of the infimum are
within `ε` of one another. The choice of error depends only on `R` and `ε`. -/
theorem exists_near_minimizer_dist_lt {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ (c : E) (D : Set E), Convex ℝ D →
      Metric.infDist c D ≤ R → ∀ y ∈ D, ∀ z ∈ D,
      dist c y ≤ Metric.infDist c D + η →
      dist c z ≤ Metric.infDist c D + η → dist y z < ε := by
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub E
    (div_pos hε (by linarith : 0 < R + 1))
  let η := min 1 (δ * ε / 8)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hηle : η ≤ 1 := min_le_left _ _
  refine ⟨η, ⟨hη, hηle⟩, fun c D hD hdist y hy z hz hcy hcz ↦ ?_⟩
  by_contra! hsep
  let d := Metric.infDist c D
  let r := d + η
  let u := y - c
  let v := z - c
  have hr : 0 < r := add_pos_of_nonneg_of_pos Metric.infDist_nonneg hη
  have hrR : r ≤ R + 1 := add_le_add hdist hηle
  have hu : ‖u‖ ≤ r := by simpa only [u, ← dist_eq_norm, dist_comm y c] using hcy
  have hv : ‖v‖ ≤ r := by simpa only [v, ← dist_eq_norm, dist_comm z c] using hcz
  have huv : u - v = y - z := by dsimp only [u, v]; abel
  have hsep' : ε ≤ ‖u - v‖ := by rwa [huv, ← dist_eq_norm]
  have htwo : ε ≤ 2 * r := by
    have h := hsep'.trans ((norm_sub_le u v).trans (add_le_add hu hv))
    linarith
  have hscaled (w : E) : ‖r⁻¹ • w‖ = ‖w‖ / r := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
  have hnorm : ‖r⁻¹ • u + r⁻¹ • v‖ ≤ 2 - δ := by
    apply hUC
    · rw [hscaled, div_le_one hr]
      exact hu
    · rw [hscaled, div_le_one hr]
      exact hv
    · rw [← smul_sub, hscaled]
      have hbound : ε / (R + 1) ≤ ε / r :=
        (div_le_div_iff_of_pos_left hε (by linarith : 0 < R + 1) hr).mpr hrR
      exact hbound.trans (div_le_div_of_nonneg_right hsep' hr.le)
  rw [← smul_add, hscaled, div_le_iff₀ hr] at hnorm
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ D :=
    hD hy hz (by norm_num) (by norm_num) (by norm_num)
  have hmid' : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z - c = (1 / 2 : ℝ) • (u + v) := by
    dsimp only [u, v]
    simp only [smul_add, smul_sub]
    rw [sub_add_sub_comm, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hdmin := Metric.infDist_le_dist_of_mem (x := c) hmid
  rw [dist_comm, dist_eq_norm, hmid', norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdmin
  have hδr : δ * ε ≤ δ * (2 * r) := mul_le_mul_of_nonneg_left htwo hδ.le
  have hηδ : η ≤ δ * ε / 8 := min_le_right _ _
  have hδε : 0 < δ * ε := mul_pos hδ hε
  change d ≤ _ at hdmin
  dsimp only [r] at hnorm hδr
  nlinarith

/-- Every nonempty closed convex subset of a uniformly convex Banach space
has a unique nearest point to each center. -/
theorem isChebyshev_of_closed_convex_uniformConvex [CompleteSpace E]
    {D : Set E} (hne : D.Nonempty) (hclosed : IsClosed D) (hD : Convex ℝ D) :
    NormedSpace.IsChebyshev D := by
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply (NormedSpace.isChebyshev_iff_isProximinal_of_convex hD).mpr
  intro c
  let d := Metric.infDist c D
  have happ (n : ℕ) : ∃ y ∈ D, dist c y < d + 1 / ((n : ℝ) + 1) :=
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ (hpos n))
  choose y hy hdy using happ
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨η, hη, hdiam⟩ :=
      exists_near_minimizer_dist_lt (E := E) hε (R := d) Metric.infDist_nonneg
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη.1))
    exact ⟨N, fun m hm n hn ↦ hdiam c D hD le_rfl (y m) (hy m) (y n) (hy n)
      ((hdy m).le.trans (add_le_add_right (hN m hm).le d))
      ((hdy n).le.trans (add_le_add_right (hN n hn).le d))⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpD : p ∈ D := hclosed.mem_of_tendsto hp (Eventually.of_forall hy)
  have hpd : dist c p ≤ d :=
    le_of_tendsto_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hp)
      (by simpa using tendsto_const_nhds.add hlim) (Eventually.of_forall fun n ↦ (hdy n).le)
  exact ⟨p, hpD, hpd.antisymm (Metric.infDist_le_dist_of_mem hpD)⟩

section Centers

variable {X : Type*} [TopologicalSpace X] [CompleteSpace E]
  {F : X → Set E} {c : C(X, E)}

/-- A lower hemicontinuous family of nonempty closed convex sets has a unique
continuous exact nearest-point selection about the given continuous center
exactly when its distance to that center is continuous. -/
theorem continuous_infDist_iff_existsUnique_nearestSelection
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) :
    Continuous (fun x ↦ Metric.infDist (c x) (F x)) ↔
      ∃! p : C(X, E), ∀ x, p x ∈ NormedSpace.metricProjSet (F x) (c x) := by
  let hCheb (x : X) :=
    isChebyshev_of_closed_convex_uniformConvex (hne x) (hclosed x) (hconv x)
  constructor
  · intro hd
    let d (x : X) := Metric.infDist (c x) (F x)
    let p (x : X) := NormedSpace.chebyshevProj (hCheb x) (c x)
    have hp (x : X) : p x ∈ F x ∧ dist (c x) (p x) = d x :=
      NormedSpace.chebyshevProj_mem_metricProjSet (hCheb x) (c x)
    have hpc : Continuous p := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hdx0 : 0 ≤ d x := Metric.infDist_nonneg
      obtain ⟨η, hη, hdiam⟩ := exists_near_minimizer_dist_lt (E := E)
        (half_pos hε) (R := d x + 1) (by linarith)
      have hη₄ : 0 < η / 4 := div_pos hη.1 (by norm_num)
      have hcEv : ∀ᶠ t in 𝓝 x, dist (c t) (c x) < η / 4 :=
        Metric.tendsto_nhds.mp c.continuous.continuousAt _ hη₄
      have hdEv : ∀ᶠ t in 𝓝 x, dist (d t) (d x) < η / 4 :=
        Metric.tendsto_nhds.mp hd.continuousAt _ hη₄
      have hFopen := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF
        (Metric.ball (p x) (min (η / 4) (ε / 2))) Metric.isOpen_ball
      have hFEv := hFopen.mem_nhds
        ⟨p x, (hp x).1, Metric.mem_ball_self (lt_min hη₄ (half_pos hε))⟩
      filter_upwards [hcEv, hdEv, hFEv] with t hct hdt ht
      rcases ht with ⟨z, hz, hzx⟩
      have hzx' := Metric.mem_ball.mp hzx
      have hzxη : dist z (p x) < η / 4 := hzx'.trans_le (min_le_left _ _)
      have hzxε : dist z (p x) < ε / 2 := hzx'.trans_le (min_le_right _ _)
      have hdx : d x < d t + η / 4 := by
        have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hdt)).1
        linarith
      have hdtR : d t ≤ d x + 1 := by
        have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hdt)).2
        linarith [hη.2]
      have hcz : dist (c t) z ≤ d t + η := by
        have h₁ := dist_triangle (c t) (c x) z
        have h₂ := dist_triangle_right (c x) z (p x)
        rw [(hp x).2] at h₂
        linarith
      have hnear := hdiam (c t) (F t) (hconv t) hdtR (p t) (hp t).1 z hz
        (by rw [(hp t).2]; linarith [hη.1]) hcz
      exact (dist_triangle (p t) z (p x)).trans_lt (by linarith)
    refine ⟨⟨p, hpc⟩, hp, fun q hq ↦ ContinuousMap.ext fun x ↦ ?_⟩
    exact (NormedSpace.eq_chebyshevProj_iff (hCheb x)).mpr (hq x)
  · rintro ⟨p, hp, _⟩
    exact (c.continuous.dist p.continuous).congr fun x ↦ (hp x).2

end Centers

section Hausdorff

variable [CompleteSpace E]

/-- Joint continuity of exact projection for the Hausdorff topology,
including for unbounded closed convex sets. -/
theorem existsUnique_nearest_HausdorffClosedConvex :
    ∃! p : C(E × HausdorffClosedConvex E, E), ∀ q,
      p q ∈ NormedSpace.metricProjSet (q.2.val : Set E) q.1 :=
  (continuous_infDist_iff_existsUnique_nearestSelection
    (c := ⟨Prod.fst, continuous_fst⟩)
    (lowerHemicontinuous_coe_closeds.comp (continuous_subtype_val.comp continuous_snd))
    (fun q ↦ q.2.property.1) (fun q ↦ q.2.val.isClosed) (fun q ↦ q.2.property.2)).mp
    continuous_infDist_HausdorffClosedConvex

end Hausdorff

section Wijsman

variable {X : Type*} [TopologicalSpace X] [CompleteSpace E]

/-- For families of nonempty closed convex sets in a uniformly convex
Banach space, Wijsman continuity is equivalent to joint continuity of the
exact nearest point in the parameter and center. -/
theorem continuous_wijsman_iff_existsUnique_nearest {F : X → NonemptyCloseds E}
    (hconv : ∀ x, Convex ℝ (F x : Set E)) :
    Continuous[inferInstance, PaperLib.TopologicalSpace.NonemptyCloseds.wijsman E] F ↔
      ∃! p : C(X × E, E), ∀ q,
        p q ∈ NormedSpace.metricProjSet (F q.1 : Set E) q.2 := by
  rw [PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_iff]
  constructor
  · intro hdist
    have hF := (lowerHemicontinuous_of_continuous_infDist
      (fun x ↦ (F x).nonempty) hdist).comp (continuous_fst : Continuous (Prod.fst : X × E → X))
    have hcont : Continuous (fun q : X × E ↦ Metric.infDist q.2 (F q.1 : Set E)) :=
      continuous_infDist_prod_iff.mpr hdist
    exact (continuous_infDist_iff_existsUnique_nearestSelection
      (c := ⟨Prod.snd, continuous_snd⟩) hF
      (fun q ↦ (F q.1).nonempty) (fun q ↦ (F q.1).isClosed) (fun q ↦ hconv q.1)).mp hcont
  · rintro ⟨p, hp, _⟩ y
    exact (continuous_const.dist (p.continuous.comp (continuous_id.prodMk continuous_const))).congr
      fun x ↦ (hp (x, y)).2

end Wijsman

section Quotient

variable (S : Submodule ℝ E) [IsClosed (S : Set E)]

omit [UniformConvexSpace E] in
private theorem infDist_zero_mkQL_preimage (y : E ⧸ S) :
    Metric.infDist 0 (S.mkQL ⁻¹' {y}) = ‖y‖ := by
  have hne : (S.mkQL ⁻¹' {y}).Nonempty := S.mkQ_surjective y
  apply le_antisymm
  · by_contra! hlt
    let ε := (Metric.infDist 0 (S.mkQL ⁻¹' {y}) - ‖y‖) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨z, hz, hnorm⟩ := Submodule.Quotient.norm_mk_lt y hε
    have hz' : z ∈ S.mkQL ⁻¹' {y} := hz
    have hdist := Metric.infDist_le_dist_of_mem (x := (0 : E)) hz'
    rw [dist_zero_left] at hdist
    dsimp only [ε] at hnorm
    linarith
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    have hq : S.mkQL z = y := hz
    rw [← hq, dist_zero_left]
    exact Submodule.Quotient.norm_mk_le S z

/-- The quotient of a uniformly convex real Banach space by a closed
subspace has a unique norm-preserving section. This section is continuous
and real homogeneous, so Proposition 7.2 holds with the exact quotient norm
in this case. -/
theorem exists_homogeneous_section_mkQL_norm_eq [CompleteSpace E] :
    ∃ f : C(E ⧸ S, E), Function.RightInverse f S.mkQL ∧
      (∀ (a : ℝ) (y : E ⧸ S), f (a • y) = a • f y) ∧
      (∀ y, ‖f y‖ = ‖y‖) ∧
      ∀ x : E, ‖x‖ = ‖S.mkQL x‖ → f (S.mkQL x) = x := by
  let F (y : E ⧸ S) : Set E := S.mkQL ⁻¹' {y}
  have hF : LowerHemicontinuous F := isOpenMap_iff_lowerHemicontinuous.mp S.isOpenMap_mkQ
  have hne (y : E ⧸ S) : (F y).Nonempty := S.mkQ_surjective y
  have hc (y : E ⧸ S) : IsClosed (F y) := isClosed_singleton.preimage S.mkQL.continuous
  have hconv (y : E ⧸ S) : Convex ℝ (F y) :=
    (convex_singleton y).linear_preimage S.mkQL.toLinearMap
  have hd : Continuous (fun y : E ⧸ S ↦ Metric.infDist (0 : E) (F y)) :=
    continuous_norm.congr fun y ↦ (infDist_zero_mkQL_preimage S y).symm
  obtain ⟨f, hf, _⟩ := (continuous_infDist_iff_existsUnique_nearestSelection
    (c := ContinuousMap.const _ (0 : E)) hF hne hc hconv).mp hd
  have hq (y : E ⧸ S) : S.mkQL (f y) = y := (hf y).1
  have hnorm (y : E ⧸ S) : ‖f y‖ = ‖y‖ := by
    simpa only [ContinuousMap.const_apply, dist_zero_left, F, infDist_zero_mkQL_preimage]
      using (hf y).2
  have hfix (x : E) (hx : ‖x‖ = ‖S.mkQL x‖) : f (S.mkQL x) = x := by
    have hbest : x ∈ NormedSpace.metricProjSet (F (S.mkQL x)) (0 : E) := by
      exact ⟨rfl, by simpa only [dist_zero_left, F, infDist_zero_mkQL_preimage] using hx⟩
    exact NormedSpace.subsingleton_metricProjSet_of_convex (hconv (S.mkQL x)) 0
      (hf (S.mkQL x)) hbest
  refine ⟨f, hq, fun a y ↦ ?_, hnorm, hfix⟩
  have hxy : S.mkQL (a • f y) = a • y := by rw [map_smul, hq]
  simpa only [hxy] using hfix (a • f y) (by rw [hxy, norm_smul, norm_smul, hnorm])

end Quotient

section OperatorFamily

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [CompleteSpace E]

/-- A real Banach surjection from a uniformly convex space has a unique
minimum-norm preimage of each vector. The choice is jointly continuous in
the surjection and the vector, and homogeneous in the vector. -/
theorem existsUnique_homogeneous_minNorm_operator_preimage :
    ∃! f : C(SurjectiveOperators E Y × Y, E),
      (∀ p, f p ∈ operatorFiber p ∧ ‖f p‖ = operatorPreimageNorm p) ∧
      ∀ (T : SurjectiveOperators E Y) (a : ℝ) (y : Y), f (T, a • y) = a • f (T, y) := by
  obtain ⟨f, hf, huniq⟩ := (continuous_infDist_iff_existsUnique_nearestSelection
    (c := ContinuousMap.const (SurjectiveOperators E Y × Y) (0 : E))
    lowerHemicontinuous_operatorFiber
    operatorFiber_nonempty operatorFiber_isClosed operatorFiber_convex).mp
    continuous_operatorPreimageNorm
  have hfn (p : SurjectiveOperators E Y × Y) : ‖f p‖ = operatorPreimageNorm p := by
    simpa only [ContinuousMap.const_apply, dist_zero_left, operatorPreimageNorm] using (hf p).2
  have hmin {p : SurjectiveOperators E Y × Y} {z : E}
      (hz : z ∈ operatorFiber p) (hn : ‖z‖ = operatorPreimageNorm p) :
      z ∈ NormedSpace.metricProjSet (operatorFiber p) (0 : E) :=
    ⟨hz, by simpa only [dist_zero_left, operatorPreimageNorm] using hn⟩
  refine ⟨f, ⟨fun p ↦ ⟨(hf p).1, hfn p⟩, ?_⟩, fun g hg ↦ huniq g fun p ↦
    hmin (hg.1 p).1 (hg.1 p).2⟩
  intro T a y
  apply NormedSpace.subsingleton_metricProjSet_of_convex (operatorFiber_convex (T, a • y)) 0
    (hf (T, a • y))
  apply hmin
  · show T.val (a • f (T, y)) = a • y
    rw [map_smul, show T.val (f (T, y)) = y from (hf (T, y)).1]
  · rw [norm_smul, hfn, operatorPreimageNorm_smul]

end OperatorFamily

end UWCommons.MichaelSelections
