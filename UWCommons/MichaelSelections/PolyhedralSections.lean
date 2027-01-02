module

public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import UWCommons.MichaelSelections.SelectionApplications

import PaperLib.Analysis.Convex.PolyhedralContinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Constrained lifts over polyhedral images

Let `D` be a closed convex subset of a real Banach space and let `T` be a
continuous real-linear map to a finite-dimensional normed space. If
`T '' D` is a convex polyhedron, every continuous map from a paracompact
Hausdorff space into `T '' D` lifts continuously into `D`. A lift prescribed
on any closed subset of the parameter space extends.

In particular, let the image of the closed unit ball be the closed unit
ball of a finite-dimensional target whose ball is polyhedral. There is a
continuous real-homogeneous right inverse that preserves norms. Every
compatible continuous homogeneous section on a closed subset stable
under scalar multiplication extends with the same norm bound.

These are applications of Example 1.3*, Theorem 3.2″, and Proposition 7.2
of Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63**
(1956), 361–382, <https://doi.org/10.2307/1969615>. The lower
hemicontinuity argument uses the upper semicontinuity theorem of
Gale, Klee, and Rockafellar, *Convex functions on convex polytopes*,
Proc. Amer. Math. Soc. **19** (1968), 867–873,
<https://doi.org/10.1090/S0002-9939-1968-0230219-6>.
-/

public section

open Filter Metric Set Topology

namespace UWCommons.MichaelSelections

section Image

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem nonempty_constrainedFiber (T : E →L[ℝ] Y) (D : Set E)
    {y : Y} (hy : y ∈ T '' D) : (D ∩ T ⁻¹' {y}).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl⟩

private theorem convexOn_infDist_constrainedFiber (T : E →L[ℝ] Y)
    {D : Set E} (hD : Convex ℝ D) (p : E) :
    ConvexOn ℝ (T '' D) (fun y ↦ infDist p (D ∩ T ⁻¹' ({y} : Set Y))) := by
  refine ⟨hD.linear_image T.toLinearMap, ?_⟩
  intro y hy z hz a b ha hb hab
  let F (q : Y) := D ∩ T ⁻¹' ({q} : Set Y)
  change infDist p (F (a • y + b • z)) ≤ a * infDist p (F y) + b * infDist p (F z)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hdu⟩ := (infDist_lt_iff (nonempty_constrainedFiber T D hy)).mp
    (lt_add_of_pos_right (infDist p (F y)) hε)
  obtain ⟨v, hv, hdv⟩ := (infDist_lt_iff (nonempty_constrainedFiber T D hz)).mp
    (lt_add_of_pos_right (infDist p (F z)) hε)
  have huT : T u = y := hu.2
  have hvT : T v = z := hv.2
  have hmem : a • u + b • v ∈ F (a • y + b • z) := by
    refine ⟨hD hu.1 hv.1 ha hb hab, ?_⟩
    change T (a • u + b • v) = a • y + b • z
    rw [map_add, map_smul, map_smul, huT, hvT]
  have hsub : p - (a • u + b • v) = a • (p - u) + b • (p - v) := by
    conv_lhs => rw [← one_smul ℝ p, ← hab]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have hdist : dist p (a • u + b • v) ≤ a * dist p u + b * dist p v := by
    simp only [dist_eq_norm, hsub]
    calc
      _ ≤ ‖a • (p - u)‖ + ‖b • (p - v)‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    _ ≤ dist p (a • u + b • v) := infDist_le_dist_of_mem hmem
    _ ≤ a * dist p u + b * dist p v := hdist
    _ ≤ a * (infDist p (F y) + ε) + b * (infDist p (F z) + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hdu.le ha) (mul_le_mul_of_nonneg_left hdv.le hb)
    _ = a * infDist p (F y) + b * infDist p (F z) + ε := by
      linear_combination ε * hab

variable [FiniteDimensional ℝ Y]

/-- The inverse fibers of a convex constraint are lower hemicontinuous
over its polyhedral linear image. No closedness or boundedness of the
constraint is required for this assertion. -/
theorem lowerHemicontinuous_constrainedFiber_of_polyhedral_image (T : E →L[ℝ] Y)
    {D : Set E} (hD : Convex ℝ D) (hpoly : TauCeti.IsConvexPolyhedron (T '' D)) :
    LowerHemicontinuous (fun y : T '' D ↦ D ∩ T ⁻¹' ({y.val} : Set Y)) := by
  rw [lowerHemicontinuous_iff]
  intro y
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨x, hx, hxU⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  let d (z : Y) := infDist x (D ∩ T ⁻¹' ({z} : Set Y))
  have hd : UpperSemicontinuousOn d (T '' D) :=
    Convex.upperSemicontinuousOn_of_convexOn_isConvexPolyhedron hpoly
      (convexOn_infDist_constrainedFiber T hD x)
  have hzero : d y.val = 0 := infDist_zero_of_mem hx
  have hyr : d y.val < r := by rwa [hzero]
  have hnear : ∀ᶠ z in 𝓝[T '' D] y.val, d z < r := hd y.val y.property r hyr
  rw [← map_nhds_subtype_val y] at hnear
  filter_upwards [hnear] with z hz
  obtain ⟨w, hw, hdw⟩ := (infDist_lt_iff (nonempty_constrainedFiber T D z.property)).mp hz
  exact ⟨w, hw, hrU (mem_ball.mpr (by simpa [dist_comm] using hdw))⟩

variable [CompleteSpace E]

/-- Continuous lifts into a closed convex constraint with polyhedral
image extend prescribed lifts on any closed subset of a paracompact
Hausdorff parameter space. -/
theorem exists_lift_extend_of_polyhedral_image {X : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] (T : E →L[ℝ] Y) {D : Set E}
    (hDc : IsClosed D) (hD : Convex ℝ D) (hpoly : TauCeti.IsConvexPolyhedron (T '' D))
    (b : C(X, T '' D)) {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ D ∧ T (g a) = (b a.val).val) :
    ∃ f : C(X, E), (∀ x, f x ∈ D ∧ T (f x) = (b x).val) ∧ f.restrict A = g := by
  let F (x : X) := D ∩ T ⁻¹' ({(b x).val} : Set Y)
  have hF : LowerHemicontinuous F :=
    (lowerHemicontinuous_constrainedFiber_of_polyhedral_image T hD hpoly).comp b.continuous
  have hFc (x : X) : IsClosed (F x) := hDc.inter (isClosed_singleton.preimage T.continuous)
  have hFv (x : X) : Convex ℝ (F x) :=
    hD.inter ((convex_singleton _).linear_preimage T.toLinearMap)
  exact exists_continuous_selection_extend_frechet hF
    (fun x ↦ nonempty_constrainedFiber T D (b x).property) hFc hFv hA hg

end Image

section NormPreserving

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- For an operator taking the closed unit ball onto a polyhedral closed
unit ball, a prescribed continuous, norm-preserving homogeneous section
on a closed scalar-invariant set extends to the entire target. -/
theorem exists_normPreserving_homogeneous_rightInverse_extend_of_polyhedral_ball
    (T : E →L[ℝ] Y) (hball : T '' closedBall 0 1 = closedBall 0 1)
    (hpoly : TauCeti.IsConvexPolyhedron (closedBall (0 : Y) 1))
    {A : Set Y} (hA : IsClosed A) (hAs : ∀ (c : ℝ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {g : C(A, E)} (hg : ∀ a : A, T (g a) = a.val ∧ ‖g a‖ = ‖a.val‖)
    (hgs : ∀ (c : ℝ) (a : A), g ⟨c • a.val, hAs c a.property⟩ = c • g a) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ (c : ℝ) (y : Y), f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ = ‖y‖) ∧ f.restrict A = g := by
  let S := sphere (0 : Y) 1
  let D := closedBall (0 : E) 1
  have hpoly' : TauCeti.IsConvexPolyhedron (T '' D) := by rwa [hball]
  have hS (y : S) : y.val ∈ T '' D := by
    rw [hball]
    exact sphere_subset_closedBall y.property
  let b : C(S, T '' D) :=
    ⟨fun y ↦ ⟨y.val, hS y⟩, continuous_subtype_val.subtype_mk _⟩
  let B : Set S := Subtype.val ⁻¹' A
  let gB : C(B, E) := g.comp
    ⟨fun y ↦ ⟨y.val.val, y.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hgB (y : B) : gB y ∈ D ∧ T (gB y) = (b y.val).val := by
    have h := hg ⟨y.val.val, y.property⟩
    exact ⟨mem_closedBall_zero_iff.mpr (h.2.trans
      (mem_sphere_zero_iff_norm.mp y.val.property)).le, h.1⟩
  obtain ⟨s, hs, hsg⟩ := exists_lift_extend_of_polyhedral_image T isClosed_closedBall
    (convex_closedBall 0 1) hpoly' b (hA.preimage continuous_subtype_val) hgB
  have hbounded : Bornology.IsVonNBounded ℝ (range s) :=
    (NormedSpace.isVonNBounded_closedBall ℝ E 1).subset (range_subset_iff.mpr fun y ↦ (hs y).1)
  let F (y : Y) := closedBall (0 : E) ‖y‖
  have hzero : 0 ∈ F 0 := by simp [F]
  have hconv (y : Y) : Convex ℝ (F y) := convex_closedBall _ _
  have hsmul (c : ℝ) (y : Y) {x : E} (hx : x ∈ F y) : c • x ∈ F (c • y) := by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
  have hsF (y : S) : s y ∈ F y.val := by
    simpa only [F, mem_sphere_zero_iff_norm.mp y.property] using (hs y).1
  obtain ⟨f, hf, hh, hfg, hfF⟩ := exists_homogeneous_rightInverse_extend_of_bounded_sphere_section
    T s (fun y ↦ (hs y).2) hbounded hAs hgs
    (fun y hy ↦ DFunLike.congr_fun hsg (⟨y, hy⟩ : B)) hzero hconv hsmul hsF
  have hcontraction (x : E) : ‖T x‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hx₀ := norm_pos_iff.mpr hx
    have hz : ‖x‖⁻¹ • x ∈ D := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le), inv_mul_cancel₀ hx₀.ne'])
    have hm : T (‖x‖⁻¹ • x) ∈ closedBall (0 : Y) 1 := hball ▸ mem_image_of_mem T hz
    have hn := mem_closedBall_zero_iff.mp hm
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le),
      inv_mul_le_iff₀ hx₀, mul_one] at hn
    exact hn
  refine ⟨f, hf, hh, fun y ↦ le_antisymm (mem_closedBall_zero_iff.mp (hfF y)) ?_, hfg⟩
  simpa only [hf y] using hcontraction (f y)

end NormPreserving

end UWCommons.MichaelSelections
