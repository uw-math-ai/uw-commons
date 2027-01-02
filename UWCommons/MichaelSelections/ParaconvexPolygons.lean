module

public import UWCommons.MichaelSelections.ParaconvexExamples
public import Mathlib.Analysis.InnerProductSpace.Basic
public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.Topology.Dimension.LocalDimension
import Mathlib.Analysis.Convex.Join
import TauCeti.Analysis.Convex.Topology

/-!
# Polygonal examples of paraconvexity

In *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376, Example 1.1,
p. 373, Ernest Michael states that the letters V, X, Y, and Z are
paraconvex in the Euclidean plane. He also states that the allowable
constants of the V approach one as the angle of the V approaches zero.
The cosine of the half-angle is the optimal constant. Projection onto
the nearer arm gives the upper bound and the midpoint of the tips
gives the lower bound.
<https://doi.org/10.7146/math.scand.a-10583>

A ball that hits two distinct arms of a finite star of segments bounds
their distance from the common vertex by a fixed multiple of its radius.
A small contraction towards the vertex improves the distance bound for
points in the convex hull of the intersection. This argument applies in
any real inner product space. A ball hitting at most one arm has convex
intersection with the star.

The first paragraph of p. 373 describes the examples as compact
one-dimensional absolute retracts. For the letters V, X, Y, and Z, the
absolute-retract conclusion follows from Corollary 2.2. Each polygon is a
finite closed union of segments, and at least one segment has distinct
endpoints, so the finite closed sum theorem gives covering dimension one.
The U and the nondegenerate proper circular arcs use their interval
homeomorphisms to compute covering dimension.
-/

public section

open Metric Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace UWCommons.MichaelSelections

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Some point of a set has at least the value of its convex combination
under a linear functional. -/
private theorem exists_le_linearMap_of_mem_convexHull {S : Set E} {z : E}
    (hz : z ∈ convexHull ℝ S) (L : E →ₗ[ℝ] ℝ) : ∃ y ∈ S, L z ≤ L y := by
  by_contra! h
  have hsub : S ⊆ L ⁻¹' Iio (L z) := fun y hy ↦ h y hy
  exact (lt_irrefl (L z)) (convexHull_min hsub ((convex_Iio (L z)).linear_preimage L) hz)

/-- The inner product identity bounds the distance to a set by the radius
of a ball whose intersection with the set generates the given point.
This is the inner product case of Klee's observation cited by Michael on
p. 373 of *Paraconvex Sets*. -/
theorem isParaconvex_one_of_innerProductSpace (S : Set E) : IsParaconvex 1 S := by
  intro c r h z hz
  have hr : 0 < r := nonempty_ball.mp (h.mono inter_subset_right)
  obtain ⟨y, hy, hL⟩ := exists_le_linearMap_of_mem_convexHull hz (innerₗ E (z - c))
  have hinner : 0 ≤ ⟪z - c, y - z⟫_ℝ := by
    rw [← innerₗ_apply_apply, map_sub]
    exact sub_nonneg.mpr hL
  have hball := (sq_lt_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp hy.2)
  rw [dist_eq_norm, show y - c = (z - c) + (y - z) by abel, norm_add_sq_real] at hball
  rw [one_mul]
  have hdist : dist y z ≤ r := by
    rw [dist_eq_norm]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖z - c‖]) hr.le
  exact (infDist_le_dist_of_mem hy.1).trans (dist_comm y z ▸ hdist)

/-- Contracting a point of the intersection towards the star center improves the squared bound
whenever the convex combination is at controlled distance from the star center. -/
private theorem infDist_sq_le_of_starConvex {S : Set E} {v c z : E}
    (hS : StarConvex ℝ v S) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ convexHull ℝ (S ∩ ball c r)) :
    infDist z S ^ 2 ≤ t ^ 2 * r ^ 2 + (1 - t) ^ 2 * ‖z - v‖ ^ 2 := by
  let w := t • (z - c) + (1 - t) • (z - v)
  obtain ⟨y, hy, hinner⟩ := exists_le_linearMap_of_mem_convexHull hz (innerₗ E w)
  have hw : 0 ≤ ⟪w, y - z⟫_ℝ := by
    rw [← innerₗ_apply_apply, map_sub]
    exact sub_nonneg.mpr hinner
  have hw' : 0 ≤ ⟪y - z, w⟫_ℝ := by rwa [real_inner_comm]
  have hmem : v + t • (y - v) ∈ S :=
    hS.add_smul_mem (by simpa using hy.1) ht.1 ht.2
  have hdist := infDist_le_dist_of_mem (x := z) hmem
  have hdistSq := (sq_le_sq₀ infDist_nonneg dist_nonneg).mpr hdist
  have hballSq := (sq_le_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp hy.2).le
  rw [dist_comm, dist_eq_norm] at hdistSq
  have heq : v + t • (y - v) - z = t • (y - z) - (1 - t) • (z - v) := by
    rw [smul_sub, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  rw [heq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), real_inner_smul_left,
    real_inner_smul_right] at hdistSq
  rw [dist_eq_norm, show y - c = (y - z) + (z - c) by abel, norm_add_sq_real] at hballSq
  dsimp [w] at hw'
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hw'
  calc
    infDist z S ^ 2 ≤ t ^ 2 * (‖y - z‖ ^ 2 + 2 * ⟪y - z, z - c⟫_ℝ) +
        (1 - t) ^ 2 * ‖z - v‖ ^ 2 := by
      have ht0 : 0 ≤ t := ht.1
      linear_combination hdistSq + (2 * t) * hw'
    _ ≤ t ^ 2 * r ^ 2 + (1 - t) ^ 2 * ‖z - v‖ ^ 2 := by
      gcongr
      linarith [sq_nonneg ‖z - c‖]

/-- A star-convex set is paraconvex if every ball with a nonconvex intersection
meets it only at distances at most a fixed multiple of the radius from the star center. -/
theorem exists_isParaconvex_of_starConvex {S : Set E} {v : E}
    (hS : StarConvex ℝ v S) {C : ℝ}
    (hlocal : ∀ (c : E) (r : ℝ), 0 < r →
      Convex ℝ (S ∩ ball c r) ∨ S ∩ ball c r ⊆ closedBall v (C * r)) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α S := by
  let d := (1 + C ^ 2)⁻¹
  have hd : 0 < d := inv_pos.mpr (by positivity)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg C))
  let t := 1 - d
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hd1, sub_le_self _ hd.le⟩
  have ht1 : t < 1 := sub_lt_self _ hd
  have hdC : d * (1 + C ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hidentity : t ^ 2 + (1 - t) ^ 2 * C ^ 2 = t := by
    dsimp [t]
    linear_combination d * hdC
  refine ⟨Real.sqrt t, ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt ht.1 ht1
  · intro c r h z hz
    have hr : 0 < r := nonempty_ball.mp (h.mono inter_subset_right)
    rcases hlocal c r hr with hconv | hbound
    · have hzS := (convexHull_min Subset.rfl hconv hz).1
      rw [infDist_zero_of_mem hzS]
      positivity
    · have hnorm : ‖z - v‖ ≤ C * r :=
        dist_eq_norm z v ▸ mem_closedBall.mp
          (convexHull_min hbound (convex_closedBall v (C * r)) hz)
      have hsq : infDist z S ^ 2 ≤ (Real.sqrt t * r) ^ 2 := calc
        _ ≤ t ^ 2 * r ^ 2 + (1 - t) ^ 2 * ‖z - v‖ ^ 2 :=
          infDist_sq_le_of_starConvex hS hr ht hz
        _ ≤ t ^ 2 * r ^ 2 + (1 - t) ^ 2 * (C * r) ^ 2 := by gcongr
        _ = (t ^ 2 + (1 - t) ^ 2 * C ^ 2) * r ^ 2 := by ring
        _ = (Real.sqrt t * r) ^ 2 := by
          rw [hidentity, mul_pow, Real.sq_sqrt ht.1]
      exact (sq_le_sq₀ infDist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr.le)).mp hsq

/-- Uniformly separated unit directions give a paraconvex union of
segments with a common endpoint. The lengths of the segments may vary. -/
theorem exists_isParaconvex_iUnion_radial_segments {ι : Type*} (v : E)
    (u : ι → E) (L : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hL : ∀ i, 0 ≤ L i)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) (hangle : ∀ ⦃i j⦄, i ≠ j → ⟪u i, u j⟫_ℝ ≤ b) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (⋃ i, segment ℝ v (v + L i • u i)) := by
  let C := 2 / Real.sqrt ((1 - b) / 2)
  have hsq' : 0 < (1 - b) / 2 := by linarith
  have hsqrt : 0 < Real.sqrt ((1 - b) / 2) := Real.sqrt_pos.2 hsq'
  have hrepr (i : ι) {y : E} (hy : y ∈ segment ℝ v (v + L i • u i)) :
      ∃ s : ℝ, 0 ≤ s ∧ y = v + s • u i := by
    rw [segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨t * L i, mul_nonneg ht.1 (hL i), ?_⟩
    change (1 - t) • v + t • (v + L i • u i) = _
    rw [smul_add, mul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hsep {i j : ι} (hij : i ≠ j) {y z : E}
      (hy : y ∈ segment ℝ v (v + L i • u i))
      (hz : z ∈ segment ℝ v (v + L j • u j)) :
      Real.sqrt ((1 - b) / 2) * dist y v ≤ dist y z := by
    obtain ⟨s, hs, rfl⟩ := hrepr i hy
    obtain ⟨t, ht, rfl⟩ := hrepr j hz
    have hinner := mul_le_mul_of_nonneg_left (hangle hij) (mul_nonneg hs ht)
    simp only [dist_eq_norm, add_sub_cancel_left, add_sub_add_left_eq_sub,
      norm_smul, Real.norm_of_nonneg hs, hu, mul_one]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hsq'.le, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hu, hu, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right]
    have hmain : (1 - b) * (s ^ 2 + t ^ 2) ≤
        s ^ 2 - 2 * (s * (t * ⟪u i, u j⟫_ℝ)) + t ^ 2 := by
      nlinarith [mul_nonneg hb0 (sq_nonneg (s - t))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg s),
      mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg t)]
  refine exists_isParaconvex_of_starConvex (v := v) (C := C) ?_ ?_
  · apply starConvex_iUnion
    intro i
    exact (convex_segment _ _).starConvex (left_mem_segment ℝ _ _)
  · intro c r hr
    classical
    by_cases hone : ∃ i, (⋃ j, segment ℝ v (v + L j • u j)) ∩ ball c r ⊆
        segment ℝ v (v + L i • u i)
    · obtain ⟨i, hi⟩ := hone
      left
      have heq : (⋃ j, segment ℝ v (v + L j • u j)) ∩ ball c r =
          segment ℝ v (v + L i • u i) ∩ ball c r :=
        Subset.antisymm (fun _ hy ↦ ⟨hi hy, hy.2⟩)
          (fun _ hy ↦ ⟨mem_iUnion.mpr ⟨i, hy.1⟩, hy.2⟩)
      rw [heq]
      exact (convex_segment _ _).inter (convex_ball _ _)
    · right
      intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy.1
      have hnot : ¬ ((⋃ j, segment ℝ v (v + L j • u j)) ∩ ball c r ⊆
          segment ℝ v (v + L i • u i)) := fun h ↦ hone ⟨i, h⟩
      obtain ⟨z, hz, hzi⟩ := not_subset.mp hnot
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz.1
      have hij : i ≠ j := by rintro rfl; exact hzi hj
      have hd : dist y z < 2 * r := by
        have hyc := mem_ball.mp hy.2
        have hzc := mem_ball.mp hz.2
        rw [dist_comm] at hzc
        linarith [dist_triangle y c z]
      apply mem_closedBall.mpr
      dsimp [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt, mul_comm (dist y v)]
      exact ((hsep hij hi hj).trans_lt hd).le

/-- Every finite star with distinct unit arm directions is paraconvex. -/
theorem exists_isParaconvex_finite_radial_segments {ι : Type*} [Finite ι] (v : E)
    (u : ι → E) (L : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hL : ∀ i, 0 ≤ L i)
    (huinj : Function.Injective u) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (⋃ i, segment ℝ v (v + L i • u i)) := by
  classical
  let := Fintype.ofFinite ι
  let pairs := (Finset.univ : Finset (ι × ι)).filter fun ij ↦ ij.1 ≠ ij.2
  have hlt (ij : ι × ι) (hij : ij ∈ pairs) : ⟪u ij.1, u ij.2⟫_ℝ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hu _) (hu _)).2
      (huinj.ne (Finset.mem_filter.mp hij).2)
  by_cases h : pairs.Nonempty
  · obtain ⟨ij, hij, hmax⟩ := pairs.exists_max_image (fun ij ↦ ⟪u ij.1, u ij.2⟫_ℝ) h
    refine exists_isParaconvex_iUnion_radial_segments v u L hu hL (b := max 0 ⟪u ij.1, u ij.2⟫_ℝ)
      (le_max_left ..) (max_lt zero_lt_one (hlt ij hij)) ?_
    intro i j hne
    exact (hmax (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)).trans (le_max_right ..)
  · refine exists_isParaconvex_iUnion_radial_segments v u L hu hL le_rfl zero_lt_one ?_
    intro i j hne
    exact (h ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩).elim

/-- The two sides of a V with a positive angle are paraconvex. The endpoints
may be at different distances from the vertex. -/
theorem exists_isParaconvex_union_segments {v a b : E} (ha : a ≠ v) (hb : b ≠ v)
    (hne : ‖a - v‖⁻¹ • (a - v) ≠ ‖b - v‖⁻¹ • (b - v)) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (segment ℝ v a ∪ segment ℝ v b) := by
  let p : Bool → E := fun i ↦ if i then a else b
  have hp (i) : p i ≠ v := by cases i <;> assumption
  let L (i : Bool) := ‖p i - v‖
  have hL (i) : 0 < L i := norm_pos_iff.mpr (sub_ne_zero.mpr (hp i))
  let u (i : Bool) := (L i)⁻¹ • (p i - v)
  have hu (i) : ‖u i‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hL i).le),
      inv_mul_cancel₀ (hL i).ne']
  have hpoint (i) : v + L i • u i = p i := by
    rw [smul_smul, mul_inv_cancel₀ (hL i).ne', one_smul, add_sub_cancel]
  have hinj : Function.Injective u := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  obtain ⟨α, hα, hS⟩ := exists_isParaconvex_finite_radial_segments v u L hu
    (fun i ↦ (hL i).le) hinj
  rw [show (⋃ i, segment ℝ v (v + L i • u i)) = segment ℝ v a ∪ segment ℝ v b by
    rw [union_eq_iUnion]
    congr 1
    funext i
    cases i <;> simp [hpoint, p]] at hS
  exact ⟨α, hα, hS⟩

end Radial

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem coveringDim_segment_of_ne {p q : E} (hpq : p ≠ q) :
    coveringDim (segment ℝ p q) = 1 := by
  let f (t : Icc (0 : ℝ) 1) : segment ℝ p q :=
    ⟨AffineMap.lineMap p q (t : ℝ), lineMap_mem_segment ℝ p q t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hi : Function.Injective f := fun x y h ↦
    Subtype.ext ((AffineMap.lineMap_injective ℝ hpq) (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro z
    have hz : z.val ∈ AffineMap.lineMap p q '' Icc (0 : ℝ) 1 := by
      simpa only [← segment_eq_image_lineMap ℝ p q] using z.property
    obtain ⟨t, ht, htz⟩ := hz
    exact ⟨⟨t, ht⟩, Subtype.ext htz⟩
  let e := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hs
  exact e.coveringDim_congr.symm.trans (coveringDim_Icc_of_lt zero_lt_one)

/-- A finite union of closed real segments has covering dimension one as
soon as at least one of the segments has distinct endpoints. -/
theorem coveringDim_iUnion_segment {ι : Type*} [Finite ι] (p q : ι → E)
    (h : ∃ i, p i ≠ q i) : coveringDim (⋃ i, segment ℝ (p i) (q i) : Set E) = 1 := by
  let S (i : ι) := segment ℝ (p i) (q i)
  let F (i : ι) : Set (⋃ i, S i) := Subtype.val ⁻¹' S i
  have he (i : ι) : F i ≃ₜ S i := Set.subtypePreimageHomeomorph (subset_iUnion S i)
  have hclosed (i : ι) : IsClosed (F i) :=
    (TauCeti.isCompact_segment ℝ _ _).isClosed.preimage continuous_subtype_val
  have hcover : (⋃ i, F i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  change coveringDim (⋃ i, S i : Set E) = 1
  rw [coveringDim_eq_iSup_of_finite_isClosed_cover hclosed hcover]
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [(he i).coveringDim_congr]
    by_cases hi : p i = q i
    · change coveringDim (segment ℝ (p i) (q i)) ≤ 1
      rw [hi, segment_same]
      exact (coveringDim_eq_zero_of_finite_of_t1Space _).trans_le zero_le_one
    · exact (coveringDim_segment_of_ne hi).le
  · obtain ⟨i, hi⟩ := h
    rw [← coveringDim_segment_of_ne hi, ← (he i).coveringDim_congr]
    exact le_iSup (fun j ↦ coveringDim (F j)) i

/-- The U-shaped arc in Example 1.2 has covering dimension one. -/
theorem coveringDim_letterU : coveringDim letterU = 1 :=
  letterUHomeomorphIcc.coveringDim_congr.symm.trans (coveringDim_Icc_of_lt (by norm_num))

/-- Every nondegenerate proper circular arc in Examples 1.1 and 1.2 has
covering dimension one. -/
theorem coveringDim_unitCircleArc {a : ℝ} (ha : -1 < a) (ha1 : a < 1) :
    coveringDim (unitCircleArc a) = 1 := by
  have hθ := Real.arccos_pos.mpr ha1
  exact (unitCircleArcHomeomorphIcc ha ha1.le).coveringDim_congr.symm.trans
    (coveringDim_Icc_of_lt (by linarith))

/-- The optimal constant for the U is one. -/
theorem isParaconvex_letterU_iff {α : ℝ} : IsParaconvex α letterU ↔ 1 ≤ α := by
  refine ⟨fun h ↦ le_of_not_gt (fun hα ↦ not_isParaconvex_letterU hα h), fun h c r hr z hz ↦ ?_⟩
  exact (isParaconvex_one_of_innerProductSpace letterU c r hr z hz).trans
    (mul_le_mul_of_nonneg_right h (nonempty_ball.mp (hr.mono inter_subset_right)).le)

/-- A semicircle and every longer circular arc have optimal constant one. -/
theorem isParaconvex_unitCircleArc_iff_of_nonpos {a α : ℝ} (ha : a ≤ 0) :
    IsParaconvex α (unitCircleArc a) ↔ 1 ≤ α := by
  refine ⟨fun h ↦ le_of_not_gt (fun hα ↦ not_isParaconvex_unitCircleArc_of_nonpos ha hα h),
    fun h c r hr z hz ↦ ?_⟩
  exact (isParaconvex_one_of_innerProductSpace (unitCircleArc a) c r hr z hz).trans
    (mul_le_mul_of_nonneg_right h (nonempty_ball.mp (hr.mono inter_subset_right)).le)

end Dimension

section Plane

open Complex

/-- The four unit segments of a cross. Rotating the cross gives the letter X. -/
noncomputable def letterX : Set ℂ := ⋃ i : Fin 4, segment ℝ 0 (![1, -1, I, -I] i)

private theorem norm_eq_one_of_coordinates {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) :
    ‖z‖ = 1 := by
  have hs : ‖z‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, normSq_apply]; linarith
  nlinarith [norm_nonneg z]

/-- The letter X in Example 1.1 of Michael's *Paraconvex Sets*. -/
theorem exists_isParaconvex_letterX : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α letterX := by
  let u : Fin 4 → ℂ := ![1, -1, I, -I]
  have hu (i) : ‖u i‖ = 1 := by fin_cases i <;> simp [u]
  have hinj : Function.Injective u := by
    intro i j h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    fin_cases i <;> fin_cases j <;> norm_num [u] at *
  simpa [letterX, u] using
    exists_isParaconvex_finite_radial_segments (0 : ℂ) u (fun _ ↦ 1) hu
      (fun _ ↦ zero_le_one) hinj

private noncomputable def letterYDirection : Fin 3 → ℂ :=
  ![-I, (3 / 5 : ℝ) + (4 / 5 : ℝ) * I, -(3 / 5 : ℝ) + (4 / 5 : ℝ) * I]

/-- Three unit segments with a common vertex, one pointing down and two pointing up. -/
noncomputable def letterY : Set ℂ := ⋃ i, segment ℝ 0 (letterYDirection i)

/-- The letter Y in Example 1.1 of Michael's *Paraconvex Sets*. -/
theorem exists_isParaconvex_letterY : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α letterY := by
  have hu (i) : ‖letterYDirection i‖ = 1 := by
    apply norm_eq_one_of_coordinates
    fin_cases i <;> norm_num [letterYDirection, Complex.mul_re, Complex.mul_im]
  have hinj : Function.Injective letterYDirection := by
    intro i j h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    fin_cases i <;> fin_cases j <;> norm_num [letterYDirection, Complex.mul_re, Complex.mul_im] at *
  simpa [letterY] using
    exists_isParaconvex_finite_radial_segments (0 : ℂ) letterYDirection (fun _ ↦ 1) hu
      (fun _ ↦ zero_le_one) hinj

/-- The cross is compact. -/
theorem isCompact_letterX : IsCompact letterX :=
  isCompact_iUnion fun _ ↦ TauCeti.isCompact_segment ℝ _ _

/-- The letter Y is compact. -/
theorem isCompact_letterY : IsCompact letterY :=
  isCompact_iUnion fun _ ↦ TauCeti.isCompact_segment ℝ _ _

/-- The two unit arms of a V, with endpoints of real part `a` and opposite imaginary parts. -/
noncomputable def letterV (a : ℝ) : Set ℂ :=
  segment ℝ 0 ⟨a, Real.sqrt (1 - a ^ 2)⟩ ∪ segment ℝ 0 ⟨a, -Real.sqrt (1 - a ^ 2)⟩

theorem letterV_eq_union_segments (a : ℝ) : letterV a =
    segment ℝ 0 ⟨a, Real.sqrt (1 - a ^ 2)⟩ ∪ segment ℝ 0 ⟨a, -Real.sqrt (1 - a ^ 2)⟩ := by
  unfold letterV
  rfl

theorem isCompact_letterV (a : ℝ) : IsCompact (letterV a) :=
  (TauCeti.isCompact_segment ℝ _ _).union (TauCeti.isCompact_segment ℝ _ _)

private theorem exists_projection_to_arm {a b m n : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hn : 0 ≤ n) (hnm : n ≤ m) (hsum : m + n ≤ 1) :
    ∃ w ∈ segment ℝ (0 : ℂ) ⟨a, b⟩,
      dist (m • (⟨a, b⟩ : ℂ) + n • (⟨a, -b⟩ : ℂ)) w = |2 * a * b * n| := by
  let t := m + (a ^ 2 - b ^ 2) * n
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have hlo : -1 ≤ a ^ 2 - b ^ 2 := by linarith [sq_nonneg a]
    have hhi : a ^ 2 - b ^ 2 ≤ 1 := by linarith [sq_nonneg b]
    exact ⟨by dsimp [t]; linarith [mul_le_mul_of_nonneg_right hlo hn],
      by dsimp [t]; linarith [mul_le_mul_of_nonneg_right hhi hn]⟩
  have hw : t • (⟨a, b⟩ : ℂ) ∈ segment ℝ 0 ⟨a, b⟩ := by
    rw [segment_eq_image]
    exact ⟨t, ht, by simp⟩
  refine ⟨_, hw, ?_⟩
  have heq : m • (⟨a, b⟩ : ℂ) + n • (⟨a, -b⟩ : ℂ) - t • (⟨a, b⟩ : ℂ) =
      (2 * a * b * n) • (⟨b, -a⟩ : ℂ) := by
    apply Complex.ext
    · simp only [sub_re, add_re, smul_re, smul_eq_mul]
      dsimp [t]
      linear_combination -(a * n) * hab
    · simp only [sub_im, add_im, smul_im, smul_eq_mul]
      dsimp [t]
      linear_combination (b * n) * hab
  rw [dist_eq_norm, heq, norm_smul, norm_eq_one_of_coordinates (z := (⟨b, -a⟩ : ℂ))
    (by change b ^ 2 + (-a) ^ 2 = 1; rw [neg_sq, add_comm]; exact hab), mul_one, Real.norm_eq_abs]

/-- The cosine `a` of the half-angle of a unit-arm V is an admissible
paraconvexity constant. -/
theorem isParaconvex_letterV {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsParaconvex a (letterV a) := by
  let b := Real.sqrt (1 - a ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hbSq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  let x : ℂ := ⟨a, b⟩
  let y : ℂ := ⟨a, -b⟩
  intro c r h z hz
  have hr : 0 < r := nonempty_ball.mp (h.mono inter_subset_right)
  let A := segment ℝ 0 x ∩ ball c r
  let B := segment ℝ 0 y ∩ ball c r
  have hA : Convex ℝ A := (convex_segment ..).inter (convex_ball ..)
  have hB : Convex ℝ B := (convex_segment ..).inter (convex_ball ..)
  change z ∈ convexHull ℝ ((segment ℝ 0 x ∪ segment ℝ 0 y) ∩ ball c r) at hz
  rw [union_inter_distrib_right] at hz
  change z ∈ convexHull ℝ (A ∪ B) at hz
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · rw [hA0, empty_union, hB.convexHull_eq] at hz
    rw [infDist_zero_of_mem (Or.inr hz.1 : z ∈ letterV a)]
    positivity
  rcases B.eq_empty_or_nonempty with hB0 | hBne
  · rw [hB0, union_empty, hA.convexHull_eq] at hz
    rw [infDist_zero_of_mem (Or.inl hz.1 : z ∈ letterV a)]
    positivity
  obtain ⟨v, hv, w, hw, hzw⟩ := mem_convexJoin.mp ((hA.convexHull_union hB hAne hBne) ▸ hz)
  have hvseg := hv.1
  have hwseg := hw.1
  rw [segment_eq_image] at hvseg hwseg hzw
  obtain ⟨s, hs, hsv⟩ := hvseg
  obtain ⟨t, ht, htw⟩ := hwseg
  obtain ⟨l, hl, hz_eq⟩ := hzw
  have hsv : s • x = v := by simpa using hsv
  have htw : t • y = w := by simpa using htw
  let m := (1 - l) * s
  let n := l * t
  have hm : 0 ≤ m := mul_nonneg (sub_nonneg.mpr hl.2) hs.1
  have hn : 0 ≤ n := mul_nonneg hl.1 ht.1
  have hsum : m + n ≤ 1 := by
    dsimp [m, n]
    linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hl.2),
      mul_le_mul_of_nonneg_left ht.2 hl.1]
  have hz' : z = m • x + n • y := by
    simpa only [← hsv, ← htw, smul_smul, m, n] using hz_eq.symm
  have hsep : b * (s + t) < 2 * r := by
    have hd := abs_im_le_norm (v - w)
    have him : (v - w).im = b * (s + t) := by
      rw [sub_im, ← hsv, ← htw, smul_im, smul_im, smul_eq_mul, smul_eq_mul]
      change s * b - t * -b = b * (s + t)
      ring
    rw [← dist_eq_norm, him, abs_of_nonneg (mul_nonneg hb.le (add_nonneg hs.1 ht.1))] at hd
    have hdv := mem_ball.mp hv.2
    have hdw := mem_ball.mp hw.2
    rw [dist_comm w c] at hdw
    linarith [dist_triangle v c w]
  have hmin : 4 * min m n ≤ s + t := by
    have hi : min m n * (s + t) ≤ s * t := calc
      _ = min m n * s + min m n * t := mul_add _ _ _
      _ ≤ n * s + m * t := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_right ..) hs.1)
        (mul_le_mul_of_nonneg_right (min_le_left ..) ht.1)
      _ = s * t := by dsimp [m, n]; ring
    rcases (add_nonneg hs.1 ht.1).eq_or_lt with he | hp
    · have hs0 : s = 0 := le_antisymm ((le_add_of_nonneg_right ht.1).trans_eq he.symm) hs.1
      have ht0 : t = 0 := le_antisymm ((le_add_of_nonneg_left hs.1).trans_eq he.symm) ht.1
      simp [m, n, hs0, ht0]
    apply (le_of_mul_le_mul_right _ hp)
    nlinarith [sq_nonneg (s - t)]
  have hnear : infDist z (letterV a) ≤ 2 * a * b * min m n := by
    rcases le_total n m with hnm | hmn
    · obtain ⟨u, hu, hd⟩ := exists_projection_to_arm hab hn hnm hsum
      rw [hz', min_eq_right hnm]
      exact (infDist_le_dist_of_mem (Or.inl hu)).trans_eq (hd.trans (abs_of_nonneg (by positivity)))
    · have hab' : a ^ 2 + (-b) ^ 2 = 1 := by simpa only [neg_sq] using hab
      obtain ⟨u, hu, hd⟩ := exists_projection_to_arm hab' hm hmn (by rwa [add_comm])
      rw [hz', min_eq_left hmn, add_comm]
      have hd' : dist (n • y + m • x) u = |2 * a * -b * m| := by simpa [x, y] using hd
      refine (infDist_le_dist_of_mem (Or.inr hu)).trans_eq (hd'.trans ?_)
      rw [show 2 * a * -b * m = -(2 * a * b * m) by ring, abs_neg, abs_of_nonneg (by positivity)]
  refine hnear.trans ?_
  have hh := mul_le_mul_of_nonneg_left hmin (mul_nonneg ha.le hb.le)
  have hh' := mul_lt_mul_of_pos_left hsep ha
  nlinarith

/-- The planar V is paraconvex whenever its two arms enclose a positive angle less than π. -/
theorem exists_isParaconvex_letterV {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (letterV a) :=
  ⟨a, ⟨ha.le, ha1⟩, isParaconvex_letterV ha ha1⟩

/-- The endpoints of a V with half-angle cosine `a` force its
paraconvexity constant to be at least `a`. -/
theorem le_of_isParaconvex_letterV {a α : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : IsParaconvex α (letterV a)) : a ≤ α := by
  let b := Real.sqrt (1 - a ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hbSq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  let x : ℂ := ⟨a, b⟩
  let y : ℂ := ⟨a, -b⟩
  have hx : x ∈ letterV a := Or.inl (right_mem_segment ℝ _ _)
  have hy : y ∈ letterV a := Or.inr (right_mem_segment ℝ _ _)
  have hm : midpoint ℝ x y = (a : ℂ) := by
    apply Complex.ext
    · simp [midpoint_eq_smul_add, x, y]
      ring
    · simp [midpoint_eq_smul_add, x, y]
  have hx' : dist x (a : ℂ) ≤ b := by
    rw [Complex.dist_of_re_eq (z := x) (w := (a : ℂ)) rfl]
    simp [x, abs_of_nonneg hb.le]
  have hy' : dist y (a : ℂ) ≤ b := by
    rw [Complex.dist_of_re_eq (z := y) (w := (a : ℂ)) rfl]
    simp [y, abs_of_nonneg hb.le]
  have hupper := infDist_le_mul_of_midpoint hx hy (hm ▸ hx') (hm ▸ hy') h
  rw [hm] at hupper
  have hlower : a * b ≤ infDist (a : ℂ) (letterV a) := by
    refine (le_infDist ⟨x, hx⟩).mpr ?_
    intro z hz
    have hcoord : ∃ t : ℝ, z.re = t * a ∧ z.im ^ 2 = (t * b) ^ 2 := by
      rcases hz with hz | hz
      · rw [segment_eq_image] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact ⟨t, by simp, by simp [b]⟩
      · rw [segment_eq_image] at hz
        obtain ⟨t, _, rfl⟩ := hz
        refine ⟨t, by simp, ?_⟩
        simp [b]
    obtain ⟨t, hre, him⟩ := hcoord
    rw [Complex.dist_eq_re_im]
    apply (Real.le_sqrt (mul_nonneg ha.le hb.le) (by positivity)).mpr
    simp only [ofReal_re, ofReal_im, hre, zero_sub, neg_sq, him]
    calc
      (a * b) ^ 2 ≤ (a * b) ^ 2 + (t - a ^ 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a - t * a) ^ 2 + (t * b) ^ 2 := by
        linear_combination (a ^ 2 - t ^ 2) * hbSq
  exact le_of_mul_le_mul_right (hlower.trans hupper) hb

/-- The optimal constant for the Euclidean V is the cosine of its
half-angle, and the constant is attained. -/
theorem isParaconvex_letterV_iff {a α : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsParaconvex α (letterV a) ↔ a ≤ α := by
  refine ⟨le_of_isParaconvex_letterV ha ha1, fun h c r hr z hz ↦ ?_⟩
  exact (isParaconvex_letterV ha ha1 c r hr z hz).trans
    (mul_le_mul_of_nonneg_right h (nonempty_ball.mp (hr.mono inter_subset_right)).le)

/-- No constant below one works for all V's, even among the paraconvex unit-arm V's. -/
theorem exists_letterV_not_isParaconvex {α : ℝ} (hα : α < 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (∃ β ∈ Ico (0 : ℝ) 1, IsParaconvex β (letterV a)) ∧
      ¬ IsParaconvex α (letterV a) := by
  obtain ⟨a, ha, ha1⟩ := exists_between (max_lt zero_lt_one hα)
  have ha0 := (le_max_left 0 α).trans_lt ha
  exact ⟨a, ⟨ha0, ha1⟩, exists_isParaconvex_letterV ha0 ha1,
    fun h ↦ ((le_max_right 0 α).trans_lt ha).not_ge (le_of_isParaconvex_letterV ha0 ha1 h)⟩

private noncomputable def horizontalEdge (y : ℝ) : Set ℂ :=
  segment ℝ ⟨-(1 / 2), y⟩ ⟨1 / 2, y⟩

private noncomputable def zDiagonal : Set ℂ :=
  segment ℝ ⟨1 / 2, 1⟩ ⟨-(1 / 2), -1⟩

/-- A Z-shaped arc with horizontal edges at heights ±1 and width one. -/
noncomputable def letterZ : Set ℂ := horizontalEdge 1 ∪ zDiagonal ∪ horizontalEdge (-1)

theorem isCompact_letterZ : IsCompact letterZ :=
  ((TauCeti.isCompact_segment ℝ _ _).union (TauCeti.isCompact_segment ℝ _ _)).union
    (TauCeti.isCompact_segment ℝ _ _)

private theorem mem_horizontalEdge {y : ℝ} {z : ℂ} :
    z ∈ horizontalEdge y ↔ z.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ z.im = y := by
  rw [horizontalEdge, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  · rintro ⟨hz, him⟩
    refine ⟨z.re + 1 / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    apply Complex.ext
    · simp only [add_re, smul_re]
      ring
    · simp only [add_im, smul_im, him]
      ring

private theorem mem_zDiagonal {z : ℂ} :
    z ∈ zDiagonal ↔ z.im ∈ Icc (-1 : ℝ) 1 ∧ z.re = z.im / 2 := by
  rw [zDiagonal, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring⟩
  · rintro ⟨hz, hre⟩
    refine ⟨(1 - z.im) / 2, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
    apply Complex.ext
    · simp only [add_re, smul_re, hre]
      ring
    · simp only [add_im, smul_im]
      ring

private theorem letterZ_subset_rectangle :
    letterZ ⊆ reLm ⁻¹' Icc (-(1 / 2 : ℝ)) (1 / 2) ∩ imLm ⁻¹' Icc (-1 : ℝ) 1 := by
  intro z hz
  change z.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ z.im ∈ Icc (-1 : ℝ) 1
  rcases hz with (ht | hd) | hb
  · obtain ⟨hre, him⟩ := mem_horizontalEdge.mp ht
    exact ⟨hre, by rw [him]; norm_num⟩
  · obtain ⟨him, hre⟩ := mem_zDiagonal.mp hd
    exact ⟨⟨by linarith [him.1], by linarith [him.2]⟩, him⟩
  · obtain ⟨hre, him⟩ := mem_horizontalEdge.mp hb
    exact ⟨hre, by rw [him]; norm_num⟩

/-- Every point in the bounding rectangle is at distance at most `2 / 3` from the Z. -/
private theorem infDist_letterZ_le {z : ℂ}
    (hre : z.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) (him : z.im ∈ Icc (-1 : ℝ) 1) :
    infDist z letterZ ≤ 2 / 3 := by
  by_cases htop : 1 / 3 ≤ z.im
  · let w : ℂ := ⟨z.re, 1⟩
    have hw : w ∈ letterZ := Or.inl (Or.inl (mem_horizontalEdge.mpr ⟨hre, rfl⟩))
    apply (infDist_le_dist_of_mem hw).trans
    rw [Complex.dist_of_re_eq (z := z) (w := w) rfl, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith [him.2]⟩
  by_cases hbot : z.im ≤ -(1 / 3)
  · let w : ℂ := ⟨z.re, -1⟩
    have hw : w ∈ letterZ := Or.inr (mem_horizontalEdge.mpr ⟨hre, rfl⟩)
    apply (infDist_le_dist_of_mem hw).trans
    rw [Complex.dist_of_re_eq (z := z) (w := w) rfl, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [him.1], by linarith⟩
  · let w : ℂ := ⟨z.im / 2, z.im⟩
    have hw : w ∈ letterZ := Or.inl (Or.inr (mem_zDiagonal.mpr ⟨him, rfl⟩))
    apply (infDist_le_dist_of_mem hw).trans
    rw [Complex.dist_of_im_eq (z := z) (w := w) rfl, Real.dist_eq]
    change |z.re - z.im / 2| ≤ 2 / 3
    exact abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩

private theorem exists_isParaconvex_union_segments_of_horizontal {v a b : ℂ}
    (ha : a.re ≠ v.re) (hav : a.im = v.im) (hb : b.im ≠ v.im) :
    ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (segment ℝ v a ∪ segment ℝ v b) := by
  have ha' := ne_of_apply_ne Complex.re ha
  have hb' := ne_of_apply_ne Complex.im hb
  apply exists_isParaconvex_union_segments ha' hb'
  intro h
  have him := congrArg Complex.im h
  simp only [smul_im, sub_im, hav, sub_self, smul_eq_mul, mul_zero] at him
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb')))
    (sub_ne_zero.mpr hb)) him.symm

/-- The letter Z in Example 1.1 of Michael's *Paraconvex Sets*. Balls
hitting both horizontal edges have radius greater than one. For all
other balls the calculation reduces to a two-arm star. -/
theorem exists_isParaconvex_letterZ : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α letterZ := by
  have htop : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (horizontalEdge 1 ∪ zDiagonal) := by
    unfold horizontalEdge zDiagonal
    rw [segment_symm ℝ (⟨-(1 / 2), 1⟩ : ℂ)]
    exact exists_isParaconvex_union_segments_of_horizontal
      (by change -(1 / 2 : ℝ) ≠ 1 / 2; norm_num) rfl (by change (-1 : ℝ) ≠ 1; norm_num)
  have hbot : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α (zDiagonal ∪ horizontalEdge (-1)) := by
    unfold horizontalEdge zDiagonal
    rw [union_comm, segment_symm ℝ (⟨1 / 2, 1⟩ : ℂ)]
    exact exists_isParaconvex_union_segments_of_horizontal
      (by change (1 / 2 : ℝ) ≠ -(1 / 2); norm_num) rfl (by change (1 : ℝ) ≠ -1; norm_num)
  obtain ⟨α, hα, ht⟩ := htop
  obtain ⟨β, hβ, hb⟩ := hbot
  let γ := max (2 / 3 : ℝ) (max α β)
  have hγ : 2 / 3 ≤ γ := le_max_left ..
  refine ⟨γ, ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hγ,
    max_lt (by norm_num) (max_lt hα.2 hβ.2)⟩, ?_⟩
  intro c r h z hz
  have hr := nonempty_ball.mp (h.mono inter_subset_right)
  have localBound {S : Set ℂ} {δ : ℝ} (hδ : δ ≤ γ) (hS : IsParaconvex δ S)
      (hSZ : S ⊆ letterZ) (hZS : letterZ ∩ ball c r ⊆ S ∩ ball c r) :
      infDist z letterZ ≤ γ * r := by
    have hn := h.mono hZS
    exact ((infDist_le_infDist_of_subset hSZ (hn.mono inter_subset_left)).trans
      (hS c r hn z (convexHull_mono hZS hz))).trans (mul_le_mul_of_nonneg_right hδ hr.le)
  by_cases ht' : (horizontalEdge 1 ∩ ball c r).Nonempty
  · by_cases hb' : (horizontalEdge (-1) ∩ ball c r).Nonempty
    · obtain ⟨x, hxt, hxc⟩ := ht'
      obtain ⟨y, hyb, hyc⟩ := hb'
      have hxy : 2 ≤ dist x y := by
        have habs := Complex.abs_im_le_norm (x - y)
        rw [sub_im, (mem_horizontalEdge.mp hxt).2, (mem_horizontalEdge.mp hyb).2] at habs
        norm_num [dist_eq_norm] at habs ⊢
        exact habs
      have hr1 : 1 < r := by
        have hxc' := mem_ball.mp hxc
        have hyc' := mem_ball.mp hyc
        rw [dist_comm] at hyc'
        linarith [dist_triangle x c y]
      have hzRect := convexHull_min (inter_subset_left.trans letterZ_subset_rectangle)
        (((convex_Icc _ _).linear_preimage reLm).inter
          ((convex_Icc _ _).linear_preimage imLm)) hz
      calc
        infDist z letterZ ≤ 2 / 3 := infDist_letterZ_le hzRect.1 hzRect.2
        _ ≤ (2 / 3) * r := le_mul_of_one_le_right (by norm_num) hr1.le
        _ ≤ γ * r := mul_le_mul_of_nonneg_right hγ hr.le
    · refine localBound ((le_max_left α β).trans (le_max_right ..)) ht subset_union_left ?_
      rintro w ⟨hw | hw, hc⟩
      · exact ⟨hw, hc⟩
      · exact (hb' ⟨w, hw, hc⟩).elim
  · refine localBound ((le_max_right α β).trans (le_max_right ..)) hb ?_ ?_
    · rintro w (hw | hw)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw
    · rintro w ⟨(hw | hw) | hw, hc⟩
      · exact (ht' ⟨w, hw, hc⟩).elim
      · exact ⟨Or.inl hw, hc⟩
      · exact ⟨Or.inr hw, hc⟩

private theorem isAbsoluteRetractForMetrizable_of_compact_paraconvex {S : Set ℂ}
    (hne : S.Nonempty) (hS : IsCompact S) (h : ∃ α ∈ Ico (0 : ℝ) 1, IsParaconvex α S) :
    IsAbsoluteRetractForMetrizable S := by
  obtain ⟨α, hα, hSα⟩ := h
  exact isAbsoluteRetractForMetrizable_of_closedParaconvex hne hS.isClosed hα hSα

/-- The Euclidean V is a compact one-dimensional absolute retract. -/
theorem oneDimensional_absoluteRetract_letterV {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    coveringDim (letterV a) = 1 ∧ IsAbsoluteRetractForMetrizable (letterV a) := by
  let q (b : Bool) : ℂ := cond b ⟨a, Real.sqrt (1 - a ^ 2)⟩ ⟨a, -Real.sqrt (1 - a ^ 2)⟩
  have hq : (0 : ℂ) ≠ q true := ne_of_apply_ne Complex.re (by simpa [q] using ha.ne)
  refine ⟨?_, isAbsoluteRetractForMetrizable_of_compact_paraconvex
    ⟨0, Or.inl (left_mem_segment ℝ _ _)⟩ (isCompact_letterV a) (exists_isParaconvex_letterV ha ha1)⟩
  have heq : letterV a = ⋃ b, segment ℝ (0 : ℂ) (q b) := by
    rw [letterV, union_eq_iUnion]
    congr 1
    funext b
    cases b <;> rfl
  rw [heq]
  exact coveringDim_iUnion_segment _ q ⟨true, hq⟩

/-- The Euclidean X is a compact one-dimensional absolute retract. -/
theorem oneDimensional_absoluteRetract_letterX :
    coveringDim letterX = 1 ∧ IsAbsoluteRetractForMetrizable letterX := by
  have hne : letterX.Nonempty := ⟨0, mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩
  exact ⟨coveringDim_iUnion_segment _ _ ⟨0, by simp⟩,
    isAbsoluteRetractForMetrizable_of_compact_paraconvex hne isCompact_letterX
      exists_isParaconvex_letterX⟩

/-- The Euclidean Y is a compact one-dimensional absolute retract. -/
theorem oneDimensional_absoluteRetract_letterY :
    coveringDim letterY = 1 ∧ IsAbsoluteRetractForMetrizable letterY := by
  have hne : letterY.Nonempty := ⟨0, mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩
  exact ⟨coveringDim_iUnion_segment _ _ ⟨0, by simp [letterYDirection]⟩,
    isAbsoluteRetractForMetrizable_of_compact_paraconvex hne isCompact_letterY
      exists_isParaconvex_letterY⟩

/-- The Euclidean Z is a compact one-dimensional absolute retract. -/
theorem oneDimensional_absoluteRetract_letterZ :
    coveringDim letterZ = 1 ∧ IsAbsoluteRetractForMetrizable letterZ := by
  let p : Fin 3 → ℂ := ![⟨-(1 / 2), 1⟩, ⟨1 / 2, 1⟩, ⟨-(1 / 2), -1⟩]
  let q : Fin 3 → ℂ := ![⟨1 / 2, 1⟩, ⟨-(1 / 2), -1⟩, ⟨1 / 2, -1⟩]
  have heq : letterZ = ⋃ i, segment ℝ (p i) (q i) := by
    ext z
    simp only [mem_iUnion, letterZ, horizontalEdge, zDiagonal, mem_union]
    constructor
    · rintro ((hz | hz) | hz)
      · exact ⟨0, hz⟩
      · exact ⟨1, hz⟩
      · exact ⟨2, hz⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  have hpq : p 0 ≠ q 0 := ne_of_apply_ne Complex.re (by norm_num [p, q])
  have hne : letterZ.Nonempty := ⟨p 0, heq ▸ mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩
  exact ⟨heq ▸ coveringDim_iUnion_segment p q ⟨0, hpq⟩,
    isAbsoluteRetractForMetrizable_of_compact_paraconvex hne isCompact_letterZ
      exists_isParaconvex_letterZ⟩

end Plane

end UWCommons.MichaelSelections
