module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Completion
public import UWCommons.MichaelSelections.SelectionApplications

public import Mathlib.Analysis.LocallyConvex.Montel
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Bounded lifting and homogeneous sections

Proposition 7.2 of Ernest Michael's *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>,
asserts that every continuous linear surjection between Banach spaces
has a continuous homogeneous right inverse. The Banach open mapping
theorem supplies uniformly bounded individual lifts. Selection on the
unit sphere followed by radial extension gives the section.

For a continuous linear map from a real Fréchet space into a real normed
space, there is a continuous real-homogeneous right inverse if and only
if a von Neumann bounded set of lifts covers the closed unit ball of the
target. The relative version starts with a closed bounded disk whose
image contains the target unit sphere in its interior. It extends any
continuous homogeneous section prescribed on a closed set stable under
rescaling, with the same disk constraint after normalizing each input.

The fiber correspondence cut out by a bounded convex set is lower
hemicontinuous over the interior of its image. Near any point of such a
fiber, convex combinations with a sufficiently small contribution from
the bounded set remain in a prescribed neighborhood. Their images cover
a neighborhood of the original target point. This supplies the
hypothesis for Michael's selection theorem on the unit sphere.

For a Fréchet source with the Heine–Borel property for von Neumann
bounded sets, a surjection to a normed target has a continuous
homogeneous section exactly when the target is finite dimensional.
A section with positive homogeneity and continuity at zero already
forces the closed unit ball to be compact.
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace UWCommons.MichaelSelections

section RestrictedFibers

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

/-- A bounded convex constraint preserves lower hemicontinuity of the
linear fibers over the interior of the constrained image. -/
theorem lowerHemicontinuous_boundedConvex_fiber_interior_image
    (T : E →L[ℝ] Y) {B : Set E} (hb : IsVonNBounded ℝ B) (hc : Convex ℝ B) :
    LowerHemicontinuous (fun y : interior (T '' B) ↦ B ∩ T ⁻¹' {y.val}) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, ⟨hxB, hxT⟩, hxV⟩
  have hTx : T x = y.val := hxT
  let U := (fun d : E ↦ x + d) ⁻¹' V
  have hU : U ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (hV.mem_nhds (show x + 0 ∈ V by simpa using hxV))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t • ((-x) +ᵥ B) ⊆ U :=
    (tendsto_smallSets_iff.mp (hb.vadd (-x)).tendsto_smallSets_nhds) _ hU
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let t := min (δ / 2) (1 : ℝ)
  have ht : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right ..
  have htδ : t ∈ ball (0 : ℝ) δ :=
    mem_ball_zero_iff.mpr (by rw [Real.norm_of_nonneg ht.le]; exact
      (min_le_left ..).trans_lt (half_lt_self hδ))
  have htU := hδsub htδ
  let q (z : Y) := y.val + t⁻¹ • (z - y.val)
  have hq : Continuous q := continuous_const.add
    (continuous_const.smul (continuous_id.sub continuous_const))
  have hqy : q y.val = y.val := by simp [q]
  have hW : (fun z : interior (T '' B) ↦ q z.val) ⁻¹' interior (T '' B) ∈ 𝓝 y :=
    ((isOpen_interior.preimage (hq.comp continuous_subtype_val)).mem_nhds
      (show q y.val ∈ interior (T '' B) by rw [hqy]; exact y.property))
  refine mem_of_superset hW ?_
  intro z hz
  have hz' : q z.val ∈ T '' B := interior_subset hz
  obtain ⟨u, hu, huq⟩ := hz'
  let w := (1 - t) • x + t • u
  have hwB : w ∈ B := hc hxB hu (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel _ _)
  have hwV : w ∈ V := by
    have hmem : t • (-x + u) ∈ t • ((-x) +ᵥ B) :=
      smul_mem_smul_set (mem_vadd_set.mpr ⟨u, hu, rfl⟩)
    have h := htU hmem
    change x + t • (-x + u) ∈ V at h
    have heq : w = x + t • (-x + u) := by
      dsimp [w]
      rw [sub_smul, one_smul, smul_add, smul_neg, sub_eq_add_neg, add_assoc]
    exact heq.symm ▸ h
  have hwT : T w = z.val := by
    change T ((1 - t) • x + t • u) = z.val
    rw [map_add, map_smul, map_smul, hTx, huq]
    change (1 - t) • y.val + t • (y.val + t⁻¹ • (z.val - y.val)) = z.val
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← add_assoc,
      ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
  exact ⟨w, ⟨hwB, hwT⟩, hwV⟩

end RestrictedFibers

section NormedRange

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable [IsTopologicalAddGroup E]

/-- A positively homogeneous map that is continuous at zero sends the
closed unit ball of a normed space into a von Neumann bounded set. -/
theorem isVonNBounded_image_closedUnitBall_of_nonneg_homogeneous
    (s : Y → E) (hcont : ContinuousAt s 0)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ y : Y, s (c • y) = c • s y) :
    IsVonNBounded ℝ (s '' closedBall 0 1) := by
  rw [isVonNBounded_iff_tendsto_smallSets_nhds, tendsto_smallSets_iff]
  intro U hU
  have hs₀ : s 0 = 0 := by simpa using hs 0 le_rfl 0
  have h : s ⁻¹' (U ∩ -U) ∈ 𝓝 (0 : Y) :=
    hcont.preimage_mem_nhds (hs₀.symm ▸ inter_mem hU (neg_mem_nhds_zero _ hU))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hmem (c : ℝ) (hc : 0 ≤ c) (hcδ : ‖c‖ < δ) : c • s y ∈ U ∩ -U := by
    rw [← hs c hc]
    apply hδsub
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hy)).trans_lt hcδ
  change t • s y ∈ U
  by_cases ht₀ : 0 ≤ t
  · exact (hmem t ht₀ (mem_ball_zero_iff.mp ht)).1
  · have hn := (hmem (-t) (by linarith) (by simpa using mem_ball_zero_iff.mp ht)).2
    simpa only [neg_smul, Set.neg_mem_neg] using hn

/-- A map taking bounded sets to relatively compact sets can have a
positively homogeneous right inverse continuous at zero only if its
normed target is finite dimensional. -/
theorem finiteDimensional_of_nonneg_homogeneous_rightInverse_of_isCompact_closure_image
    (T : E →L[ℝ] Y) (s : Y → E) (hcont : ContinuousAt s 0) (hTs : Function.RightInverse s T)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ y : Y, s (c • y) = c • s y)
    (hcompact : ∀ B : Set E, IsVonNBounded ℝ B → IsCompact (closure (T '' B))) :
    FiniteDimensional ℝ Y := by
  have hK := hcompact _ (isVonNBounded_image_closedUnitBall_of_nonneg_homogeneous s hcont hs)
  rw [image_image] at hK
  have heq (y : Y) : T (s y) = y := hTs y
  simp only [heq, image_id', isClosed_closedBall.closure_eq] at hK
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hK

end NormedRange

section RelativeSection

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [hE : IsFrechetSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A homogeneous section with a closed bounded disk constraint extends
from a closed scalar-invariant set when the target unit sphere lies in
the interior of the disk's image. -/
theorem exists_homogeneous_rightInverse_extend_of_boundedDisk
    (T : E →L[ℝ] Y) {B : Set E} (hB : IsClosedBoundedDisk B)
    (hcover : sphere (0 : Y) 1 ⊆ interior (T '' B))
    {A : Set Y} (hA : IsClosed A) (hAs : ∀ (c : ℝ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {g : C(A, E)} (hgT : ∀ a : A, T (g a) = a.val)
    (hgs : ∀ (c : ℝ) (a : A), g ⟨c • a.val, hAs c a.property⟩ = c • g a)
    (hgB : ∀ (a : A), g a ∈ ‖a.val‖ • B) :
    ∃ s : C(Y, E), Function.RightInverse s T ∧ (∀ c : ℝ, ∀ y, s (c • y) = c • s y) ∧
      s.restrict A = g ∧ ∀ y, s y ∈ ‖y‖ • B := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : FirstCountableTopology E := hE.firstCountableTopology
  let : CompleteSpace E := hE.completeSpace
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  let S := sphere (0 : Y) 1
  let F (y : S) := B ∩ T ⁻¹' {y.val}
  let j (y : S) : interior (T '' B) := ⟨y.val, hcover y.property⟩
  have hF : LowerHemicontinuous F :=
    (lowerHemicontinuous_boundedConvex_fiber_interior_image T hB.isVonNBounded hB.convex).comp
      (continuous_subtype_val.subtype_mk _ : Continuous j)
  have hne (y : S) : (F y).Nonempty := by
    obtain ⟨x, hxB, hxT⟩ := interior_subset (j y).property
    exact ⟨x, hxB, hxT⟩
  have hclosed (y : S) : IsClosed (F y) :=
    hB.isClosed.inter (isClosed_singleton.preimage T.continuous)
  have hconv (y : S) : Convex ℝ (F y) :=
    hB.convex.inter ((convex_singleton y.val).linear_preimage T.toLinearMap)
  let D : Set S := Subtype.val ⁻¹' A
  let k (d : D) : A := ⟨d.val.val, d.property⟩
  let gD : C(D, E) := g.comp ⟨k, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hgD (d : D) : gD d ∈ F d.val := by
    refine ⟨?_, hgT (k d)⟩
    change g (k d) ∈ B
    simpa only [show ‖(k d).val‖ = 1 from mem_sphere_zero_iff_norm.mp d.val.property,
      one_smul] using hgB (k d)
  obtain ⟨f, hf, hfg⟩ :=
    exists_continuous_selection_extend_frechet hF hne hclosed hconv
      (hA.preimage continuous_subtype_val) hgD
  have hfB : IsVonNBounded ℝ (range f) :=
    hB.isVonNBounded.subset (range_subset_iff.mpr fun y ↦ (hf y).1)
  let G (y : Y) := ‖y‖ • B
  have hG₀ : 0 ∈ G 0 := ⟨0, hB.zero_mem, smul_zero _⟩
  have hGc (y : Y) : Convex ℝ (G y) := hB.convex.smul _
  have hGs (c : ℝ) (y : Y) {x : E} (hx : x ∈ G y) : c • x ∈ G (c • y) := by
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases hc : c = 0
    · subst c
      simpa only [zero_smul] using hG₀
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hunit : ‖c / ‖c‖‖ ≤ 1 := by rw [norm_div, Real.norm_of_nonneg (norm_nonneg c), div_self hcn]
    refine ⟨(c / ‖c‖) • u, hB.balanced.smul_mem hunit hu, ?_⟩
    change (‖c • y‖ : ℝ) • ((c / ‖c‖) • u) = c • (‖y‖ • u)
    rw [norm_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  have hfG (y : S) : f y ∈ G y.val := by
    change f y ∈ ‖y.val‖ • B
    rw [mem_sphere_zero_iff_norm.mp y.property, one_smul]
    exact (hf y).1
  exact exists_homogeneous_rightInverse_extend_of_bounded_sphere_section T f
    (fun y ↦ (hf y).2) hfB hAs hgs (fun y hy ↦ DFunLike.congr_fun hfg ⟨y, hy⟩)
    hG₀ hGc hGs hfG

/-- A continuous linear map from a Fréchet space into a normed space
has a continuous real-homogeneous right inverse exactly when some von
Neumann bounded subset of the source maps onto the target unit ball. -/
theorem exists_homogeneous_rightInverse_iff_bounded_lifts (T : E →L[ℝ] Y) :
    (∃ s : C(Y, E), Function.RightInverse s T ∧ (∀ c : ℝ, ∀ y, s (c • y) = c • s y)) ↔
      ∃ B : Set E, IsVonNBounded ℝ B ∧ closedBall (0 : Y) 1 ⊆ T '' B := by
  constructor
  · rintro ⟨s, hs, hsmul⟩
    let : IsUniformAddGroup E := hE.isUniformAddGroup
    exact ⟨s '' closedBall 0 1, isVonNBounded_image_closedUnitBall_of_nonneg_homogeneous
      s s.continuous.continuousAt (fun c _ ↦ hsmul c), fun y hy ↦ ⟨s y, mem_image_of_mem s hy, hs y⟩⟩
  · rintro ⟨B, hb, hcover⟩
    let : IsUniformAddGroup E := hE.isUniformAddGroup
    let : T2Space E := hE.t2Space
    let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
    let f : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
    obtain ⟨D, hD, hsub⟩ := exists_isClosedBoundedDisk_superset (hb.image f)
    have hball : ball (0 : Y) 2 ⊆ T '' D := by
      intro y hy
      have hy' : (1 / 2 : ℝ) • y ∈ closedBall (0 : Y) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [mem_ball_zero_iff.mp hy]
      obtain ⟨x, hx, hTx⟩ := hcover hy'
      refine ⟨f x, hsub (mem_image_of_mem f hx), ?_⟩
      change T ((2 : ℝ) • x) = y
      rw [map_smul, hTx, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    have hsphere : sphere (0 : Y) 1 ⊆ interior (T '' D) := by
      intro y hy
      apply interior_maximal hball isOpen_ball
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hy]
      norm_num
    obtain ⟨s, hs, hsmul, _, _⟩ := exists_homogeneous_rightInverse_extend_of_boundedDisk
      T hD hsphere (A := ∅) isClosed_empty (fun _ _ h ↦ h.elim)
      (g := ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
      (fun _ a ↦ a.property.elim) (fun a ↦ a.property.elim)
    exact ⟨s, hs, hsmul⟩

/-- A surjection from a Fréchet space whose closed bounded subsets are
compact has a continuous homogeneous section precisely when the normed
target is finite dimensional. -/
theorem exists_homogeneous_rightInverse_iff_finiteDimensional_of_montel [MontelSpace ℝ E]
    (T : E →L[ℝ] Y) (hT : Function.Surjective T) :
    (∃ s : C(Y, E), Function.RightInverse s T ∧ (∀ c : ℝ, ∀ y, s (c • y) = c • s y)) ↔
      FiniteDimensional ℝ Y := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  constructor
  · rintro ⟨s, hs, hsmul⟩
    refine finiteDimensional_of_nonneg_homogeneous_rightInverse_of_isCompact_closure_image T s
      s.continuous.continuousAt hs (fun c _ ↦ hsmul c) (fun B hB ↦ ?_)
    have hc : IsCompact (T '' closure B) :=
      (MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ isClosed_closure hB.closure).image
        T.continuous
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) hc.isClosed)
  · intro hY
    obtain ⟨L, hL⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
    exact ⟨⟨L, L.continuous⟩, fun y ↦ DFunLike.congr_fun hL y, L.map_smul⟩

end RelativeSection

end UWCommons.MichaelSelections
