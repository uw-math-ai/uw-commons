module

public import UWCommons.MichaelSelections.MetrizableSubspaceExtension

import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Completion

/-!
# Ordinary convex hull extension and complete metrizability

Ernest Michael, *Some extension theorems for continuous functions*, Pacific
J. Math. **3** (1953), 789–806, Lemma 4.3, pp. 795–796, and the remark after
Theorem 7.1, pp. 804–805, <https://doi.org/10.2140/pjm.1953.3.789>.
Compare the closed convex range extension in footnote 3 of *Continuous
Selections. I*, <https://doi.org/10.2307/1969615>.

Let `A` be a nonempty subset of a metric space `M`, and equip `M` with the
Bing–Hanner topology obtained by isolating the points outside `A`. Every
continuous Banach-valued map on the closed copy of `A` extends with range
in the ordinary convex hull of its prescribed range if and only if `A`
is a Gδ in `M`. The reverse implication only needs a neighborhood extension
of one bounded prescription into the Banach space of bounded continuous
real functions on `M`. This prescription sends `a` to `min (dist a ·) 1`.
Evaluation at `x` vanishes on the distance profile of `x` and is strictly
positive on every finite convex combination of profiles of other points.

Consequently a nonempty metrizable space is completely metrizable exactly
when, in every closed realization in a paracompact Hausdorff space, every
real Banach-valued prescription has an extension within its ordinary
convex hull. Taking the Bing–Hanner modification of a metric completion
gives the necessary implication. The sufficient implication is the
complete-subspace case of Michael's Lemma 4.3 and Theorem 7.1.
-/

public section

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

universe u v

section DistanceProfiles

variable {M : Type u} [MetricSpace M]

/-- The distance from a point, truncated at one, as a bounded continuous function. -/
@[expose] noncomputable def truncatedDistanceProfile (x : M) : M →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ min (dist x y) 1)
    ((continuous_const.dist continuous_id).min continuous_const) 1 fun y ↦ by
      rw [Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _

@[simp] theorem truncatedDistanceProfile_apply (x y : M) :
    truncatedDistanceProfile x y = min (dist x y) 1 := rfl

theorem norm_truncatedDistanceProfile_le (x : M) : ‖truncatedDistanceProfile x‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y ↦ ?_
  rw [truncatedDistanceProfile_apply, Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]
  exact min_le_right _ _

/-- The profiles realize the truncated metric in the supremum norm. -/
theorem dist_truncatedDistanceProfile (x y : M) :
    dist (truncatedDistanceProfile x) (truncatedDistanceProfile y) = min (dist x y) 1 := by
  apply le_antisymm
  · refine (BoundedContinuousFunction.dist_le (le_min dist_nonneg zero_le_one)).mpr fun z ↦ ?_
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · have hl := (LipschitzWith.dist_left z).min_const 1
      simpa only [truncatedDistanceProfile_apply, NNReal.coe_one, one_mul] using hl.dist_le_mul x y
    · simp only [truncatedDistanceProfile_apply, Real.dist_eq, abs_le]
      constructor <;> linarith [min_le_right (dist x z) (1 : ℝ), min_le_right (dist y z) (1 : ℝ),
        le_min (dist_nonneg (x := x) (y := z)) (zero_le_one : (0 : ℝ) ≤ 1),
        le_min (dist_nonneg (x := y) (y := z)) (zero_le_one : (0 : ℝ) ≤ 1)]
  · have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := truncatedDistanceProfile x) (g := truncatedDistanceProfile y) y
    simpa only [truncatedDistanceProfile_apply, dist_self, min_eq_left zero_le_one,
      Real.dist_eq, sub_zero, abs_of_nonneg (le_min dist_nonneg zero_le_one)] using h

theorem continuous_truncatedDistanceProfile :
    Continuous (truncatedDistanceProfile : M → M →ᵇ ℝ) :=
  (LipschitzWith.mk_one fun x y ↦ (dist_truncatedDistanceProfile x y).le.trans
    (min_le_left _ _)).continuous

/-- The ordinary convex hull of profiles contains exactly the profiles of
the original points. Evaluation at a missing point strictly separates its profile. -/
theorem truncatedDistanceProfile_mem_convexHull_image_iff {A : Set M} {x : M} :
    truncatedDistanceProfile x ∈ convexHull ℝ (truncatedDistanceProfile '' A) ↔ x ∈ A := by
  refine ⟨?_, fun hx ↦ subset_convexHull ℝ _ (mem_image_of_mem _ hx)⟩
  intro h
  by_contra hx
  let e := BoundedContinuousFunction.evalCLM ℝ (β := ℝ) x
  have hA : truncatedDistanceProfile '' A ⊆ e ⁻¹' Ioi 0 := by
    rintro _ ⟨a, ha, rfl⟩
    have hax : a ≠ x := fun he ↦ hx (he ▸ ha)
    change 0 < min (dist a x) 1
    exact lt_min (dist_pos.mpr hax) zero_lt_one
  have hpos := convexHull_min hA ((convex_Ioi (0 : ℝ)).linear_preimage e.toLinearMap) h
  change 0 < min (dist x x) 1 at hpos
  simp only [dist_self, min_eq_left zero_le_one, lt_irrefl] at hpos

/-- The closed convex hull of profiles contains exactly the profiles of
the closure of the original set. A point outside the closure gives a
uniform positive lower bound on evaluation of the prescribed profiles. -/
theorem truncatedDistanceProfile_mem_closedConvexHull_image_iff {A : Set M} {x : M} :
    truncatedDistanceProfile x ∈ closure (convexHull ℝ (truncatedDistanceProfile '' A)) ↔
      x ∈ closure A := by
  refine ⟨?_, fun hx ↦ closure_mono (subset_convexHull ℝ _)
    (image_closure_subset_closure_image continuous_truncatedDistanceProfile (mem_image_of_mem _ hx))⟩
  intro h
  by_contra hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  let e := BoundedContinuousFunction.evalCLM ℝ (β := ℝ) x
  have hA : truncatedDistanceProfile '' A ⊆ e ⁻¹' Ici (min r 1) := by
    rintro _ ⟨a, ha, rfl⟩
    change min r 1 ≤ min (dist a x) 1
    refine min_le_min_right _ (le_of_not_gt fun hax ↦ ?_)
    exact hball (Metric.mem_ball.mpr hax) (subset_closure ha)
  have hHull := convexHull_min hA ((convex_Ici (min r 1)).linear_preimage e.toLinearMap)
  have hge := closure_minimal hHull (isClosed_Ici.preimage e.continuous) h
  change min r 1 ≤ min (dist x x) 1 at hge
  rw [dist_self, min_eq_left zero_le_one] at hge
  exact (not_le_of_gt (lt_min hr zero_lt_one)) hge

end DistanceProfiles

section Neighborhood

variable {X : Type u} [TopologicalSpace X] {M : Type v} [MetricSpace M]

/-- A relative Gδ in an open subspace is a Gδ in the ambient space. -/
theorem isGδ_image_subtype_of_isOpen {U : Set X} (hU : IsOpen U) {C : Set U}
    (hC : IsGδ C) : IsGδ (Subtype.val '' C : Set X) := by
  obtain ⟨V, hV, rfl⟩ := hC.eq_iInter_nat
  rw [Subtype.val_injective.injOn.image_iInter_eq]
  exact IsGδ.iInter_of_isOpen fun n ↦ hU.isOpenMap_subtype_val _ (hV n)

/-- The ordinary convex hull extension of the distance profiles on the
preimage of a set makes that preimage a Gδ. A neighborhood extension suffices. -/
theorem isGδ_of_truncatedDistanceProfile_extension (q : C(X, M)) {A : Set M} {U : Set X}
    (hU : IsOpen U) (hAU : q ⁻¹' A ⊆ U) (f : C(U, M →ᵇ ℝ))
    (hf : ∀ a : q ⁻¹' A, f ⟨a.val, hAU a.property⟩ = truncatedDistanceProfile (q a))
    (hHull : range f ⊆ convexHull ℝ (truncatedDistanceProfile '' A)) :
    IsGδ (q ⁻¹' A) := by
  let j (x : U) := truncatedDistanceProfile (q x)
  have hj : Continuous j :=
    continuous_truncatedDistanceProfile.comp (q.continuous.comp continuous_subtype_val)
  have hEq : q ⁻¹' A = Subtype.val '' {x : U | f x = j x} := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨x, hAU hx⟩, hf ⟨x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hm := hHull (mem_range_self z)
    rw [show f z = truncatedDistanceProfile (q z) from hz] at hm
    change q z ∈ A
    exact truncatedDistanceProfile_mem_convexHull_image_iff.mp hm
  rw [hEq]
  have hdiag : IsGδ {p : (M →ᵇ ℝ) × (M →ᵇ ℝ) | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isGδ
  exact isGδ_image_subtype_of_isOpen hU (hdiag.preimage (f.continuous.prodMk hj))

end Neighborhood

section BingHanner

variable {M : Type u} [MetricSpace M]

/-- The bounded test prescription, extended to the whole modified space
without a convex-hull constraint. -/
noncomputable def bingHannerDistanceProfile (A : Set M) : C(BingHanner M A, M →ᵇ ℝ) :=
  ⟨truncatedDistanceProfile ∘ BingHanner.val,
    continuous_truncatedDistanceProfile.comp continuous_val_bingHanner⟩

/-- In the Bing–Hanner modification of a metric space, the distance profile
prescription has an ordinary convex-hull extension on a neighborhood of the
closed core exactly when the original subset is a Gδ. -/
theorem isGDelta_iff_bingHanner_distanceProfile_neighborhood_extension (A : Set M) (hA : A.Nonempty) :
    let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
    let g := (bingHannerDistanceProfile A).restrict B
    IsGδ A ↔ ∃ (U : Set (BingHanner M A)) (_ : IsOpen U) (hBU : B ⊆ U) (f : C(U, M →ᵇ ℝ)),
      (∀ b : B, f ⟨b.val, hBU b.property⟩ = g b) ∧ range f ⊆ convexHull ℝ (range g) := by
  let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
  let g := (bingHannerDistanceProfile A).restrict B
  constructor
  · intro hG
    have hB : IsClosed B := isClosed_preimage_bingHanner
    have hBn : B.Nonempty := hA.preimage BingHanner.val_surjective
    have hBG : IsGδ B := isGδ_bingHanner_core_iff.mpr hG
    have : MetrizableSpace B := (bingHannerCoreHomeomorph A).isEmbedding.metrizableSpace
    obtain ⟨T, hT, hHull, _, _, _⟩ :=
      exists_linear_extension_convexHull_three_topologies_of_metrizable_subspace
        (E := M →ᵇ ℝ) (Or.inl inferInstance) hB (Or.inr hBG) hBn
    refine ⟨univ, isOpen_univ, subset_univ B, (T g).restrict univ,
      fun b ↦ DFunLike.congr_fun (hT g) b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hHull g (mem_range_self x.val)
  · rintro ⟨U, hU, hBU, f, hf, hHull⟩
    let q : C(BingHanner M A, M) := ⟨BingHanner.val, continuous_val_bingHanner⟩
    apply isGδ_bingHanner_core_iff.mp
    refine isGδ_of_truncatedDistanceProfile_extension q hU hBU f hf (hHull.trans ?_)
    apply convexHull_mono
    rintro _ ⟨b, rfl⟩
    exact ⟨q b, b.property, rfl⟩

/-- The same test characterizes when the closed core of a Bing–Hanner
modification has simultaneous convex-hull extension in all three function
space topologies of Michael's Theorem 7.1. -/
theorem isGDelta_iff_bingHanner_linear_extension_convexHull (A : Set M) (hA : A.Nonempty) :
    let X := BingHanner M A
    let B : Set X := BingHanner.val ⁻¹' A
    IsGδ A ↔ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ∃ T : C(B, E) →L[ℝ] C(X, E), (∀ g, (T g).restrict B = g) ∧
        (∀ g, range (T g) ⊆ convexHull ℝ (range g)) ∧ IsEmbedding T ∧
        @IsEmbedding _ _ (ContinuousMap.pointwiseTopology B E)
          (ContinuousMap.pointwiseTopology X E) T ∧
        @IsEmbedding _ _ (ContinuousMap.uniformConvergenceSpace B E).toTopologicalSpace
          (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace T := by
  let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
  constructor
  · intro hG E _ _ _
    have : MetrizableSpace B := (bingHannerCoreHomeomorph A).isEmbedding.metrizableSpace
    exact exists_linear_extension_convexHull_three_topologies_of_metrizable_subspace
      (Or.inl inferInstance) isClosed_preimage_bingHanner
      (Or.inr (isGδ_bingHanner_core_iff.mpr hG)) (hA.preimage BingHanner.val_surjective)
  · intro h
    obtain ⟨T, hT, hHull, _, _, _⟩ := h (M →ᵇ ℝ)
    apply (isGDelta_iff_bingHanner_distanceProfile_neighborhood_extension A hA).mpr
    let g := (bingHannerDistanceProfile A).restrict B
    refine ⟨univ, isOpen_univ, subset_univ B, (T g).restrict univ,
      fun b ↦ DFunLike.congr_fun (hT g) b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hHull g (mem_range_self x.val)

end BingHanner

/-- Complete metrizability is necessary and sufficient for the ordinary
convex-hull extension property in all closed paracompact Hausdorff
realizations. The Bing–Hanner modification of a completion supplies the
necessary test even with bounded prescriptions and neighborhood extensions. -/
theorem isCompletelyMetrizableSpace_iff_ordinaryConvexHull_extensions
    (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y] [Nonempty Y] :
    IsCompletelyMetrizableSpace Y ↔
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
        (B : Set X), IsClosed B → (Y ≃ₜ B) →
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : C(B, E)),
          ∃ f : C(X, E), f.restrict B = g ∧ range f ⊆ convexHull ℝ (range g) := by
  constructor
  · intro hY X _ _ _ B hB e E _ _ _ g
    let : IsCompletelyMetrizableSpace Y := hY
    have : IsCompletelyMetrizableSpace B := e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
    have : MetrizableSpace B := e.symm.isEmbedding.metrizableSpace
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨T, hT, hHull, _, _, _⟩ :=
      exists_linear_extension_convexHull_three_topologies_of_metrizable_subspace (E := E)
        (Or.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hB (Or.inl inferInstance)
        ⟨(e y).val, (e y).property⟩
    exact ⟨T g, hT g, hHull g⟩
  · intro h
    let : MetricSpace Y := metrizableSpaceMetric Y
    let M := UniformSpace.Completion Y
    let A : Set M := range ((↑) : Y → M)
    let X := BingHanner M A
    let B : Set X := BingHanner.val ⁻¹' A
    let e : Y ≃ₜ A := (UniformSpace.Completion.coe_isometry (α := Y)).isEmbedding.toHomeomorph
    let k : Y ≃ₜ B := e.trans (bingHannerCoreHomeomorph A).symm
    let g := (bingHannerDistanceProfile A).restrict B
    obtain ⟨f, hf, hHull⟩ := h X B isClosed_preimage_bingHanner k (M →ᵇ ℝ) g
    have hG : IsGδ A := by
      apply (isGDelta_iff_bingHanner_distanceProfile_neighborhood_extension A (range_nonempty _)).mpr
      refine ⟨univ, isOpen_univ, subset_univ B, f.restrict univ,
        fun b ↦ DFunLike.congr_fun hf b, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hHull (mem_range_self x.val)
    have : IsCompletelyMetrizableSpace A := hG.isCompletelyMetrizableSpace
    exact e.isClosedEmbedding.IsCompletelyMetrizableSpace

end UWCommons.MichaelSelections
