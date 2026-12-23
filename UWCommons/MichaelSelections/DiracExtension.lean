module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import PaperLib.MeasureTheory.Function.LusinDugundji
public import UWCommons.MichaelSelections.OrdinaryConvexHullExtension

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Completion

/-!
# Extension of Dirac probability measures

This is a probability-valued application of the ordinary convex-hull
extension in Michael's *Some extension theorems for continuous functions*,
Pacific J. Math. **3** (1953), 789–806, Lemma 4.3 and the remark after
Theorem 7.1, pp. 795–796 and 804–805, <https://doi.org/10.2140/pjm.1953.3.789>.
It complements the closed convex range extension cited in footnote 3 of
*Continuous Selections. I*, <https://doi.org/10.2307/1969615>.

A weakly continuous probability family prescribed on a closed metrizable
subspace extends with each probability a finite mixture of the original
probabilities, provided that the prescribed subspace is completely
metrizable or is a Gδ. Collectionwise normality suffices, and normality
suffices when the prescribed subspace is separable.
For a prescription by point masses, the extension can be chosen so that
one compact set of prescribed points carries all the probabilities over
each compact set of parameters. This is the support conclusion from
Michael's Lemma 7.2, pp. 803–804.

If `A` is a nonempty subset of a metric space, the point masses on `A`
extend to a weakly continuous family of probability measures on `A`
over its Bing–Hanner modification precisely when `A` is a Gδ in the
original metric space. The extension can use finitely supported measures.
For the necessity, even a neighborhood extension by arbitrary probability
measures suffices. The expected truncated distance to the underlying point
vanishes exactly on the closed prescribed copy of `A`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction BigOperators

namespace UWCommons.MichaelSelections

universe u

section Extension

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] {B : Set X}
  [MetrizableSpace B] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [NormalSpace X] [MetrizableSpace B] in
private theorem exists_probabilityMeasure_family_of_mem_range
    (F : C(X, (Y →ᵇ ℝ) → ℝ))
    (hF : ∀ x, F x ∈ range (probabilityMeasureWeakEmbedding (Y := Y))) :
    ∃ f : C(X, ProbabilityMeasure Y), ∀ x, probabilityMeasureWeakEmbedding (f x) = F x := by
  let e := isEmbedding_probabilityMeasureWeakEmbedding (Y := Y)
  let s : C(X, range (probabilityMeasureWeakEmbedding (Y := Y))) :=
    ⟨fun x ↦ ⟨F x, hF x⟩, F.continuous.subtype_mk _⟩
  refine ⟨⟨e.toHomeomorph.symm ∘ s, e.toHomeomorph.symm.continuous.comp s.continuous⟩, fun x ↦ ?_⟩
  exact congrArg Subtype.val (e.toHomeomorph.apply_symm_apply (s x))

/-- Extend a weakly continuous prescribed family by probabilities whose
evaluations are finite convex combinations of the prescribed evaluations. -/
theorem exists_probabilityMeasure_extension_convexHull_of_metrizable_subspace
    (hB : IsClosed B) (hne : B.Nonempty)
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace B)
    (hG : IsCompletelyMetrizableSpace B ∨ IsGδ B) (g : C(B, ProbabilityMeasure Y)) :
    ∃ f : C(X, ProbabilityMeasure Y), f.restrict B = g ∧
      range (probabilityMeasureWeakEmbedding ∘ f) ⊆
        convexHull ℝ (range (probabilityMeasureWeakEmbedding ∘ g)) := by
  let e := isEmbedding_probabilityMeasureWeakEmbedding (Y := Y)
  let k : C(B, (Y →ᵇ ℝ) → ℝ) := ⟨probabilityMeasureWeakEmbedding ∘ g, e.continuous.comp g.continuous⟩
  obtain ⟨T, hT, hHull, _, _, _⟩ :=
    exists_linear_extension_convexHull_three_topologies_of_metrizable_subspace
      (E := (Y →ᵇ ℝ) → ℝ) hX hB hG hne
  have hk : range k ⊆ range (probabilityMeasureWeakEmbedding (Y := Y)) := by
    rintro _ ⟨b, rfl⟩
    exact mem_range_self (g b)
  have hs (x : X) : T k x ∈ range (probabilityMeasureWeakEmbedding (Y := Y)) :=
    convexHull_min hk convex_range_probabilityMeasureWeakEmbedding (hHull k (mem_range_self x))
  obtain ⟨f, hfs⟩ := exists_probabilityMeasure_family_of_mem_range (T k) hs
  refine ⟨f, ContinuousMap.ext fun b ↦ ?_, ?_⟩
  · apply e.injective
    change probabilityMeasureWeakEmbedding (f b) = k b
    exact (hfs b).trans (DFunLike.congr_fun (hT k) b)
  · rintro _ ⟨x, rfl⟩
    change probabilityMeasureWeakEmbedding (f x) ∈ convexHull ℝ (range k)
    rw [hfs]
    exact hHull k (mem_range_self x)

end Extension

section FiniteSupport

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A probability whose evaluations lie in the ordinary convex hull of
Dirac evaluations is concentrated on a finite set. -/
theorem exists_finite_ae_mem_of_mem_convexHull_dirac (μ : ProbabilityMeasure Y) {S : Set Y}
    (h : probabilityMeasureWeakEmbedding μ ∈
      convexHull ℝ ((probabilityMeasureWeakEmbedding ∘ diracProba) '' S)) :
    ∃ K : Set Y, K.Finite ∧ K ⊆ S ∧ ∀ᵐ y ∂(μ : Measure Y), y ∈ K := by
  classical
  obtain ⟨ι, _, w, F, _, hw, hF, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  have : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Finset.univ_eq_empty] at hw
    · exact hι
  choose a ha hFa using hF
  let K := range a
  have hK : K.Finite := finite_range a
  have hKne : K.Nonempty := range_nonempty _
  let d : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ min (Metric.infDist y K) 1) ((Metric.continuous_infDist_pt K).min continuous_const)
    1 fun y ↦ by
      rw [Real.norm_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
      exact min_le_right _ _
  have hd_nonneg (y : Y) : 0 ≤ d y := le_min Metric.infDist_nonneg zero_le_one
  have hd_zero (i : ι) : d (a i) = 0 := by
    change min (Metric.infDist (a i) K) 1 = 0
    rw [Metric.infDist_zero_of_mem (mem_range_self i), min_eq_left zero_le_one]
  have hI : ∫ y, d y ∂(μ : Measure Y) = 0 := by
    have hval := congrFun he d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [← probabilityMeasureWeakEmbedding_apply, ← hval]
    apply Finset.sum_eq_zero
    intro i _
    rw [← hFa i, Function.comp_apply, probabilityMeasureWeakEmbedding_apply]
    change w i * (∫ y, d y ∂Measure.dirac (a i)) = 0
    rw [integral_dirac, hd_zero, mul_zero]
  refine ⟨K, hK, range_subset_iff.mpr ha, ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg hd_nonneg (d.integrable _)).mp hI] with y hy
  by_contra hnot
  have hpos : 0 < d y := lt_min ((hK.isClosed.notMem_iff_infDist_pos hKne).mp hnot) zero_lt_one
  exact hpos.ne' hy

end FiniteSupport

section CompactControl

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] {B : Set X} [MetrizableSpace B]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A relative Dirac prescription extends to finitely supported
probabilities. The extension has a common compact set carrying the
probabilities over any compact test set, as in Michael's Lemma 7.2. -/
theorem exists_dirac_extension_with_compact_control_of_metrizable_subspace
    (hB : IsClosed B) (hne : B.Nonempty)
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace B)
    (hG : IsCompletelyMetrizableSpace B ∨ IsGδ B) (p : C(B, Y)) :
    ∃ f : C(X, ProbabilityMeasure Y), (∀ b : B, f b = diracProba (p b)) ∧
      (∀ x, ∃ S : Set Y, S.Finite ∧ S ⊆ range p ∧ ∀ᵐ y ∂(f x : Measure Y), y ∈ S) ∧
      ∀ K : Set X, IsCompact K → ∃ L : Set Y, IsCompact L ∧ L ⊆ range p ∧
        ∀ x ∈ K, ∀ᵐ y ∂(f x : Measure Y), y ∈ L := by
  obtain ⟨Z, _, j, q, hj, hq⟩ :=
    exists_closedMetricFactor_of_complete_or_isGdelta hX hB hG (ContinuousMap.id B)
  obtain ⟨b, hb⟩ := hne
  obtain ⟨w⟩ := nonempty_metricExtensionWeights hj.isClosed_range
    (show (range j).Nonempty from ⟨j ⟨b, hb⟩, mem_range_self _⟩) (q := 2) (by norm_num)
  let e := hj.isEmbedding.toHomeomorph
  let g : C(range j, Y) := p.comp ⟨e.symm, e.symm.continuous⟩
  let k : C(range j, (Y →ᵇ ℝ) → ℝ) :=
    ⟨probabilityMeasureWeakEmbedding ∘ diracProba ∘ g,
      isEmbedding_probabilityMeasureWeakEmbedding.continuous.comp
        (continuous_diracProba.comp g.continuous)⟩
  let F : C(X, (Y →ᵇ ℝ) → ℝ) :=
    ⟨fun x ↦ w.extendFun k (q x),
      (w.continuous_extendFun hj.isClosed_range (by norm_num) k).comp q.continuous⟩
  have hHull (x : X) : F x ∈ convexHull ℝ ((probabilityMeasureWeakEmbedding ∘ diracProba) ''
      (g '' w.sampleSet (q x))) := by
    rw [← image_comp]
    exact w.extendFun_mem_convexHull_sampleSet k (q x)
  have hF (x : X) : F x ∈ range (probabilityMeasureWeakEmbedding (Y := Y)) := by
    refine convexHull_min ?_ convex_range_probabilityMeasureWeakEmbedding (hHull x)
    rintro _ ⟨y, _, rfl⟩
    exact mem_range_self (diracProba y)
  obtain ⟨f, hf⟩ := exists_probabilityMeasure_family_of_mem_range F hF
  have hsample (x : X) : ∃ S : Set Y, S.Finite ∧ S ⊆ g '' w.sampleSet (q x) ∧
      ∀ᵐ y ∂(f x : Measure Y), y ∈ S := by
    apply exists_finite_ae_mem_of_mem_convexHull_dirac
    rw [hf]
    exact hHull x
  have hg : range g ⊆ range p := by
    rintro _ ⟨z, rfl⟩
    exact mem_range_self (e.symm z)
  refine ⟨f, fun a ↦ ?_, fun x ↦ ?_, fun K hK ↦ ?_⟩
  · apply isEmbedding_probabilityMeasureWeakEmbedding.injective
    rw [hf]
    change w.extendFun k (q a) = probabilityMeasureWeakEmbedding (diracProba (p a))
    rw [show q a = j a from hq a, ← show (e a).val = j a from rfl, w.extendFun_mem]
    change probabilityMeasureWeakEmbedding (diracProba (p (e.symm (e a)))) = _
    rw [e.symm_apply_apply]
  · obtain ⟨S, hS, hsub, hmu⟩ := hsample x
    exact ⟨S, hS, hsub.trans ((image_subset_range _ _).trans hg), hmu⟩
  · let L := g '' ⋃ z ∈ q '' K, w.sampleSet z
    have hL : IsCompact L :=
      (w.isCompact_image_sampleSet hj.isClosed_range (by norm_num) (hK.image q.continuous)).image
        g.continuous
    refine ⟨L, hL, (image_subset_range _ _).trans hg, fun x hx ↦ ?_⟩
    obtain ⟨S, _, hsub, hmu⟩ := hsample x
    exact hmu.mono fun y hy ↦
      image_mono (subset_iUnion₂ (q x) (mem_image_of_mem q hx)) (hsub hy)

end CompactControl

section Neighborhood

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem continuous_integral_pair :
    Continuous (fun p : (Y →ᵇ ℝ) × ProbabilityMeasure Y ↦ ∫ y, p.1 y ∂(p.2 : Measure Y)) := by
  refine continuous_prod_of_continuous_lipschitzWith _ 1
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction fun μ ↦ ?_
  refine LipschitzWith.mk_one fun f g ↦ ?_
  rw [dist_eq_norm, ← integral_sub (f.integrable _) (g.integrable _)]
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure Y))
    (C := dist f g) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist y)

variable {X M : Type*} [TopologicalSpace X] [MetricSpace M] {A : Set M}
  [MeasurableSpace A] [BorelSpace A]

/-- If the Dirac masses assigned on the preimage of a metric subset extend
to probability measures on that subset, the preimage is a Gδ. A weakly
continuous extension on any open neighborhood suffices. -/
theorem isGδ_of_dirac_neighborhood_extension (q : C(X, M)) {U : Set X} (hU : IsOpen U)
    (hAU : q ⁻¹' A ⊆ U) (f : C(U, ProbabilityMeasure A))
    (hf : ∀ a : q ⁻¹' A, f ⟨a.val, hAU a.property⟩ = diracProba ⟨q a, a.property⟩) :
    IsGδ (q ⁻¹' A) := by
  let d (x : U) : A →ᵇ ℝ := (truncatedDistanceProfile (q x)).domRestrict A
  have hd : Continuous d :=
    (BoundedContinuousFunction.continuous_compContinuous ((ContinuousMap.id M).restrict A)).comp
      (continuous_truncatedDistanceProfile.comp (q.continuous.comp continuous_subtype_val))
  let D (x : U) := ∫ a, d x a ∂(f x : Measure A)
  have hD : Continuous D := continuous_integral_pair.comp (hd.prodMk f.continuous)
  have hEq : q ⁻¹' A = Subtype.val '' (D ⁻¹' {0}) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x, hAU hx⟩, ?_, rfl⟩
      change (∫ a, d ⟨x, hAU hx⟩ a ∂(f ⟨x, hAU hx⟩ : Measure A)) = 0
      rw [hf ⟨x, hx⟩]
      rw [show (diracProba (⟨q x, hx⟩ : A) : Measure A) = Measure.dirac ⟨q x, hx⟩ from rfl,
        integral_dirac]
      change min (dist (q x) (q x)) 1 = 0
      simp
    · rintro ⟨z, hz, rfl⟩
      by_contra hn
      have hh (a : A) : 0 < d z a := by
        change 0 < min (dist (q z) a.val) 1
        have hne : q z ≠ a.val := fun he ↦ hn (show q z ∈ A from he.symm ▸ a.property)
        exact lt_min (dist_pos.mpr hne) zero_lt_one
      have hzero := (integral_eq_zero_iff_of_nonneg (fun a ↦ (hh a).le)
        ((d z).integrable (f z : Measure A))).mp (show D z = 0 from hz)
      have hfalse : ∀ᵐ _ ∂(f z : Measure A), False := hzero.mono fun a ha ↦ (hh a).ne' ha
      exact (IsProbabilityMeasure.ne_zero (μ := (f z : Measure A))) (by simpa using hfalse)
  rw [hEq]
  exact isGδ_image_subtype_of_isOpen hU (isClosed_singleton.isGδ.preimage hD)

end Neighborhood

section BingHanner

variable {M : Type*} [MetricSpace M] {A : Set M} [MeasurableSpace A] [BorelSpace A]

/-- A Gδ subset of a metric space admits a weakly continuous extension of
its point masses to finitely supported probabilities on the Bing–Hanner
modification of the ambient space. -/
theorem exists_finitelySupported_dirac_extension_bingHanner (hne : A.Nonempty) (hG : IsGδ A) :
    let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
    ∃ f : C(BingHanner M A, ProbabilityMeasure A),
      (∀ a : B, f a = diracProba ⟨a.val.val, a.property⟩) ∧
      ∀ x, ∃ K : Set A, K.Finite ∧ ∀ᵐ y ∂(f x : Measure A), y ∈ K := by
  let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
  let e := bingHannerCoreHomeomorph A
  have : MetrizableSpace B := e.isEmbedding.metrizableSpace
  let p : C(B, A) := ⟨e, e.continuous⟩
  obtain ⟨f, hf, hFinite, _⟩ := exists_dirac_extension_with_compact_control_of_metrizable_subspace
    isClosed_preimage_bingHanner (hne.preimage BingHanner.val_surjective)
    (Or.inl inferInstance) (Or.inr (isGδ_bingHanner_core_iff.mpr hG)) p
  refine ⟨f, hf, fun x ↦ ?_⟩
  obtain ⟨K, hK, _, hmu⟩ := hFinite x
  exact ⟨K, hK, hmu⟩

/-- The original subset is a Gδ exactly when the point masses extend
weakly continuously on some open neighborhood in the Bing–Hanner space. -/
theorem isGDelta_iff_bingHanner_dirac_neighborhood_extension (hne : A.Nonempty) :
    let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
    IsGδ A ↔ ∃ (U : Set (BingHanner M A)) (_ : IsOpen U) (hBU : B ⊆ U)
      (f : C(U, ProbabilityMeasure A)),
      ∀ a : B, f ⟨a.val, hBU a.property⟩ = diracProba ⟨a.val.val, a.property⟩ := by
  let B : Set (BingHanner M A) := BingHanner.val ⁻¹' A
  constructor
  · intro hG
    obtain ⟨f, hf, _⟩ := exists_finitelySupported_dirac_extension_bingHanner hne hG
    exact ⟨univ, isOpen_univ, subset_univ B, f.restrict univ, hf⟩
  · rintro ⟨U, hU, hBU, f, hf⟩
    apply isGδ_bingHanner_core_iff.mp
    exact isGδ_of_dirac_neighborhood_extension ⟨BingHanner.val, continuous_val_bingHanner⟩ hU hBU f hf

end BingHanner

/-- A nonempty metrizable space is completely metrizable exactly when its
point masses admit a weakly continuous neighborhood extension in every
closed paracompact Hausdorff realization. The forward construction has
finite supports and compact control by Michael's Lemma 7.2. -/
theorem isCompletelyMetrizableSpace_iff_dirac_neighborhood_extensions
    (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] : IsCompletelyMetrizableSpace Y ↔
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
        (B : Set X), IsClosed B → ∀ e : B ≃ₜ Y,
          ∃ (U : Set X) (_ : IsOpen U) (hBU : B ⊆ U) (f : C(U, ProbabilityMeasure Y)),
            ∀ b : B, f ⟨b.val, hBU b.property⟩ = diracProba (e b) := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  constructor
  · intro hY X _ _ _ B hB e
    let : IsCompletelyMetrizableSpace Y := hY
    have : IsCompletelyMetrizableSpace B := e.isClosedEmbedding.IsCompletelyMetrizableSpace
    have : MetrizableSpace B := e.isEmbedding.metrizableSpace
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hX := collectionwiseNormalSpace_of_paracompactHausdorff X
    obtain ⟨f, hf, _, _⟩ := exists_dirac_extension_with_compact_control_of_metrizable_subspace
      hB ⟨(e.symm y).val, (e.symm y).property⟩ (Or.inl hX) (Or.inl inferInstance) ⟨e, e.continuous⟩
    exact ⟨univ, isOpen_univ, subset_univ B, f.restrict univ, hf⟩
  · intro h
    let M := UniformSpace.Completion Y
    let A : Set M := range ((↑) : Y → M)
    let X := BingHanner M A
    let B : Set X := BingHanner.val ⁻¹' A
    let : MeasurableSpace A := borel A
    let : BorelSpace A := ⟨rfl⟩
    let e : Y ≃ₜ A := (UniformSpace.Completion.coe_isometry (α := Y)).isEmbedding.toHomeomorph
    let k : B ≃ₜ Y := (bingHannerCoreHomeomorph A).trans e.symm
    obtain ⟨U, hU, hBU, f, hf⟩ := h X B isClosed_preimage_bingHanner k
    let fA : C(U, ProbabilityMeasure A) :=
      ⟨fun x ↦ (f x).map e, (ProbabilityMeasure.continuous_map e.continuous).comp f.continuous⟩
    have hfa (b : B) : fA ⟨b.val, hBU b.property⟩ = diracProba ⟨b.val.val, b.property⟩ := by
      change (f ⟨b.val, hBU b.property⟩).map e = _
      rw [hf]
      apply Subtype.ext
      change (Measure.dirac (k b)).map e = Measure.dirac ((bingHannerCoreHomeomorph A) b)
      rw [Measure.map_dirac' e.continuous.measurable]
      exact congrArg Measure.dirac (e.apply_symm_apply ((bingHannerCoreHomeomorph A) b))
    have hG : IsGδ A := (isGDelta_iff_bingHanner_dirac_neighborhood_extension
      (range_nonempty _)).mpr ⟨U, hU, hBU, fA, hfa⟩
    have : IsCompletelyMetrizableSpace A := hG.isCompletelyMetrizableSpace
    exact e.isClosedEmbedding.IsCompletelyMetrizableSpace

end UWCommons.MichaelSelections
