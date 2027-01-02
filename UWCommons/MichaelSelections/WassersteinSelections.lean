module

public import UWCommons.MichaelSelections.SelectionApplications
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.Topology.FixedPoint.WuFixedPoint
import PaperLib.Topology.MetricSpace.TruncatedMetric
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import UWCommons.MichaelSelections.ProbabilityMeasureExtensions

/-!
# Continuous probabilities on closed fibers in complete metric spaces

Let the domain be normal and countably paracompact, and let the target be a
complete separable metric space. Every lower hemicontinuous correspondence
with nonempty closed values admits a continuous family of probability measures
with finite first moment, each concentrated on its fiber. Continuity is for
the 1-Wasserstein metric. A family prescribed on a closed subset extends
provided that it is continuous in the same metric and concentrated on the
respective fibers.

This applies the separable Banach selection result of §3, pointwise convex
hull and closure from Propositions 2.6 and 2.3, and closed-set prescription
from Example 1.3* in Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.
Kantorovich–Rubinstein duality provides the isometric Banach embedding.
The closed linear span of the Dirac image is separable, and the embedded
probabilities concentrated on each closed fiber form the closed convex
hull of its embedded Dirac measures.

Using the bounded compatible metric gives the relative statement for weakly
continuous families of arbitrary probability laws. On perfectly normal
domains, the weakly continuous measures can have support equal to their
closed fibers, and any weakly continuous probability family has lower
hemicontinuous supports. Open continuous surjections give contractive linear
averaging operators on bounded continuous Banach-valued functions. A closed
embedding of a nonempty complete separable metric space gives a linear
isometric extension operator whose values stay in the closed convex hull of
the prescribed range, as in the extension application of footnote 3.

The existence of weakly continuous probability selections on the closed
unit ball of ℓ¹(ℕ, ℝ) already characterizes normality and countable
paracompactness. For the converse, the barycenters are exact selections for
the closed convex test fibers of the bounded separable selection theorem.

-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal

namespace UWCommons.MichaelSelections

local instance wassersteinOneExponent : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

section Embedding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

private abbrev PointedTest (o : Y) := {f : Y → ℝ // LipschitzWith 1 f ∧ f o = 0}

private abbrev TestSpace (o : Y) := lp (fun _ : PointedTest o ↦ ℝ) ∞

private noncomputable def wassersteinDirac (y : Y) : WassersteinSpace 1 Y :=
  WassersteinSpace.mk (diracProba y) (hasFiniteMoment_dirac 1 y)

private theorem isometry_wassersteinDirac [StandardBorelSpace Y] : Isometry (wassersteinDirac (Y := Y)) := by
  intro x y
  rw [WassersteinSpace.edist_def]
  have h (z : Y) : (wassersteinDirac z : ProbabilityMeasure Y) = diracProba z :=
    WassersteinSpace.coe_mk _ _
  rw [h, h]
  exact wassersteinEDist_dirac_dirac (p := 1) one_ne_zero x y

private noncomputable def probabilityEvaluation (o : Y) (μ : WassersteinSpace 1 Y) :
    TestSpace o :=
  ⟨fun f ↦ ∫ y, f.val y ∂((μ : ProbabilityMeasure Y) : Measure Y), memℓp_infty <| by
    let μ' := ((μ : ProbabilityMeasure Y) : Measure Y)
    have hmoment := WassersteinSpace.hasFiniteMoment μ
    have hdist : Integrable (fun y ↦ dist y o) μ' :=
      hmoment.integrable_of_lipschitzWith (LipschitzWith.dist_left o)
    refine ⟨∫ y, dist y o ∂μ', forall_mem_range.mpr fun f ↦ ?_⟩
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hmoment.integrable_of_lipschitzWith f.prop.1).norm hdist fun y ↦ ?_)
    simpa [Real.dist_eq, f.prop.2] using f.prop.1.dist_le_mul y o⟩

omit [SecondCountableTopology Y] in
private theorem probabilityEvaluation_apply (o : Y) (μ : WassersteinSpace 1 Y)
    (f : PointedTest o) :
    probabilityEvaluation o μ f = ∫ y, f.val y ∂((μ : ProbabilityMeasure Y) : Measure Y) :=
  rfl

private theorem isometry_probabilityEvaluation [StandardBorelSpace Y] (o : Y) :
    Isometry (probabilityEvaluation o) := by
  apply Isometry.of_dist_eq
  intro μ ν
  let μ' := ((μ : ProbabilityMeasure Y) : Measure Y)
  let ν' := ((ν : ProbabilityMeasure Y) : Measure Y)
  have hμ := WassersteinSpace.hasFiniteMoment μ
  have hν := WassersteinSpace.hasFiniteMoment ν
  have hle (f : PointedTest o) :
      ∫ y, f.val y ∂μ' - ∫ y, f.val y ∂ν' ≤ dist μ ν := by
    have h := ofReal_integral_sub_integral_le_wassersteinEDist_one f.prop.1
      (hμ.integrable_of_lipschitzWith f.prop.1) (hν.integrable_of_lipschitzWith f.prop.1)
    rw [← WassersteinSpace.edist_def μ ν, edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h
  rw [dist_eq_norm]
  apply le_antisymm
  · refine lp.norm_le_of_forall_le dist_nonneg fun f ↦ ?_
    change |(∫ y, f.val y ∂μ') - ∫ y, f.val y ∂ν'| ≤ dist μ ν
    have hneg := hle ⟨fun y ↦ -f.val y, f.prop.1.neg, by simp [f.prop.2]⟩
    simp only [integral_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hle f⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [← edist_dist, WassersteinSpace.edist_def,
      wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν o]
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfo ↦ ?_
    let q : PointedTest o := ⟨f, hf, hfo⟩
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero
      (probabilityEvaluation o μ - probabilityEvaluation o ν) q)

private noncomputable def evaluationDirac (o y : Y) : TestSpace o :=
  probabilityEvaluation o (wassersteinDirac y)

omit [SecondCountableTopology Y] in
private theorem evaluationDirac_apply (o y : Y) (f : PointedTest o) :
    evaluationDirac o y f = f.val y := by
  rw [evaluationDirac, probabilityEvaluation_apply]
  have h : (wassersteinDirac y : ProbabilityMeasure Y) = diracProba y :=
    WassersteinSpace.coe_mk _ _
  rw [h]
  exact integral_dirac _ _

private theorem isometry_evaluationDirac [StandardBorelSpace Y] (o : Y) :
    Isometry (evaluationDirac o) :=
  (isometry_probabilityEvaluation o).comp (isometry_wassersteinDirac (Y := Y))

omit [SecondCountableTopology Y] in
private theorem convex_range_probabilityEvaluation (o : Y) :
    Convex ℝ (range (probabilityEvaluation o)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  have hsum : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  obtain ⟨ρ, hρ⟩ := WassersteinSpace.exists_coe_eq_smul_add_smul hsum μ ν
  refine ⟨ρ, ?_⟩
  ext f
  have hμ := (WassersteinSpace.hasFiniteMoment μ).integrable_of_lipschitzWith f.prop.1
  have hν := (WassersteinSpace.hasFiniteMoment ν).integrable_of_lipschitzWith f.prop.1
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, probabilityEvaluation_apply, hρ]
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

variable [StandardBorelSpace Y] [CompleteSpace Y]

private theorem diracHull_subset_range (o : Y) (S : Set Y) :
    closure (convexHull ℝ (evaluationDirac o '' S)) ⊆ range (probabilityEvaluation o) :=
  closure_minimal
    (convexHull_min (by rintro _ ⟨y, _, rfl⟩; exact mem_range_self (wassersteinDirac y))
      (convex_range_probabilityEvaluation o))
    (isometry_probabilityEvaluation o).isClosedEmbedding.isClosed_range

omit [CompleteSpace Y] in
private theorem probabilityEvaluation_eq_integral_dirac (o : Y) (μ : WassersteinSpace 1 Y) :
    let μ' := ((μ : ProbabilityMeasure Y) : Measure Y)
    Integrable (evaluationDirac o) μ' ∧
      probabilityEvaluation o μ = ∫ y, evaluationDirac o y ∂μ' := by
  dsimp only
  let μ' := ((μ : ProbabilityMeasure Y) : Measure Y)
  have hi : Integrable (evaluationDirac o) μ' := by
    have ho : evaluationDirac o o = 0 := by
      ext f
      simpa only [evaluationDirac_apply, lp.coeFn_zero, Pi.zero_apply] using f.prop.2
    refine ((WassersteinSpace.hasFiniteMoment μ).integrable_of_lipschitzWith
      (LipschitzWith.dist_left o)).mono'
      (isometry_evaluationDirac o).continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [← dist_zero_right, ← ho, (isometry_evaluationDirac o).dist_eq]
  refine ⟨hi, ?_⟩
  ext f
  have h := (lp.evalCLM ℝ (fun _ : PointedTest o ↦ ℝ) ∞ f).integral_comp_comm hi
  change (∫ y, evaluationDirac o y f ∂μ') = (∫ y, evaluationDirac o y ∂μ') f at h
  simpa only [evaluationDirac_apply, probabilityEvaluation_apply] using h

omit [CompleteSpace Y] in
private theorem probabilityEvaluation_mem_diracHull_iff (o : Y) {S : Set Y}
    (hS : IsClosed S) (hne : S.Nonempty) (μ : WassersteinSpace 1 Y) :
    probabilityEvaluation o μ ∈ closure (convexHull ℝ (evaluationDirac o '' S)) ↔
      ∀ᵐ y ∂((μ : ProbabilityMeasure Y) : Measure Y), y ∈ S := by
  let μ' := ((μ : ProbabilityMeasure Y) : Measure Y)
  constructor
  · intro h
    let f : PointedTest o := ⟨fun y ↦ Metric.infDist y S - Metric.infDist o S,
      by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
          (Metric.lipschitz_infDist_pt S).dist_le_mul x y, sub_self _⟩
    let L := lp.evalCLM ℝ (fun _ : PointedTest o ↦ ℝ) ∞ f
    have hzero : probabilityEvaluation o μ ∈ L ⁻¹' {-Metric.infDist o S} := by
      apply closure_minimal (t := L ⁻¹' {-Metric.infDist o S})
        (convexHull_min ?_ ((convex_singleton _).linear_preimage L.toLinearMap))
        (isClosed_singleton.preimage L.continuous) h
      rintro _ ⟨y, hy, rfl⟩
      change evaluationDirac o y f = -Metric.infDist o S
      simp [evaluationDirac_apply, f, Metric.infDist_zero_of_mem hy]
    have hint := (WassersteinSpace.hasFiniteMoment μ).integrable_of_lipschitzWith
      (Metric.lipschitz_infDist_pt S)
    have heq : (∫ y, Metric.infDist y S ∂μ') = 0 := by
      change (∫ y, (Metric.infDist y S - Metric.infDist o S) ∂μ') = -Metric.infDist o S at hzero
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul] at hzero
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg) hint).mp heq
    filter_upwards [hae] with y hy
    have hy' : Metric.infDist y S = 0 := hy
    exact (hS.mem_iff_infDist_zero hne).mpr hy'
  · intro h
    obtain ⟨hi, heq⟩ := probabilityEvaluation_eq_integral_dirac o μ
    rw [heq]
    exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      (h.mono fun y hy ↦ subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hy))) hi

end Embedding

section Selection

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A 1-Wasserstein-continuous family of probability measures concentrated on
nonempty closed lower hemicontinuous fibers extends from any closed subset. -/
theorem exists_wassersteinSelection_extend {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, WassersteinSpace 1 Y)}
    (hg : ∀ a : A, ∀ᵐ y ∂((g a : ProbabilityMeasure Y) : Measure Y), y ∈ F a.val) :
    ∃ f : C(X, WassersteinSpace 1 Y),
      (∀ x, ∀ᵐ y ∂((f x : ProbabilityMeasure Y) : Measure Y), y ∈ F x) ∧ f.restrict A = g := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim,
      ContinuousMap.ext isEmptyElim⟩
  let o := (hne hX.some).some
  let H := (Submodule.span ℝ (range (evaluationDirac o))).topologicalClosure
  have hH : IsClosed (H : Set (TestSpace o)) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace H := hH.completeSpace_coe
  let : SeparableSpace H :=
    ((isSeparable_range (isometry_evaluationDirac o).continuous).span.closure).separableSpace
  let d (y : Y) : H := ⟨evaluationDirac o y,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self y))⟩
  have hd : Continuous d := (isometry_evaluationDirac o).continuous.subtype_mk _
  let D (x : X) := closure (convexHull ℝ (d '' F x))
  have hD : LowerHemicontinuous D :=
    (lowerHemicontinuous_image_of_continuous hd hF).convexHull.closure
  have hpre (x : X) : D x = Subtype.val ⁻¹' closure (convexHull ℝ (evaluationDirac o '' F x)) := by
    change closure (convexHull ℝ (d '' F x)) = _
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change Subtype.val ⁻¹' (closure (H.subtype '' convexHull ℝ (d '' F x))) = _
    rw [H.subtype.image_convexHull, image_image]
    rfl
  have hgH (a : A) : probabilityEvaluation o (g a) ∈ H := by
    have hs : evaluationDirac o '' F a.val ⊆ H := by
      rintro _ ⟨y, _, rfl⟩
      exact (d y).prop
    exact closure_minimal (convexHull_min hs H.convex) hH
      ((probabilityEvaluation_mem_diracHull_iff o (hclosed a.val) (hne a.val) _).mpr (hg a))
  let gH : C(A, H) := ⟨fun a ↦ ⟨probabilityEvaluation o (g a), hgH a⟩,
    ((isometry_probabilityEvaluation o).continuous.comp g.continuous).subtype_mk _⟩
  obtain ⟨s, hs, hsg⟩ := exists_selection_extend_of_countablyParacompactSpace (g := gH)
    hD (fun x ↦ ((hne x).image d).convexHull.mono subset_closure)
    (fun _ ↦ (convex_convexHull ℝ _).closure) (fun _ ↦ isClosed_closure) hA (fun a ↦ by
      rw [hpre]
      exact (probabilityEvaluation_mem_diracHull_iff o (hclosed a.val) (hne a.val) _).mpr (hg a))
  have hmem (x : X) : (s x).val ∈ closure (convexHull ℝ (evaluationDirac o '' F x)) := by
    simpa only [hpre, mem_preimage] using hs x
  let e := (isometry_probabilityEvaluation o).isEmbedding.toHomeomorph
  let s' : C(X, range (probabilityEvaluation o)) :=
    ⟨fun x ↦ ⟨(s x).val, diracHull_subset_range o (F x) (hmem x)⟩,
      (continuous_subtype_val.comp s.continuous).subtype_mk _⟩
  let f : C(X, WassersteinSpace 1 Y) := ⟨e.symm ∘ s', e.symm.continuous.comp s'.continuous⟩
  have hf (x : X) : probabilityEvaluation o (f x) = (s x).val :=
    congrArg Subtype.val (e.apply_symm_apply (s' x))
  refine ⟨f, fun x ↦ (probabilityEvaluation_mem_diracHull_iff o (hclosed x) (hne x) _).mp
    ((hf x).symm ▸ hmem x), ContinuousMap.ext fun a ↦ ?_⟩
  apply (isometry_probabilityEvaluation o).injective
  exact (hf a.val).trans (congrArg Subtype.val (DFunLike.congr_fun hsg a))

/-- The 1-Wasserstein-continuous selection of probabilities with finite first moment
exists without a prescription. -/
theorem exists_wassersteinSelection {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) :
    ∃ f : C(X, WassersteinSpace 1 Y),
      ∀ x, ∀ᵐ y ∂((f x : ProbabilityMeasure Y) : Measure Y), y ∈ F x := by
  let g : C((∅ : Set X), WassersteinSpace 1 Y) :=
    ⟨fun a ↦ a.prop.elim, continuous_of_discreteTopology⟩
  obtain ⟨f, hf, _⟩ := exists_wassersteinSelection_extend hF hne hclosed isClosed_empty
    (g := g) (fun a ↦ a.prop.elim)
  exact ⟨f, hf⟩

end Selection

section WeakSelection

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def boundedWassersteinLaw {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [BoundedSpace Z] (μ : ProbabilityMeasure Z) :
    WassersteinSpace 1 Z := by
  have : Nonempty Z := Measure.nonempty_of_neZero (μ : Measure Z)
  exact WassersteinSpace.mk μ (hasFiniteMoment_of_boundedSpace (μ : Measure Z))

private theorem boundedWassersteinLaw_toProbabilityMeasure {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [BoundedSpace Z] (μ : ProbabilityMeasure Z) :
    (boundedWassersteinLaw μ : ProbabilityMeasure Z) = μ :=
  WassersteinSpace.coe_mk _ _

private theorem continuous_boundedWassersteinLaw {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [StandardBorelSpace Z]
    [BoundedSpace Z] {R : ℝ} (hR : 0 < R) (hd : ∀ x y : Z, dist x y ≤ 2 * R) :
    Continuous (boundedWassersteinLaw : ProbabilityMeasure Z → WassersteinSpace 1 Z) := by
  rw [continuous_iff_continuousAt]
  intro μ
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := (tendsto_probabilityMeasure_iff_transportCost_truncated_dist hR).mp
    (continuous_id.continuousAt (x := μ))
  simp only [min_eq_left (hd _ _), ← edist_dist,
    ← wassersteinEDist_one_eq_transportCost measurable_edist] at h
  simpa only [Function.comp_def, id_eq, ENNReal.toReal_zero, WassersteinSpace.dist_def,
    boundedWassersteinLaw_toProbabilityMeasure] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

/-- A weakly continuous family of probabilities concentrated on nonempty
closed lower hemicontinuous fibers in a complete separable metric target
extends from a closed subset. The prescribed laws may have infinite first
moment for the given metric. -/
theorem exists_probabilityMeasure_concentrated_extend_of_completeSpace {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, ProbabilityMeasure Y)}
    (hg : ∀ a : A, ∀ᵐ y ∂(g a : Measure Y), y ∈ F a.val) :
    ∃ f : C(X, ProbabilityMeasure Y),
      (∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ F x) ∧ f.restrict A = g := by
  let Z := Metric.TruncatedMetric Y
  let e : Z ≃ₜ Y := Metric.TruncatedMetric.toHomeomorph Y
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let D (x : X) : Set Z := e.symm '' F x
  have hpre (x : X) : D x = e ⁻¹' F x := e.toEquiv.image_symm_eq_preimage _
  have hD : LowerHemicontinuous D := lowerHemicontinuous_image_of_continuous e.symm.continuous hF
  have hdist (x y : Z) : dist x y ≤ 2 * (1 / 2 : ℝ) := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact Metric.TruncatedMetric.dist_le_one _ _
  let g' : C(A, WassersteinSpace 1 Z) :=
    ⟨fun a ↦ boundedWassersteinLaw ((g a).map e.symm),
      (continuous_boundedWassersteinLaw (by norm_num) hdist).comp
        ((ProbabilityMeasure.continuous_map e.symm.continuous).comp g.continuous)⟩
  have hg' (a : A) : ∀ᵐ z ∂((g' a : ProbabilityMeasure Z) : Measure Z), z ∈ D a.val := by
    rw [show (g' a : ProbabilityMeasure Z) = (g a).map e.symm from
      boundedWassersteinLaw_toProbabilityMeasure _,
      ProbabilityMeasure.toMeasure_map, e.symm.measurableEmbedding.ae_map_iff]
    exact (hg a).mono fun y hy ↦ mem_image_of_mem e.symm hy
  obtain ⟨s, hs, hsg⟩ := exists_wassersteinSelection_extend hD
    (fun x ↦ (hne x).image e.symm)
    (fun x ↦ hpre x ▸ (hclosed x).preimage e.continuous) hA hg'
  let f : C(X, ProbabilityMeasure Y) :=
    ⟨fun x ↦ (s x : ProbabilityMeasure Z).map e,
      (ProbabilityMeasure.continuous_map e.continuous).comp
        (WassersteinSpace.continuous_toProbabilityMeasure.comp s.continuous)⟩
  refine ⟨f, fun x ↦ ?_, ContinuousMap.ext fun a ↦ ?_⟩
  · change ∀ᵐ y ∂(((s x : ProbabilityMeasure Z).map e) : Measure Y), y ∈ F x
    rw [ProbabilityMeasure.toMeasure_map,
      e.measurableEmbedding.ae_map_iff]
    simpa only [hpre, mem_preimage] using hs x
  · have h := DFunLike.congr_fun hsg a
    change s a.val = g' a at h
    change (s a.val : ProbabilityMeasure Z).map e = g a
    rw [h, show (g' a : ProbabilityMeasure Z) = (g a).map e.symm from
      boundedWassersteinLaw_toProbabilityMeasure _]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp

/-- Lower hemicontinuous nonempty closed fibers in a complete separable metric
space admit weakly continuous probabilities concentrated on the fibers. -/
theorem exists_probabilityMeasure_concentrated_of_completeSpace {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) :
    ∃ f : C(X, ProbabilityMeasure Y), ∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ F x := by
  let g : C((∅ : Set X), ProbabilityMeasure Y) :=
    ⟨fun a ↦ a.prop.elim, continuous_of_discreteTopology⟩
  obtain ⟨f, hf, _⟩ := exists_probabilityMeasure_concentrated_extend_of_completeSpace
    hF hne hclosed isClosed_empty (g := g) (fun a ↦ a.prop.elim)
  exact ⟨f, hf⟩

end WeakSelection

section FullSupport

variable {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- On a perfectly normal domain, a closed-valued correspondence to a complete
separable metric space is lower hemicontinuous exactly when it is given by
the supports of a weakly continuous probability family, provided its fibers
are nonempty. -/
theorem lowerHemicontinuous_iff_exists_probabilityMeasure_support {F : X → Set Y}
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) :
    LowerHemicontinuous F ↔
      ∃ p : C(X, ProbabilityMeasure Y), ∀ x, (p x : Measure Y).support = F x := by
  constructor
  · intro hF
    let : CountablyParacompactSpace X := countablyParacompactSpace_of_perfectlyNormal
    exact exists_probabilityMeasure_support_eq_of_concentration
      (fun _ ↦ exists_probabilityMeasure_concentrated_of_completeSpace) hF hne hclosed
  · rintro ⟨p, hp⟩
    rw [← funext hp]
    exact lowerHemicontinuous_probabilityMeasure_support p

/-- A continuous surjection from a complete separable metric space onto a
perfectly normal T₁ space is open exactly when its fibers are the supports
of a weakly continuous choice of probabilities. -/
theorem isOpenMap_iff_exists_probabilityMeasure_support [T1Space X]
    (q : C(Y, X)) (hq : Function.Surjective q) :
    IsOpenMap q ↔
      ∃ p : C(X, ProbabilityMeasure Y), ∀ x, (p x : Measure Y).support = q ⁻¹' {x} := by
  rw [isOpenMap_iff_lowerHemicontinuous]
  exact lowerHemicontinuous_iff_exists_probabilityMeasure_support hq
    (fun _ ↦ isClosed_singleton.preimage q.continuous)

end FullSupport

section Averaging

variable {X Y E : Type*} [TopologicalSpace X] [MetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of a bounded continuous Banach-valued function depends
norm-continuously on a weakly varying probability measure on a separable
metric space. Push the measures to the closure of the bounded image, where
weak and 1-Wasserstein convergence agree. On that image the barycenter
map is nonexpansive by Kantorovich–Rubinstein duality. -/
theorem continuous_integral_boundedContinuousFunction_of_secondCountable (g : Y →ᵇ E) :
    Continuous (fun μ : ProbabilityMeasure Y ↦ ∫ y, g y ∂(μ : Measure Y)) := by
  let S := closure (range g)
  let Z := ↥S
  have hS : IsClosed S := isClosed_closure
  let : CompleteSpace Z := hS.completeSpace_coe
  let : SeparableSpace Z := (isSeparable_range g.continuous).closure.separableSpace
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have hbound (z : Z) : ‖z.val‖ ≤ ‖g‖ := by
    apply closure_minimal (s := range g) (t := {y | ‖y‖ ≤ ‖g‖})
      (range_subset_iff.mpr g.norm_coe_le_norm) (isClosed_le continuous_norm continuous_const)
      z.prop
  have hdist (x y : Z) : dist x y ≤ 2 * (‖g‖ + 1) := by
    change dist x.val y.val ≤ _
    rw [dist_eq_norm]
    linarith [norm_sub_le x.val y.val, hbound x, hbound y]
  let : BoundedSpace Z := Metric.boundedSpace_iff.mpr ⟨_, hdist⟩
  let k (y : Y) : Z := ⟨g y, subset_closure (mem_range_self y)⟩
  have hk : Continuous k := g.continuous.subtype_mk _
  let J (μ : WassersteinSpace 1 Z) : E := ∫ z : Z, z.val ∂((μ : ProbabilityMeasure Z) : Measure Z)
  have hJint (μ : WassersteinSpace 1 Z) :
      Integrable (Subtype.val : Z → E) ((μ : ProbabilityMeasure Z) : Measure Z) := by
    have := (μ : ProbabilityMeasure Z).prop
    exact Integrable.of_bound continuous_subtype_val.aestronglyMeasurable ‖g‖ (.of_forall hbound)
  have hJ : LipschitzWith 1 J := LipschitzWith.of_dist_le_mul fun μ ν ↦ by
    obtain ⟨L, hL, hnorm⟩ := exists_dual_vector'' ℝ (J μ - J ν)
    have htest : LipschitzWith 1 (fun z : Z ↦ L z.val) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        change dist (L x.val) (L y.val) ≤ (1 : ℝ) * dist x.val y.val
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have htransport := ofReal_integral_sub_integral_le_wassersteinEDist_one htest
      (L.integrable_comp (hJint μ)) (L.integrable_comp (hJint ν))
    rw [L.integral_comp_comm (hJint μ), L.integral_comp_comm (hJint ν)] at htransport
    change ENNReal.ofReal (L (J μ) - L (J ν)) ≤ _ at htransport
    rw [← map_sub, hnorm, ← WassersteinSpace.edist_def μ ν, edist_dist] at htransport
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, RCLike.ofReal_real_eq_id, id_eq] using
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp htransport
  have hcomp := hJ.continuous.comp
    ((continuous_boundedWassersteinLaw (by positivity) hdist).comp
      (ProbabilityMeasure.continuous_map hk))
  convert hcomp using 1
  ext μ
  dsimp only [Function.comp_apply, J]
  rw [boundedWassersteinLaw_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map,
    integral_map hk.measurable.aemeasurable continuous_subtype_val.aestronglyMeasurable]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_boundedContinuous (g : Y →ᵇ E) (μ : ProbabilityMeasure Y) :
    Integrable g (μ : Measure Y) := by
  have := μ.prop
  exact Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (.of_forall g.norm_coe_le_norm)

/-- Norm-nonincreasing averaging of bounded continuous Banach-valued functions
against a weakly continuous family of laws on a separable metric space. -/
noncomputable def boundedProbabilityAverage (p : C(X, ProbabilityMeasure Y)) :
    (Y →ᵇ E) →L[ℝ] (X →ᵇ E) := by
  let avg (g : Y →ᵇ E) (x : X) := ∫ y, g y ∂(p x : Measure Y)
  have hbound (g : Y →ᵇ E) (x : X) : ‖avg g x‖ ≤ ‖g‖ := by
    have := (p x).prop
    simpa using norm_integral_le_of_norm_le_const (μ := (p x : Measure Y)) (f := g)
      (.of_forall g.norm_coe_le_norm)
  let T : (Y →ᵇ E) →ₗ[ℝ] (X →ᵇ E) :=
    { toFun := fun g ↦ BoundedContinuousFunction.ofNormedAddCommGroup (avg g)
        ((continuous_integral_boundedContinuousFunction_of_secondCountable g).comp p.continuous)
        ‖g‖ (hbound g)
      map_add' := fun g h ↦ by
        ext x
        exact integral_add (integrable_boundedContinuous g (p x))
          (integrable_boundedContinuous h (p x))
      map_smul' := fun c g ↦ by
        ext x
        exact integral_smul c g }
  exact T.mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr (hbound g)

theorem boundedProbabilityAverage_apply (p : C(X, ProbabilityMeasure Y)) (g : Y →ᵇ E) (x : X) :
    boundedProbabilityAverage p g x = ∫ y, g y ∂(p x : Measure Y) := by
  unfold boundedProbabilityAverage
  rfl

theorem boundedProbabilityAverage_norm_le (p : C(X, ProbabilityMeasure Y)) (g : Y →ᵇ E) :
    ‖boundedProbabilityAverage p g‖ ≤ ‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
  intro x
  rw [boundedProbabilityAverage_apply]
  have := (p x).prop
  simpa using norm_integral_le_of_norm_le_const (μ := (p x : Measure Y)) (f := g)
    (.of_forall g.norm_coe_le_norm)

/-- An open continuous surjection from a complete separable metric space onto
a normal countably paracompact T₁ space has a contractive linear averaging
operator on bounded continuous functions. The operator inverts pullback and
takes values in the closed convex hull of each fiber's image. -/
theorem exists_bounded_linear_averaging_of_isOpenMap
    [CompleteSpace Y] [NormalSpace X] [CountablyParacompactSpace X] [T1Space X]
    (q : C(Y, X)) (hopen : IsOpenMap q) (hsurj : Function.Surjective q) :
    ∃ T : (Y →ᵇ E) →L[ℝ] (X →ᵇ E),
      (∀ g, ‖T g‖ ≤ ‖g‖) ∧
      (∀ f : X →ᵇ E, T (f.compContinuous q) = f) ∧
      ∀ (g : Y →ᵇ E) x, T g x ∈ closure (convexHull ℝ (g '' (q ⁻¹' {x}))) := by
  obtain ⟨p, hp⟩ := exists_probabilityMeasure_concentrated_of_completeSpace
    (isOpenMap_iff_lowerHemicontinuous.mp hopen) hsurj
    (fun _ ↦ isClosed_singleton.preimage q.continuous)
  refine ⟨boundedProbabilityAverage p, boundedProbabilityAverage_norm_le p,
    fun f ↦ ?_, fun g x ↦ ?_⟩
  · ext x
    rw [boundedProbabilityAverage_apply]
    have := (p x).prop
    calc
      (∫ y, (f.compContinuous q) y ∂(p x : Measure Y)) = ∫ _, f x ∂(p x : Measure Y) :=
        integral_congr_ae ((hp x).mono fun y hy ↦ congrArg f (mem_singleton_iff.mp hy))
      _ = f x := by simp
  · rw [boundedProbabilityAverage_apply]
    exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      ((hp x).mono fun y hy ↦ subset_closure (subset_convexHull ℝ _ (mem_image_of_mem g hy)))
      (integrable_boundedContinuous g (p x))

end Averaging

/-- The range-refined extension in footnote 3 admits a real-linear isometric
extension operator when the prescribed nonempty closed subspace is completely
metrizable and separable and the ambient space is normal and countably
paracompact. It acts on bounded continuous functions with arbitrary real
Banach values. -/
theorem exists_linearIsometry_bounded_extension_of_closedEmbedding
    {X Y E : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {i : Y → X}
    (hi : IsClosedEmbedding i) :
    ∃ T : (Y →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E),
      (∀ (g : Y →ᵇ E) y, T g (i y) = g y) ∧
      ∀ (g : Y →ᵇ E) x, T g x ∈ closure (convexHull ℝ (range g)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let e : Y ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let d : C(range i, ProbabilityMeasure Y) :=
    ⟨fun x ↦ diracProba (e.symm x), continuous_diracProba.comp e.symm.continuous⟩
  obtain ⟨p, _, hp⟩ := exists_probabilityMeasure_concentrated_extend_of_completeSpace
    (F := fun _ ↦ univ) LowerHemicontinuous.const
    (fun _ ↦ univ_nonempty) (fun _ ↦ isClosed_univ) hi.isClosed_range
    (g := d) (fun _ ↦ .of_forall fun _ ↦ mem_univ _)
  let T := boundedProbabilityAverage (E := E) p
  have hTi (g : Y →ᵇ E) (y : Y) : T g (i y) = g y := by
    have h := DFunLike.congr_fun hp (e y)
    change p (i y) = diracProba (e.symm (e y)) at h
    rw [e.symm_apply_apply] at h
    change boundedProbabilityAverage p g (i y) = g y
    rw [boundedProbabilityAverage_apply, h]
    exact integral_dirac _ _
  let S : (Y →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E) :=
    { toLinearMap := T.toLinearMap
      norm_map' := fun g ↦ le_antisymm (boundedProbabilityAverage_norm_le p g) <|
        (BoundedContinuousFunction.norm_le (norm_nonneg (T g))).mpr fun y ↦
          hTi g y ▸ (T g).norm_coe_le_norm (i y) }
  refine ⟨S, hTi, fun g x ↦ ?_⟩
  change boundedProbabilityAverage p g x ∈ _
  rw [boundedProbabilityAverage_apply]
  exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
    (.of_forall fun y ↦ subset_closure (subset_convexHull ℝ _ (mem_range_self y)))
    (integrable_boundedContinuous g (p x))

open scoped lp in
/-- Normality and countable paracompactness are equivalent to weakly
continuous probability selection on lower hemicontinuous nonempty closed
fibers in the closed unit ball of ℓ¹(ℕ, ℝ). No convexity of the fibers is
required. The converse takes the barycenter in Michael's bounded convex
test fibers from §3. -/
theorem countablyParacompactNormal_iff_hasProbabilitySelections_unitBall_lpNat
    {X : Type*} [TopologicalSpace X] :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      let B := ↥(Metric.closedBall (0 : ℓ¹(ℕ, ℝ)) 1)
      letI : MeasurableSpace B := borel B
      letI : BorelSpace B := ⟨rfl⟩
      ∀ F : X → Set B, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) →
        ∃ p : C(X, ProbabilityMeasure B), ∀ x, ∀ᵐ y ∂(p x : Measure B), y ∈ F x := by
  let B := ↥(Metric.closedBall (0 : ℓ¹(ℕ, ℝ)) 1)
  let : SeparableSpace (ℓ¹(ℕ, ℝ)) := lp.separableSpace (by simp)
  let : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  constructor
  · rintro ⟨hN, hP⟩
    let : NormalSpace X := hN
    let : CountablyParacompactSpace X := hP
    exact fun _ ↦ exists_probabilityMeasure_concentrated_of_completeSpace
  · intro select
    apply countablyParacompactNormal_iff_hasClosedConvexSelections_unitBall_lpNat.mpr
    intro F hF hne hclosed hconv hsub
    let G (x : X) : Set B := Subtype.val ⁻¹' F x
    have hG : LowerHemicontinuous G := by
      rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
      intro U hU
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
      convert lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF V hVo using 1
      ext x
      constructor
      · rintro ⟨y, hy, hyV⟩
        exact ⟨y.val, hy, hyV⟩
      · rintro ⟨y, hy, hyV⟩
        exact ⟨⟨y, hsub x hy⟩, hy, hyV⟩
    obtain ⟨p, hp⟩ := select G hG
      (fun x ↦ let ⟨y, hy⟩ := hne x; ⟨⟨y, hsub x hy⟩, hy⟩)
      (fun x ↦ (hclosed x).preimage continuous_subtype_val)
    let j : B →ᵇ ℓ¹(ℕ, ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup
      Subtype.val continuous_subtype_val 1 (fun z ↦ mem_closedBall_zero_iff.mp z.prop)
    let f : C(X, ℓ¹(ℕ, ℝ)) := ⟨fun x ↦ ∫ y, j y ∂(p x : Measure B),
      (continuous_integral_boundedContinuousFunction_of_secondCountable j).comp p.continuous⟩
    exact ⟨f, fun x ↦ (hconv x).integral_mem (hclosed x) (hp x) (integrable_boundedContinuous (Y := B) j (p x))⟩

end UWCommons.MichaelSelections
