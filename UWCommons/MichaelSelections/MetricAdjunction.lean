module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import UWCommons.MichaelSelections.LinearMetricExtension

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import PaperLib.Topology.MetricSpace.TruncatedMetric
import PaperLib.Topology.Metrizable.ClosedGluing
import TauCeti.Topology.MetricSpace.Kuratowski
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Hausdorff's metric adjunction theorem

R. Arens, *Extensions of functions in fully normal spaces*, Pacific J. Math.
**2** (1952), 11–23, Theorems 3.2–3.3 and Corollary 3.4, pp. 16–18,
<https://doi.org/10.2140/pjm.1952.2.11>. Arens credits the metric adjunction
and its homeomorphism refinement to Hausdorff. The construction uses the
partition of unity that supplies the convex extension in Arens's Theorem 2.4.
Arens's Theorem 4.1, which uses pseudometric extension, is cited in footnote 3
of E. Michael, *Continuous Selections. I*, Ann. of Math. **63** (1956),
361–382, <https://doi.org/10.2307/1969615>.

For a map from a closed subset of a metric space into another metric space,
take the union of the isometric target copy and the image of an extended
map in a product of normed spaces. The distance to the closed subset is a
coordinate. Where this distance is positive, division recovers an isometric
coordinate of the original point.

If the source is completely metrizable and the target metric is complete,
the adjunction can have a complete metric extending the target metric.
First give the source the complete graph metric of an extended isometric
coordinate of the prescribed map. Then the prescription is 1-Lipschitz.
For the resulting average, the distance to the target copy tends to zero
when the distance to the prescribed subset tends to zero. This gives
closedness of the adjunction in the complete product, including at limits
with zero distance coordinate.

If the prescribed map is a proper surjection, its adjunction extension
is a proper quotient map. More generally, a continuous closed surjection
from a metric space onto a T₁ space has metrizable target exactly when
each fiber has compact boundary. A closed subspace retaining each fiber
boundary and a representative of each fiber with empty boundary reduces
the result to the compact-fiber form of Hanai–Morita–Stone in PaperLib.
Complete metrizability follows for a completely metrizable source by
representing the proper image as a Gδ in its metric completion.

For a closed surjective prescription, the topological adjunction is
metrizable under the same boundary criterion. PaperLib's compatible
metric extension retains the original target distances. Its complete
metric extension, attributed to Bacon, gives the complete form. The
negative half-lines in `ℕ × ℝ` have noncompact fibers with compact
boundaries. A single collapse of the entire zero slice in `ℕ × ℝ`
has noncompact boundary and gives a nonmetrizable quotient.
-/

public section

open Set Filter Topology Metric TopologicalSpace
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

universe u v

section Coordinates

variable {X B : Type*} [MetricSpace X] [MetricSpace B] {A : Set X}

/-- An isometric coordinate also exists when the metric space is empty. -/
private noncomputable def metricCoordinate (X : Type*) [MetricSpace X] : X → X →ᵇ ℝ :=
  open Classical in
  if h : Nonempty X then TauCeti.kuratowskiEmbedding h.some else fun _ ↦ 0

private theorem isometry_metricCoordinate (X : Type*) [MetricSpace X] :
    Isometry (metricCoordinate X) := by
  classical
  by_cases h : Nonempty X
  · simpa [metricCoordinate, h] using TauCeti.isometry_kuratowskiEmbedding h.some
  · exact Isometry.of_dist_eq fun x _ ↦ (h ⟨x⟩).elim

private noncomputable def boundedMetricCoordinate (X : Type*) [MetricSpace X]
    (x : X) : TruncatedMetric X →ᵇ ℝ :=
  metricCoordinate (TruncatedMetric X) (TruncatedMetric.ofVal x)

private theorem isEmbedding_boundedMetricCoordinate (X : Type*) [MetricSpace X] :
    IsEmbedding (boundedMetricCoordinate X) :=
  (isometry_metricCoordinate (TruncatedMetric X)).isEmbedding.comp
    (TruncatedMetric.toHomeomorph X).symm.isEmbedding

private theorem isClosed_range_boundedMetricCoordinate [CompleteSpace X] :
    IsClosed (range (boundedMetricCoordinate X)) := by
  rw [show range (boundedMetricCoordinate X) = range (metricCoordinate (TruncatedMetric X)) from
    (TruncatedMetric.toHomeomorph X).symm.surjective.range_comp _]
  exact (isometry_metricCoordinate (TruncatedMetric X)).isClosedEmbedding.isClosed_range

private theorem norm_boundedMetricCoordinate_le (x : X) : ‖boundedMetricCoordinate X x‖ ≤ 1 := by
  classical
  have h : Nonempty (TruncatedMetric X) := ⟨TruncatedMetric.ofVal x⟩
  apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
  intro y
  rw [boundedMetricCoordinate, metricCoordinate, dite_eq_left h, TauCeti.kuratowskiEmbedding_apply,
    Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [dist_nonneg (x := TruncatedMetric.ofVal x) (y := y),
    TruncatedMetric.dist_le_one h.some y], by
      linarith [dist_nonneg (x := h.some) (y := y),
        TruncatedMetric.dist_le_one (TruncatedMetric.ofVal x) y]⟩

private abbrev MetricAdjunctionCoordinates (X B : Type*) [MetricSpace X] [MetricSpace B] :=
  (B →ᵇ ℝ) × ℝ × (TruncatedMetric X →ᵇ ℝ)

private noncomputable def metricAdjunctionTarget (X B : Type*) [MetricSpace X] [MetricSpace B]
    (b : B) : MetricAdjunctionCoordinates X B :=
  (metricCoordinate B b, 0, 0)

private theorem isometry_metricAdjunctionTarget :
    Isometry (metricAdjunctionTarget X B) := by
  apply Isometry.of_dist_eq
  intro b c
  change max (dist (metricCoordinate B b) (metricCoordinate B c))
    (dist (0 : ℝ × (TruncatedMetric X →ᵇ ℝ)) 0) = dist b c
  rw [dist_self, (isometry_metricCoordinate B).dist_eq, max_eq_left dist_nonneg]

private theorem isClosed_metricAdjunctionRange [CompleteSpace X] [CompleteSpace B]
    (G : C(X, B →ᵇ ℝ)) (δ : C(X, ℝ))
    (hG : ∀ x, |δ x| < 1 → ∃ b : B, dist (G x) (metricCoordinate B b) ≤ 4 * |δ x|) :
    IsClosed (range (metricAdjunctionTarget X B) ∪
      range (fun x ↦ (G x, δ x, δ x • boundedMetricCoordinate X x))) := by
  let F : C(X, MetricAdjunctionCoordinates X B) :=
    ⟨fun x ↦ (G x, δ x, δ x • boundedMetricCoordinate X x),
      G.continuous.prodMk (δ.continuous.prodMk (δ.continuous.smul
        (isEmbedding_boundedMetricCoordinate X).continuous))⟩
  have hTarget : IsClosed (range (metricAdjunctionTarget X B)) :=
    (isometry_metricAdjunctionTarget (X := X) (B := B)).isClosedEmbedding.isClosed_range
  rw [← closure_subset_iff_isClosed, closure_union, hTarget.closure_eq]
  apply union_subset subset_union_left
  intro p hp
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose u hu using hv
  have hF : Tendsto (fun n ↦ F (u n)) atTop (𝓝 p) :=
    ht.congr (fun n ↦ (hu n).symm)
  have hδ : Tendsto (fun n ↦ δ (u n)) atTop (𝓝 p.2.1) :=
    continuous_snd.fst.continuousAt.tendsto.comp hF
  by_cases hpδ : p.2.1 = 0
  · have hsmall : ∀ᶠ n in atTop, |δ (u n)| < 1 := by
      rw [hpδ] at hδ
      exact hδ.abs.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn⟩ := hsmall.exists
    obtain ⟨b, _⟩ := hG (u n) hn
    let K := range (metricCoordinate B)
    have hK : IsClosed K := (isometry_metricCoordinate B).isClosedEmbedding.isClosed_range
    have hle : infDist p.1 K ≤ 0 := by
      have hc : Continuous (fun z : B →ᵇ ℝ ↦ infDist z K) := continuous_infDist_pt K
      have hGlim : Tendsto (fun n ↦ G (u n)) atTop (𝓝 p.1) :=
        continuous_fst.continuousAt.tendsto.comp hF
      apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hGlim)
      · simpa only [hpδ, abs_zero, mul_zero] using hδ.abs.const_mul (4 : ℝ)
      · filter_upwards [hsmall] with m hm
        obtain ⟨c, hc⟩ := hG (u m) hm
        exact (infDist_le_dist_of_mem (mem_range_self c)).trans hc
    obtain ⟨c, hc⟩ := (hK.mem_iff_infDist_zero ⟨metricCoordinate B b, mem_range_self b⟩).mpr
      (le_antisymm hle infDist_nonneg)
    have hthird : p.2.2 = 0 := by
      have hlast : Tendsto (fun n ↦ δ (u n) • boundedMetricCoordinate X (u n)) atTop (𝓝 p.2.2) :=
        continuous_snd.snd.continuousAt.tendsto.comp hF
      apply tendsto_nhds_unique hlast
      apply tendsto_iff_dist_tendsto_zero.mpr
      have ht₀ : Tendsto (fun n ↦ |δ (u n)|) atTop (𝓝 0) := by
        simpa only [hpδ, abs_zero] using hδ.abs
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht₀
      · exact fun _ ↦ dist_nonneg
      · intro n
        change dist (δ (u n) • boundedMetricCoordinate X (u n)) 0 ≤ |δ (u n)|
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_boundedMetricCoordinate_le (u n))
    exact Or.inl ⟨c, Prod.ext hc (Prod.ext hpδ.symm hthird.symm)⟩
  · let recover (r : MetricAdjunctionCoordinates X B) := r.2.1⁻¹ • r.2.2
    have hr : ContinuousAt recover p :=
      (continuous_snd.fst.continuousAt.inv₀ hpδ).smul continuous_snd.snd.continuousAt
    have htRecover : Tendsto (fun n ↦ boundedMetricCoordinate X (u n)) atTop (𝓝 (recover p)) := by
      apply (hr.tendsto.comp hF).congr'
      filter_upwards [hδ.eventually (isOpen_ne.mem_nhds hpδ)] with n hn
      change (δ (u n))⁻¹ • (δ (u n) • boundedMetricCoordinate X (u n)) = _
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    obtain ⟨x, hx⟩ := isClosed_range_boundedMetricCoordinate.mem_of_tendsto
      htRecover (Eventually.of_forall fun _ ↦ mem_range_self _)
    rw [← hx] at htRecover
    have hux : Tendsto u atTop (𝓝 x) :=
      (isEmbedding_boundedMetricCoordinate X).toIsInducing.tendsto_nhds_iff.mpr htRecover
    exact Or.inr ⟨x, tendsto_nhds_unique (F.continuous.continuousAt.tendsto.comp hux) hF⟩

private theorem exists_sample_dist_le (w : MetricExtensionWeights A 2)
    (f : C(A, B)) (a : A) (x : ↥(Aᶜ)) :
    let g : C(A, B →ᵇ ℝ) :=
      ⟨metricCoordinate B ∘ f, (isometry_metricCoordinate B).continuous.comp f.continuous⟩
    ∃ b : A, dist x.val b.val ≤ 2 * infDist x.val A ∧
      dist (f b) (f a) ≤ dist (w.extendFun g x.val) (g a) := by
  classical
  let g : C(A, B →ᵇ ℝ) :=
    ⟨metricCoordinate B ∘ f, (isometry_metricCoordinate B).continuous.comp f.continuous⟩
  change ∃ b : A, _ ∧ dist (f b) (f a) ≤ dist (w.extendFun g x.val) (g a)
  let I := w.partition.finsupport x
  have hsum : ∑ i ∈ I, w.partition i x = 1 := w.partition.sum_finsupport (mem_univ x)
  have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hsum
  have hne : Nonempty B := ⟨f a⟩
  have heval (b : A) : g b (f a) = dist (f b) (f a) - dist hne.some (f a) := by
    simp [g, metricCoordinate, hne]
  let r := dist (w.extendFun g x.val) (g a)
  have hnorm : w.extendFun g x.val (f a) - g a (f a) ≤ r :=
    (le_abs_self _).trans (by
      simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist
        (f := w.extendFun g x.val) (g := g a) (f a))
  have hmean : ∑ i ∈ I, w.partition i x * dist (f (w.sample i)) (f a) ≤ r := by
    have hval : w.extendFun g x.val (f a) =
        ∑ i ∈ I, w.partition i x * (dist (f (w.sample i)) (f a) - dist hne.some (f a)) := by
      rw [w.extendFun_eq_sum_finsupport]
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heval, I]
    rw [hval, heval a, dist_self] at hnorm
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
      one_mul, zero_sub, sub_neg_eq_add, sub_add_cancel] using hnorm
  obtain ⟨i, hi, hir⟩ : ∃ i ∈ I, dist (f (w.sample i)) (f a) ≤ r := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty hI fun i hi ↦
      mul_lt_mul_of_pos_left (h i hi) (lt_of_le_of_ne (w.partition.nonneg i x)
        ((w.partition.mem_finsupport x).mp hi).symm)
    rw [← Finset.sum_mul, hsum, one_mul] at hlt
    exact hlt.not_ge hmean
  exact ⟨w.sample i, (w.dist_lt i x (subset_closure
    ((w.partition.mem_finsupport x).mp hi))).le, hir⟩

private theorem exists_sample_near_average (w : MetricExtensionWeights A 2)
    (f : C(A, B)) (hf : LipschitzWith 1 f) (x : ↥(Aᶜ)) :
    let g : C(A, B →ᵇ ℝ) :=
      ⟨metricCoordinate B ∘ f, (isometry_metricCoordinate B).continuous.comp f.continuous⟩
    ∃ b : B, dist (w.extendFun g x.val) (metricCoordinate B b) ≤ 4 * infDist x.val A := by
  intro g
  obtain ⟨i, hi⟩ := w.partition.exists_pos (mem_univ x)
  let a := w.sample i
  have ha : dist x.val a.val < 2 * infDist x.val A := w.dist_lt i x (subset_closure hi.ne')
  refine ⟨f a, mem_closedBall.mp ?_⟩
  change w.extendFun g x.val ∈ closedBall (g a) (4 * infDist x.val A)
  refine convexHull_min ?_ (convex_closedBall _ _) (w.extendFun_mem_convexHull_sampleSet g x.val)
  rw [w.sampleSet_notMem x]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  have hb := w.dist_lt j x hj
  have h := dist_triangle (w.sample j).val x.val a.val
  rw [dist_comm (w.sample j).val x.val] at h
  have hLip := hf.dist_le_mul (w.sample j) a
  rw [NNReal.coe_one, one_mul] at hLip
  change dist (f (w.sample j)) (f a) ≤ dist (w.sample j).val a.val at hLip
  rw [mem_closedBall]
  change dist (metricCoordinate B (f (w.sample j))) (metricCoordinate B (f a)) ≤ _
  rw [(isometry_metricCoordinate B).dist_eq]
  linarith

private theorem exists_metricAdjunctionCoordinates (hA : IsClosed A) (f : C(A, B)) :
    ∃ F : C(X, MetricAdjunctionCoordinates X B),
      (∀ a : A, F a = metricAdjunctionTarget X B (f a)) ∧
      (∀ x, x ∈ A ↔ (F x).2.1 = 0) ∧
      IsEmbedding (fun x : ↥(Aᶜ) ↦ F x) ∧
      (IsEmbedding f → IsEmbedding F) ∧
      (IsProperMap f → ∀ (x : X) (s : ℕ → X),
        Tendsto (F ∘ s) atTop (𝓝 (F x)) →
        ∃ y : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 y)) ∧
      (CompleteSpace X → CompleteSpace B → LipschitzWith 1 f →
        IsClosed (range (metricAdjunctionTarget X B) ∪ range F)) := by
  classical
  let δ (x : X) : ℝ := if A.Nonempty then infDist x A else 1
  have hδc : Continuous δ := by
    by_cases h : A.Nonempty
    · simpa [δ, h] using continuous_infDist_pt (s := A)
    · simpa [δ, h] using (continuous_const : Continuous (fun _ : X ↦ (1 : ℝ)))
  have hδ₀ (x : X) : x ∈ A ↔ δ x = 0 := by
    by_cases h : A.Nonempty
    · simpa [δ, h] using hA.mem_iff_infDist_zero h (x := x)
    · have he : A = ∅ := not_nonempty_iff_eq_empty.mp h
      simp [δ, he]
  let g : C(A, B →ᵇ ℝ) :=
    ⟨metricCoordinate B ∘ f, (isometry_metricCoordinate B).continuous.comp f.continuous⟩
  have hExt : ∃ G : C(X, B →ᵇ ℝ), G.restrict A = g ∧
      (∀ a : A, ∀ x : X, ∃ b : A, dist x b.val ≤ 2 * δ x ∧
        dist (f b) (f a) ≤ dist (G x) (g a)) ∧
      (LipschitzWith 1 f → ∀ x, |δ x| < 1 →
        ∃ b : B, dist (G x) (metricCoordinate B b) ≤ 4 * |δ x|) := by
    rcases A.eq_empty_or_nonempty with he | hne
    · have ha (a : A) : False := by simpa [he] using a.property
      refine ⟨ContinuousMap.const X 0, ContinuousMap.ext fun a ↦ (ha a).elim,
        fun a _ ↦ (ha a).elim, fun _ x hx ↦ ?_⟩
      have hδx : δ x = 1 := by simp [δ, he]
      exact (lt_irrefl (1 : ℝ) (by simpa only [hδx, abs_one] using hx)).elim
    · obtain ⟨w⟩ := nonempty_metricExtensionWeights hA hne (q := 2) (by norm_num)
      refine ⟨⟨w.extendFun g, w.continuous_extendFun hA (by norm_num) g⟩,
        ContinuousMap.ext fun a ↦ w.extendFun_mem g a, ?_, ?_⟩
      · intro a x
        by_cases hx : x ∈ A
        · let b : A := ⟨x, hx⟩
          refine ⟨b, ?_, ?_⟩
          · rw [(hδ₀ x).mp hx, mul_zero]
            exact (dist_self x).le
          · change dist (f b) (f a) ≤ dist (w.extendFun g b.val) (g a)
            rw [w.extendFun_mem]
            exact ((isometry_metricCoordinate B).dist_eq (f b) (f a)).ge
        · simpa only [δ, ite_eq_left hne, g, ContinuousMap.coe_mk] using
            exists_sample_dist_le w f a ⟨x, hx⟩
      · intro hLip x _
        by_cases hx : x ∈ A
        · let a : A := ⟨x, hx⟩
          refine ⟨f a, ?_⟩
          change dist (w.extendFun g a.val) (g a) ≤ _
          rw [w.extendFun_mem, dist_self]
          positivity
        · simpa only [δ, ite_eq_left hne, g, ContinuousMap.coe_mk, abs_of_nonneg infDist_nonneg] using
            exists_sample_near_average w f hLip ⟨x, hx⟩
  obtain ⟨G, hG, hsample, hnear⟩ := hExt
  let F : C(X, MetricAdjunctionCoordinates X B) :=
    ⟨fun x ↦ (G x, δ x, δ x • boundedMetricCoordinate X x),
      G.continuous.prodMk (hδc.prodMk (hδc.smul (isEmbedding_boundedMetricCoordinate X).continuous))⟩
  have hF (a : A) : F a = metricAdjunctionTarget X B (f a) := by
    have hGa : G a = g a := DFunLike.congr_fun hG a
    change (G a, δ a, δ a • boundedMetricCoordinate X a) = (g a, 0, 0)
    rw [hGa, (hδ₀ a).mp a.property, zero_smul]
  let recover (p : MetricAdjunctionCoordinates X B) : TruncatedMetric X →ᵇ ℝ := p.2.1⁻¹ • p.2.2
  have hrecover (x : X) (hx : x ∉ A) : recover (F x) = boundedMetricCoordinate X x := by
    change (δ x)⁻¹ • (δ x • boundedMetricCoordinate X x) = _
    rw [smul_smul, inv_mul_cancel₀ (fun h ↦ hx ((hδ₀ x).mpr h)), one_smul]
  have htOff {x : X} (hx : x ∉ A) {l : Filter X} (hl : Tendsto F l (𝓝 (F x))) :
      Tendsto id l (𝓝 x) := by
    have hne : (F x).2.1 ≠ 0 := fun h ↦ hx ((hδ₀ x).mpr h)
    have hr : ContinuousAt recover (F x) :=
      (continuous_snd.fst.continuousAt.inv₀ hne).smul continuous_snd.snd.continuousAt
    have havoid : ∀ᶠ y in l, (F y).2.1 ≠ 0 :=
      hl.eventually ((continuous_snd.fst : Continuous
        (fun p : MetricAdjunctionCoordinates X B ↦ p.2.1)).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hne))
    have ht := hr.tendsto.comp hl
    rw [hrecover x hx] at ht
    have hc : Tendsto (boundedMetricCoordinate X) l (𝓝 (boundedMetricCoordinate X x)) :=
      ht.congr' (havoid.mono fun y hy ↦ hrecover y fun hyA ↦ hy ((hδ₀ y).mp hyA))
    exact (isEmbedding_boundedMetricCoordinate X).toIsInducing.tendsto_nhds_iff.mpr hc
  let F₀ (x : ↥(Aᶜ)) := F x
  have hEmb : IsEmbedding F₀ := by
    apply IsInducing.isEmbedding
    apply isInducing_iff_nhds.mpr
    intro x
    have hcont : Continuous F₀ := F.continuous.comp continuous_subtype_val
    refine le_antisymm (hcont.continuousAt (x := x)).le_comap ?_
    have ht : Tendsto F₀ (comap F₀ (𝓝 (F₀ x))) (𝓝 (F₀ x)) := tendsto_comap
    have hx := htOff x.property (tendsto_map' ht)
    rw [tendsto_map'_iff, Function.id_comp] at hx
    have hx' : Tendsto id (comap F₀ (𝓝 (F₀ x))) (𝓝 x) :=
      IsInducing.subtypeVal.tendsto_nhds_iff.mpr hx
    exact tendsto_id'.mp hx'
  refine ⟨F, hF, hδ₀, hEmb, fun hf ↦ ?_, fun hf x s hs ↦ ?_, fun _ _ hf ↦ ?_⟩
  rotate_right
  · exact isClosed_metricAdjunctionRange G ⟨δ, hδc⟩ (hnear hf)
  swap
  · by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      have hGa : G x = g a := DFunLike.congr_fun hG a
      have htG : Tendsto (fun n ↦ dist (G (s n)) (g a)) atTop (𝓝 0) := by
        have ht : Tendsto (fun n ↦ G (s n)) atTop (𝓝 (G x)) :=
          continuous_fst.continuousAt.tendsto.comp hs
        simpa only [hGa, dist_self] using ht.dist (tendsto_const_nhds (x := g a))
      have htδ : Tendsto (δ ∘ s) atTop (𝓝 0) := by
        have ht : Tendsto (δ ∘ s) atTop (𝓝 (δ x)) :=
          continuous_snd.fst.continuousAt.tendsto.comp hs
        rwa [(hδ₀ x).mp hx] at ht
      choose b hbd hbf using fun n ↦ hsample a (s n)
      have hbfconv : Tendsto (fun n ↦ f (b n)) atTop (𝓝 (f a)) :=
        tendsto_iff_dist_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htG
            (fun _ ↦ dist_nonneg) hbf)
      let K := f ⁻¹' insert (f a) (range fun n ↦ f (b n))
      have hK : IsCompact K := hf.isCompact_preimage hbfconv.isCompact_insert_range
      obtain ⟨y, _, φ, hφ, hy⟩ := hK.tendsto_subseq
        (fun n ↦ mem_insert_of_mem _ (mem_range_self n))
      have hdist : Tendsto (fun n ↦ dist (s n) (b n).val) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        · simpa only [mul_zero] using htδ.const_mul (2 : ℝ)
        · exact fun _ ↦ dist_nonneg
        · exact hbd
      have hSub : Tendsto (fun n ↦ (b (φ n)).val) atTop (𝓝 y.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp hy
      refine ⟨y.val, φ, hφ, hSub.congr_dist ?_⟩
      simpa only [Function.comp_def, dist_comm] using hdist.comp hφ.tendsto_atTop
    · have ht : Tendsto F (map s atTop) (𝓝 (F x)) := tendsto_map'_iff.mpr hs
      have hu : Tendsto s atTop (𝓝 x) := by
        simpa only [Function.id_comp] using tendsto_map'_iff.mp (htOff hx ht)
      exact ⟨x, id, strictMono_id, hu⟩
  apply IsInducing.isEmbedding
  apply isInducing_iff_nhds.mpr
  intro x
  refine le_antisymm (F.continuousAt (x := x)).le_comap ?_
  let l := comap F (𝓝 (F x))
  have hl : Tendsto F l (𝓝 (F x)) := tendsto_comap
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    have hGa : G x = g a := DFunLike.congr_fun hG a
    have htG : Tendsto (fun y ↦ dist (G y) (g a)) l (𝓝 0) := by
      have ht : Tendsto G l (𝓝 (G x)) := continuous_fst.continuousAt.tendsto.comp hl
      simpa only [hGa, dist_self] using ht.dist (tendsto_const_nhds (x := g a))
    have htδ : Tendsto δ l (𝓝 0) := by
      have ht : Tendsto δ l (𝓝 (δ x)) := continuous_snd.fst.continuousAt.tendsto.comp hl
      rwa [(hδ₀ x).mp hx] at ht
    suffices ht : Tendsto id l (𝓝 x) from tendsto_id'.mp ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hball : ball a (ε / 2) ∈ comap f (𝓝 (f a)) := by
      rw [← hf.toIsInducing.nhds_eq_comap a]
      exact ball_mem_nhds a (by positivity)
    obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hball
    obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp hV
    filter_upwards [(tendsto_order.mp htG).2 η hη, (tendsto_order.mp htδ).2 (ε / 4)
      (by positivity)] with y hy hyδ
    obtain ⟨b, hb, hfb⟩ := hsample a y
    have hba : dist b.val x < ε / 2 := hsub (hηV (hfb.trans_lt hy))
    exact (dist_triangle y b.val x).trans_lt (by linarith)
  · exact tendsto_id'.mp (htOff hx hl)

end Coordinates

private theorem exists_metric_adjunction_data {X : Type u} {B : Type v} [MetricSpace X] [MetricSpace B]
    {A : Set X} (hA : IsClosed A) (f : C(A, B)) :
    ∃ (Y : Type (max u v)) (_ : MetricSpace Y) (i : B → Y) (F : C(X, Y)),
      Isometry i ∧ IsClosed (range i) ∧ F ⁻¹' range i = A ∧
      (∀ a : A, F a = i (f a)) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = F x) ∧
      (IsEmbedding f → IsEmbedding F) ∧
      (IsProperMap f → Function.Surjective f → IsProperMap F) ∧
      (CompleteSpace X → CompleteSpace B → LipschitzWith 1 f → CompleteSpace Y) := by
  obtain ⟨G, hG, hzero, hEmb, hGlobal, hSubseq, hComplete⟩ := exists_metricAdjunctionCoordinates hA f
  let j := metricAdjunctionTarget X B
  let Y := ↥(range j ∪ range G)
  let i (b : B) : Y := ⟨j b, Or.inl (mem_range_self b)⟩
  let F : C(X, Y) :=
    ⟨fun x ↦ ⟨G x, Or.inr (mem_range_self x)⟩, G.continuous.subtype_mk _⟩
  have hmem (x : X) : F x ∈ range i ↔ x ∈ A := by
    constructor
    · rintro ⟨b, hb⟩
      exact (hzero x).mpr (congrArg (fun p : Y ↦ p.val.2.1) hb).symm
    · intro hx
      exact ⟨f ⟨x, hx⟩, Subtype.ext (hG ⟨x, hx⟩).symm⟩
  have hclosed : IsClosed (range i) := by
    have heq : range i = {p : Y | p.val.2.1 = 0} := by
      ext p
      constructor
      · rintro ⟨b, rfl⟩
        rfl
      · intro hp
        rcases p.property with ⟨b, hb⟩ | ⟨x, hx⟩
        · exact ⟨b, Subtype.ext hb⟩
        · have hm := (hzero x).mpr (by simpa only [mem_ofPred_eq, hx] using hp)
          exact (show F x = p from Subtype.ext hx) ▸ (hmem x).mpr hm
    rw [heq]
    exact isClosed_eq (continuous_snd.fst.comp continuous_subtype_val) continuous_const
  let e (x : ↥(Aᶜ)) : ↥((range i)ᶜ) := ⟨F x, fun hx ↦ x.property ((hmem x).mp hx)⟩
  have he : IsEmbedding e :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp hEmb
  have hes : Function.Surjective e := by
    intro p
    rcases p.val.property with ⟨b, hb⟩ | ⟨x, hx⟩
    · exact (p.property ⟨b, Subtype.ext hb⟩).elim
    · have hFx : F x = p.val := Subtype.ext hx
      have hxA : x ∉ A := fun h ↦ p.property (hFx ▸ (hmem x).mpr h)
      exact ⟨⟨x, hxA⟩, Subtype.ext hFx⟩
  refine ⟨Y, inferInstance, i, F, ?_, hclosed, Set.ext hmem,
    fun a ↦ Subtype.ext (hG a), ?_, ?_, ?_, ?_⟩
  · exact Isometry.of_dist_eq (isometry_metricAdjunctionTarget (X := X) (B := B)).dist_eq
  · exact ⟨he.toHomeomorphOfSurjective hes, fun _ ↦ rfl⟩
  · intro hf
    exact IsEmbedding.subtypeVal.of_comp_iff.mp (hGlobal hf)
  · intro hf hfs
    have hsurj : Function.Surjective F := by
      intro p
      rcases p.property with ⟨b, hb⟩ | ⟨x, hx⟩
      · obtain ⟨a, rfl⟩ := hfs b
        exact ⟨a.val, Subtype.ext ((hG a).trans hb)⟩
      · exact ⟨x, Subtype.ext hx⟩
    refine isProperMap_iff_isCompact_preimage.mpr ⟨F.continuous, fun K hK ↦ ?_⟩
    apply isCompact_iff_isSeqCompact.mpr
    intro s hs
    obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq hs
    obtain ⟨x, rfl⟩ := hsurj p
    have ht : Tendsto (G ∘ (s ∘ φ)) atTop (𝓝 (G x)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hlim
    obtain ⟨y, ψ, hψ, hlim'⟩ := hSubseq hf x (s ∘ φ) ht
    have hFy : F y = F x := tendsto_nhds_unique (F.continuous.continuousAt.tendsto.comp hlim')
      (hlim.comp hψ.tendsto_atTop)
    exact ⟨y, show F y ∈ K from hFy.symm ▸ hp, φ ∘ ψ, hφ.comp hψ, hlim'⟩
  · intro _ _ hf
    exact (hComplete ‹_› ‹_› hf).completeSpace_coe

/-- Arens, Theorem 3.2 (Hausdorff). A continuous map from a closed subset of
a metric space extends into a metric adjunction containing the target as
a closed isometric copy. The extension gives a homeomorphism of the
complements. The map on the original closed subset need not be surjective.
If the prescribed map is an embedding, the extension is an embedding. -/
theorem exists_metric_adjunction {X : Type u} {B : Type v} [MetricSpace X] [MetricSpace B]
    {A : Set X} (hA : IsClosed A) (f : C(A, B)) :
    ∃ (Y : Type (max u v)) (_ : MetricSpace Y) (i : B → Y) (F : C(X, Y)),
      Isometry i ∧ IsClosed (range i) ∧ F ⁻¹' range i = A ∧
      (∀ a : A, F a = i (f a)) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = F x) ∧
      (IsEmbedding f → IsEmbedding F) := by
  obtain ⟨Y, mY, i, F, hi, hc, hpre, hF, he, hEmb, _, _⟩ := exists_metric_adjunction_data hA f
  exact ⟨Y, mY, i, F, hi, hc, hpre, hF, he, hEmb⟩

/-- A complete-metric form of the Hausdorff–Arens adjunction. If the
source is completely metrizable and the target is complete, the adjunction
can be made complete while retaining the precise original metric on the
target copy. The map on the closed subset is only assumed continuous. -/
theorem exists_complete_metric_adjunction {X : Type u} {B : Type v}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [MetricSpace B] [CompleteSpace B]
    {A : Set X} (hA : IsClosed A) (f : C(A, B)) :
    ∃ (Y : Type (max u v)) (_ : MetricSpace Y) (_ : CompleteSpace Y) (i : B → Y) (F : C(X, Y)),
      Isometry i ∧ IsClosed (range i) ∧ F ⁻¹' range i = A ∧
      (∀ a : A, F a = i (f a)) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = F x) ∧
      (IsEmbedding f → IsEmbedding F) ∧
      (IsProperMap f → Function.Surjective f → IsProperMap F) := by
  let := upgradeIsCompletelyMetrizable X
  let g : C(A, B →ᵇ ℝ) :=
    ⟨metricCoordinate B ∘ f, (isometry_metricCoordinate B).continuous.comp f.continuous⟩
  obtain ⟨L, hL, _⟩ := exists_continuousLinearMap_extension_convexHull (E := B →ᵇ ℝ) hA
  let G := L g
  let Z := ↥(range fun x : X ↦ (x, G x))
  have hZ : IsClosed (range fun x : X ↦ (x, G x)) := by
    have hgraph : (range fun x : X ↦ (x, G x)) = {p | G p.1 = p.2} := by
      ext p
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp⟩⟩
    rw [hgraph]
    exact isClosed_eq (G.continuous.comp continuous_fst) continuous_snd
  let : CompleteSpace Z := hZ.completeSpace_coe
  let j : X ≃ₜ Z := (isEmbedding_graph G.continuous).toHomeomorph
  let A' : Set Z := j '' A
  let jA : A ≃ₜ A' := j.image A
  let f' : C(A', B) := f.comp ⟨jA.symm, jA.symm.continuous⟩
  have hG (a : A) : G a.val = metricCoordinate B (f a) :=
    DFunLike.congr_fun (hL g) a
  have hLip : LipschitzWith 1 f' := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul]
    let a₀ := jA.symm a
    let b₀ := jA.symm b
    have ha : jA a₀ = a := jA.apply_symm_apply a
    have hb : jA b₀ = b := jA.apply_symm_apply b
    change dist (f a₀) (f b₀) ≤ dist a.val b.val
    rw [← ha, ← hb]
    change dist (f a₀) (f b₀) ≤ max (dist a₀.val b₀.val) (dist (G a₀.val) (G b₀.val))
    rw [hG, hG, (isometry_metricCoordinate B).dist_eq]
    exact le_max_right _ _
  obtain ⟨Y, mY, i, F, hi, hc, hpre, hF, ⟨e, he⟩, hEmb, hProper, hComplete⟩ :=
    exists_metric_adjunction_data (j.isClosedMap _ hA) f'
  let j₀ : ↥(Aᶜ) ≃ₜ ↥(A'ᶜ) := (j.image Aᶜ).trans
    (Homeomorph.setCongr (by simp only [A', j.image_eq_preimage_symm, preimage_compl]))
  refine ⟨Y, mY, hComplete inferInstance inferInstance hLip, i,
    F.comp ⟨j, j.continuous⟩, hi, hc, ?_, ?_, ⟨j₀.trans e, fun x ↦ he (j₀ x)⟩, ?_, ?_⟩
  · change j ⁻¹' (F ⁻¹' range i) = A
    rw [hpre, j.preimage_image]
  · intro a
    change F (jA a).val = i (f a)
    rw [hF, show f' (jA a) = f a by
      change f (jA.symm (jA a)) = f a
      rw [jA.symm_apply_apply]]
  · intro hf
    exact (hEmb (hf.comp jA.symm.isEmbedding)).comp j.isEmbedding
  · intro hf hfs
    exact (hProper (hf.comp jA.symm.isProperMap) (hfs.comp jA.symm.surjective)).comp j.isProperMap

private theorem surjective_of_adjunction {X B Y : Type*} {A : Set X} {i : B → Y}
    {f : A → B} (hf : Function.Surjective f) {F : X → Y} (hF : ∀ a : A, F a = i (f a))
    {e : ↥(Aᶜ) → ↥((range i)ᶜ)} (he : Function.Surjective e)
    (heq : ∀ x, (e x).val = F x) : Function.Surjective F := by
  intro y
  by_cases hy : y ∈ range i
  · obtain ⟨b, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a.val, hF a⟩
  · obtain ⟨x, hx⟩ := he ⟨y, hy⟩
    exact ⟨x.val, (heq x).symm.trans (congrArg Subtype.val hx)⟩

/-- Arens, Theorem 3.3 (Hausdorff). When the map of the closed subset
onto the target is a homeomorphism, its adjunction extension is a
homeomorphism onto the entire metric adjunction. -/
theorem exists_metric_adjunction_homeomorph {X : Type u} {B : Type v}
    [MetricSpace X] [MetricSpace B] {A : Set X} (hA : IsClosed A) (f : A ≃ₜ B) :
    ∃ (Y : Type (max u v)) (_ : MetricSpace Y) (i : B → Y) (F : X ≃ₜ Y),
      Isometry i ∧ IsClosed (range i) ∧ F ⁻¹' range i = A ∧ ∀ a : A, F a = i (f a) := by
  obtain ⟨Y, mY, i, F, hi, hc, hpre, hF, ⟨e, he⟩, hEmb⟩ :=
    exists_metric_adjunction hA (⟨f, f.continuous⟩ : C(A, B))
  let : MetricSpace Y := mY
  have hsurj := surjective_of_adjunction f.surjective hF e.surjective he
  exact ⟨Y, mY, i, (hEmb f.isEmbedding).toHomeomorphOfSurjective hsurj, hi, hc, hpre, hF⟩

/-- Complete-metric form of Arens's Theorem 3.3. A homeomorphism from a
closed subset of a completely metrizable space onto a complete metric
space extends to a homeomorphism onto a complete adjunction. -/
theorem exists_complete_metric_adjunction_homeomorph {X : Type u} {B : Type v}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [MetricSpace B] [CompleteSpace B]
    {A : Set X} (hA : IsClosed A) (f : A ≃ₜ B) :
    ∃ (Y : Type (max u v)) (_ : MetricSpace Y) (_ : CompleteSpace Y) (i : B → Y) (F : X ≃ₜ Y),
      Isometry i ∧ IsClosed (range i) ∧ F ⁻¹' range i = A ∧ ∀ a : A, F a = i (f a) := by
  obtain ⟨Y, mY, mC, i, F, hi, hc, hpre, hF, ⟨e, he⟩, hEmb, _⟩ :=
    exists_complete_metric_adjunction hA (⟨f, f.continuous⟩ : C(A, B))
  let : MetricSpace Y := mY
  have hsurj := surjective_of_adjunction f.surjective hF e.surjective he
  exact ⟨Y, mY, mC, i, (hEmb f.isEmbedding).toHomeomorphOfSurjective hsurj, hi, hc, hpre, hF⟩

section ClosedQuotients

/-! A continuous closed surjection from a metrizable space to a T₁ space has
metrizable target exactly when the boundary of each fiber is compact.
Equivalently, the target is first countable. For the sufficient implication,
delete the interiors of the fibers, keeping one point of each fiber with
empty boundary. The restriction to this closed subspace is proper, so the
compact-fiber form of Hanai–Morita–Stone applies. -/

/-- At each point of a first-countable target of a continuous closed map from
a metric space, the boundary of the fiber is compact. -/
theorem isCompact_frontier_fiber_of_firstCountable
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T1Space Y] [FirstCountableTopology Y]
    {q : X → Y} (hq : Continuous q) (hclosed : IsClosedMap q) (y : Y) :
    IsCompact (frontier (q ⁻¹' {y})) := by
  let A : Set X := q ⁻¹' {y}
  have hA : IsClosed A := isClosed_singleton.preimage hq
  apply isCompact_iff_isSeqCompact.mpr
  intro a ha
  by_contra h
  have hp (n : ℕ) : q (a n) = y := hA.frontier_subset (ha n)
  obtain ⟨U, hU⟩ := (𝓝 y).exists_antitone_basis
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hz (n : ℕ) : ∃ z ∉ A, q z ∈ U n ∧ dist (a n) z < r n := by
    have hfront : a n ∈ closure Aᶜ := by
      rw [closure_compl]
      exact (ha n).2
    have hV : (q ⁻¹' U n) ∩ ball (a n) (r n) ∈ 𝓝 (a n) := by
      refine inter_mem (hq.continuousAt.preimage_mem_nhds ?_) (ball_mem_nhds _ (hr n))
      rw [hp]
      exact hU.mem n
    obtain ⟨z, ⟨hzU, hzD⟩, hzA⟩ := mem_closure_iff_nhds.mp hfront _ hV
    exact ⟨z, hzA, hzU, by simpa only [mem_ball, dist_comm] using hzD⟩
  choose z hzA hzU hdist using hz
  have hclose : Tendsto (fun n ↦ dist (a n) (z n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
  have hZ : IsClosed (range z) := isClosed_range_of_not_tendsto fun x φ hφ hlim ↦ by
    have ht : Tendsto (a ∘ φ) atTop (𝓝 x) :=
      hlim.congr_dist (by simpa only [Function.comp_def, dist_comm] using hclose.comp hφ.tendsto_atTop)
    exact h ⟨x, isClosed_frontier.mem_of_tendsto ht (.of_forall fun n ↦ ha (φ n)), φ, hφ, ht⟩
  have hy : y ∉ q '' range z := by
    rintro ⟨_, ⟨n, rfl⟩, he⟩
    exact hzA n he
  obtain ⟨n, hn⟩ := hU.mem_iff.mp ((hclosed _ hZ).isOpen_compl.mem_nhds hy)
  exact hn (hzU n) (mem_image_of_mem q (mem_range_self n))

/-- Remove the interiors of the fibers of a continuous surjection. Keep one
representative in each fiber with empty boundary. The resulting subspace is
closed, maps onto the target, and has compact fibers whenever the original
fibers have compact boundaries. -/
private theorem exists_isClosed_restriction_of_compact_frontier_fibers
    {X Y : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
    {q : X → Y} (hq : Continuous q) (hsurj : Function.Surjective q)
    (hcompact : ∀ y, IsCompact (frontier (q ⁻¹' {y}))) :
    ∃ Z : Set X, IsClosed Z ∧ Function.Surjective (q ∘ (Subtype.val : Z → X)) ∧
      (∀ y, IsCompact ((q ∘ (Subtype.val : Z → X)) ⁻¹' {y})) ∧
      (∀ x, x ∉ Z → x ∈ interior (q ⁻¹' {q x})) := by
  classical
  choose a ha using hsurj
  let F (y : Y) := q ⁻¹' ({y} : Set Y)
  let R (y : Y) : Set X := if (frontier (F y)).Nonempty then ∅ else {a y}
  have hFc (y : Y) : IsClosed (F y) := isClosed_singleton.preimage hq
  have hR (y : Y) : R y ⊆ F y := by
    by_cases hy : (frontier (F y)).Nonempty
    · simp [R, hy]
    · simpa [R, hy, F] using ha y
  have hRc (y : Y) : IsClosed (R y) := by
    by_cases hy : (frontier (F y)).Nonempty <;> simp [R, hy]
  have hRcap (y : Y) : IsCompact (R y) := by
    by_cases hy : (frontier (F y)).Nonempty <;> simp [R, hy]
  let Z := (⋃ y, interior (F y) \ R y)ᶜ
  have hZ : IsClosed Z := (isOpen_iUnion fun y ↦ isOpen_interior.sdiff (hRc y)).isClosed_compl
  have htrace (y : Y) : F y ∩ Z = frontier (F y) ∪ R y := by
    ext x
    constructor
    · rintro ⟨hx, hxZ⟩
      by_cases hi : x ∈ interior (F y)
      · refine Or.inr ?_
        by_contra hr
        exact hxZ (mem_iUnion_of_mem y ⟨hi, hr⟩)
      · exact Or.inl ⟨(hFc y).closure_eq.symm ▸ hx, hi⟩
    · intro hx
      have hxy : x ∈ F y := hx.elim (fun h ↦ (hFc y).frontier_subset h) (fun h ↦ hR y h)
      refine ⟨hxy, ?_⟩
      change x ∉ ⋃ y, interior (F y) \ R y
      intro h
      obtain ⟨z, hzi, hzR⟩ := mem_iUnion.mp h
      have hz : q x = z := interior_subset hzi
      have hy : q x = y := hxy
      have he : z = y := hz.symm.trans hy
      rw [he] at hzi hzR
      exact hx.elim (fun hf ↦ hf.2 hzi) hzR
  have hsurjZ : Function.Surjective (q ∘ (Subtype.val : Z → X)) := by
    intro y
    have hne : (frontier (F y) ∪ R y).Nonempty := by
      by_cases hy : (frontier (F y)).Nonempty
      · exact hy.mono subset_union_left
      · simp [R, hy]
    obtain ⟨x, hx, hxZ⟩ := htrace y ▸ hne
    exact ⟨⟨x, hxZ⟩, hx⟩
  refine ⟨Z, hZ, hsurjZ, fun y ↦ ?_, fun x hx ↦ ?_⟩
  · apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    change IsCompact ((Subtype.val : Z → X) '' (Subtype.val ⁻¹' F y))
    rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    change IsCompact (F y ∩ Z)
    rw [htrace]
    exact (hcompact y).union (hRcap y)
  · have h : x ∈ ⋃ y, interior (F y) \ R y := by simpa [Z] using hx
    obtain ⟨y, hy, _⟩ := mem_iUnion.mp h
    have he : q x = y := interior_subset hy
    rwa [he]

/-- For a continuous closed surjection from a metric space onto a T₁ space,
first countability, metrizability, and compact boundaries of all fibers
are equivalent. -/
theorem metrizableSpace_iff_compact_frontier_fibers
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T1Space Y]
    {q : X → Y} (hq : Continuous q) (hclosed : IsClosedMap q) (hsurj : Function.Surjective q) :
    (MetrizableSpace Y ↔ ∀ y, IsCompact (frontier (q ⁻¹' {y}))) ∧
      (FirstCountableTopology Y ↔ MetrizableSpace Y) := by
  have hforward (h : FirstCountableTopology Y) (y : Y) :
      IsCompact (frontier (q ⁻¹' {y})) :=
    isCompact_frontier_fiber_of_firstCountable hq hclosed y
  have hback (h : ∀ y, IsCompact (frontier (q ⁻¹' {y}))) : MetrizableSpace Y := by
    obtain ⟨Z, hZ, hs, hc, _⟩ := exists_isClosed_restriction_of_compact_frontier_fibers hq hsurj h
    exact (hclosed.comp hZ.isClosedMap_subtype_val).metrizableSpace_of_isCompact_preimage
      (hq.comp continuous_subtype_val) hs hc
  exact ⟨⟨fun _ ↦ hforward inferInstance, hback⟩, ⟨fun h ↦ hback (hforward h), fun _ ↦ inferInstance⟩⟩

/-- A proper continuous surjection from a completely metrizable space has
completely metrizable target. In the completion of a compatible target
metric, cover the image at each scale by open sets whose traces lift into
finitely many source balls. A sequence approaching a point in every such
cover lifts to a totally bounded sequence. Its convergent subsequence puts
the point back in the image, giving a Gδ representation. -/
theorem isCompletelyMetrizableSpace_of_proper_surjection
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsProperMap q) (hsurj : Function.Surjective q) :
    IsCompletelyMetrizableSpace Y := by
  let := upgradeIsCompletelyMetrizable X
  have : MetrizableSpace Y := hq.metrizableSpace_of_metrizableSpace hsurj
  let : MetricSpace Y := metrizableSpaceMetric Y
  let C := UniformSpace.Completion Y
  let c : Y → C := UniformSpace.Completion.coe'
  have hc : IsEmbedding c := (UniformSpace.Completion.isUniformEmbedding_coe Y).isEmbedding
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hsmall (n : ℕ) (y : Y) :
      ∃ t : Set X, t.Finite ∧ q ⁻¹' {y} ⊆ ⋃ x ∈ t, ball x (r n) := by
    obtain ⟨t, _, hfin, hcov⟩ :=
      (hq.isCompact_preimage (isCompact_singleton (x := y))).finite_cover_balls (hr n)
    exact ⟨t, hfin, hcov⟩
  choose t ht hcov using hsmall
  let B (n : ℕ) (y : Y) := ⋃ x ∈ t n y, ball x (r n)
  let V (n : ℕ) (y : Y) := (q '' (B n y)ᶜ)ᶜ
  have hVo (n : ℕ) (y : Y) : IsOpen (V n y) :=
    (hq.isClosedMap _ (isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ isOpen_ball).isClosed_compl).isOpen_compl
  have hVy (n : ℕ) (y : Y) : y ∈ V n y := by
    rintro ⟨x, hx, he⟩
    exact hx (hcov n y he)
  have hlift (n : ℕ) (y : Y) {x : X} (hx : q x ∈ V n y) : x ∈ B n y := by
    by_contra he
    exact hx (mem_image_of_mem q he)
  choose W hWo hW using fun n y ↦ hc.isInducing.isOpen_iff.mp (hVo n y)
  have hrange : range c = ⋂ n, ⋃ y, W n y := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact mem_iInter.mpr fun n ↦ mem_iUnion.mpr ⟨y, show y ∈ c ⁻¹' W n y from hW n y ▸ hVy n y⟩
    · intro z hz
      have hd : DenseRange (c ∘ q) := by
        intro z
        rw [hsurj.range_comp]
        exact UniformSpace.Completion.denseRange_coe z
      obtain ⟨f, hf, hfz⟩ := mem_closure_iff_seq_limit.mp (hd z)
      choose x hx using hf
      have hxz : Tendsto (c ∘ q ∘ x) atTop (𝓝 z) := hfz.congr fun n ↦ (hx n).symm
      have hxb : TotallyBounded (range x) := by
        apply Metric.totallyBounded_iff.mpr
        intro ε hε
        obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds hε)).exists
        obtain ⟨y, hzy⟩ := mem_iUnion.mp (mem_iInter.mp hz n)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hxz.eventually ((hWo n y).mem_nhds hzy))
        refine ⟨t n y ∪ x '' (↑(Finset.range N) : Set ℕ),
          (ht n y).union ((Finset.range N).finite_toSet.image x), ?_⟩
        rintro _ ⟨k, rfl⟩
        by_cases hk : N ≤ k
        · have hv : q (x k) ∈ V n y := hW n y ▸ hN k hk
          obtain ⟨b, hb⟩ := mem_iUnion.mp (hlift n y hv)
          obtain ⟨hbt, hbk⟩ := mem_iUnion.mp hb
          exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr
            ⟨Or.inl hbt, ball_subset_ball hn.le hbk⟩⟩
        · exact mem_iUnion.mpr ⟨x k, mem_iUnion.mpr
            ⟨Or.inr (mem_image_of_mem x (Finset.mem_range.mpr (lt_of_not_ge hk))),
              mem_ball_self hε⟩⟩
      have hxc : IsCompact (closure (range x)) :=
        isCompact_iff_totallyBounded_isComplete.mpr ⟨hxb.closure, isClosed_closure.isComplete⟩
      obtain ⟨a, _, φ, hφ, ha⟩ := hxc.tendsto_subseq
        (fun n ↦ subset_closure (mem_range_self n))
      have hlim := (hc.continuous.comp hq.continuous).continuousAt.tendsto.comp ha
      exact ⟨q a, tendsto_nhds_unique hlim (hxz.comp hφ.tendsto_atTop)⟩
  have hG : IsGδ (range c) := hrange ▸ IsGδ.iInter
    (fun n ↦ (isOpen_iUnion (hWo n)).isGδ)
  let : IsCompletelyMetrizableSpace (range c) :=
    TauCeti.isGδ_iff_isCompletelyMetrizableSpace.mp hG
  exact hc.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- For a continuous closed surjection from a completely metrizable space
with compact fiber boundaries, the target is completely metrizable. -/
theorem isCompletelyMetrizableSpace_of_compact_frontier_fibers
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    [TopologicalSpace Y] [T1Space Y] {q : X → Y}
    (hq : Continuous q) (hclosed : IsClosedMap q) (hsurj : Function.Surjective q)
    (hcompact : ∀ y, IsCompact (frontier (q ⁻¹' {y}))) : IsCompletelyMetrizableSpace Y := by
  obtain ⟨Z, hZ, hs, hc, _⟩ :=
    exists_isClosed_restriction_of_compact_frontier_fibers hq hsurj hcompact
  have := hZ.isCompletelyMetrizableSpace
  exact isCompletelyMetrizableSpace_of_proper_surjection
    (isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hq.comp continuous_subtype_val, hclosed.comp hZ.isClosedMap_subtype_val, hc⟩) hs

end ClosedQuotients

/-- For a continuous closed surjection on the attaching subset, the
topological adjunction is a closed quotient of the original space. Its
fibers over the embedded target are exactly the prescribed fibers, and
every point outside that copy has a singleton fiber. -/
private theorem exists_closed_quotient_adjunction
    {X : Type u} {B : Type v} [MetricSpace X] [MetricSpace B] {A : Set X}
    (hA : IsClosed A) (f : C(A, B)) (hfs : Function.Surjective f) (hfc : IsClosedMap f) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (i : B → Y) (q : C(X, Y)),
      IsClosedEmbedding i ∧ IsQuotientMap q ∧ IsClosedMap q ∧
      (∀ b, q ⁻¹' {i b} = Subtype.val '' (f ⁻¹' {b})) ∧
      q ⁻¹' range i = A ∧ (∀ a : A, q a = i (f a)) ∧
      (∀ x ∉ A, q ⁻¹' {q x} = {x}) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = q x) := by
  obtain ⟨W, mW, j, F, hji, _, hpre, hF, ⟨e, he⟩, _⟩ := exists_metric_adjunction hA f
  let : MetricSpace W := mW
  let Y := Quotient (Setoid.ker F)
  let q : C(X, Y) := ⟨Quotient.mk _, isQuotientMap_quotient_mk'.continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hsurj := surjective_of_adjunction hfs hF e.surjective he
  let j₀ : Y → W := Quotient.lift F (fun _ _ h ↦ h)
  have hbij : Function.Bijective j₀ := by
    constructor
    · intro x y h
      induction x, y using Quotient.ind₂ with
      | _ x y => exact Quotient.sound h
    · intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨q x, rfl⟩
  let J := Equiv.ofBijective j₀ hbij
  let i : B → Y := J.symm ∘ j
  have hqeq (x x' : X) : q x = q x' ↔ F x = F x' := Quotient.eq
  have hi (x : X) (b : B) : q x = i b ↔ F x = j b := by
    change q x = J.symm (j b) ↔ J (q x) = j b
    rw [Equiv.eq_symm_apply]
  have hqi (a : A) : q a = i (f a) := (hi a _).mpr (hF a)
  have hmem (x : X) : F x ∈ range j ↔ x ∈ A :=
    show x ∈ F ⁻¹' range j ↔ x ∈ A by rw [hpre]
  have hpre' : q ⁻¹' range i = A := by
    ext x
    change (∃ b, i b = q x) ↔ x ∈ A
    simp only [show ∀ b, i b = q x ↔ j b = F x from fun b ↦
      eq_comm.trans ((hi x b).trans eq_comm)]
    exact hmem x
  have hsing (x : X) (hx : x ∉ A) : q ⁻¹' {q x} = {x} := by
    ext x'
    change q x' = q x ↔ x' = x
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg q h⟩
    have hh := (hqeq _ _).mp h
    have hx' : x' ∉ A := fun ha ↦ hx ((hmem x).mp (hh ▸ (hmem x').mpr ha))
    have hz : e ⟨x', hx'⟩ = e ⟨x, hx⟩ :=
      Subtype.ext ((he ⟨x', hx'⟩).trans (hh.trans (he ⟨x, hx⟩).symm))
    exact congrArg Subtype.val (e.injective hz)
  have hfib (b : B) : q ⁻¹' {i b} = Subtype.val '' (f ⁻¹' {b}) := by
    ext x
    change q x = i b ↔ _
    constructor
    · intro h
      have hx := (hmem x).mp ⟨b, ((hi x b).mp h).symm⟩
      let a : A := ⟨x, hx⟩
      exact ⟨a, hji.injective ((hF a).symm.trans ((hi x b).mp h)), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact (hqi a).trans (congrArg i ha)
  have hclosed : IsClosedMap q := by
    intro K hK
    apply hq.isCoinducing.isClosed_preimage.mp
    have hs : q ⁻¹' (q '' K) = K ∪ Subtype.val '' (f ⁻¹' (f '' (Subtype.val ⁻¹' K))) := by
      ext x
      constructor
      · rintro ⟨z, hz, heq⟩
        by_cases hx : x ∈ A
        · let a : A := ⟨x, hx⟩
          have hz' : z ∈ Subtype.val '' (f ⁻¹' {f a}) :=
            hfib (f a) ▸ (heq.trans (hqi a) : q z = i (f a))
          obtain ⟨b, hb, rfl⟩ := hz'
          exact Or.inr ⟨a, ⟨b, hz, hb⟩, rfl⟩
        · have hh : z ∈ q ⁻¹' {q x} := heq
          rw [hsing x hx] at hh
          exact Or.inl ((mem_singleton_iff.mp hh) ▸ hz)
      · rintro (hx | ⟨a, ⟨b, hb, heq⟩, rfl⟩)
        · exact mem_image_of_mem q hx
        · exact ⟨b, hb, (hqi b).trans ((congrArg i heq).trans (hqi a).symm)⟩
    rw [hs]
    exact hK.union (hA.isClosedMap_subtype_val _
      ((hfc _ (hK.preimage continuous_subtype_val)).preimage f.continuous))
  have hiEmb : IsClosedEmbedding i := by
    have hic : Continuous i :=
      (hfc.isQuotientMap f.continuous hfs).continuous_iff.mpr
        (show Continuous (i ∘ f) by
          rw [show i ∘ f = q ∘ Subtype.val from funext fun a ↦ (hqi a).symm]
          exact q.continuous.comp continuous_subtype_val)
    have hicl : IsClosedMap i := by
      intro K hK
      have heq : i '' K = q '' (Subtype.val '' (f ⁻¹' K)) := by
        ext y
        constructor
        · rintro ⟨b, hb, rfl⟩
          obtain ⟨a, rfl⟩ := hfs b
          exact ⟨a, ⟨a, hb, rfl⟩, hqi a⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨f a, ha, (hqi a).symm⟩
      rw [heq]
      exact hclosed _ (hA.isClosedMap_subtype_val _ (hK.preimage f.continuous))
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap hic
      (J.symm.injective.comp hji.injective) hicl
  let g (x : ↥(Aᶜ)) : ↥((range i)ᶜ) :=
    ⟨q x, fun hx ↦ x.property (hpre' ▸ (show x.val ∈ q ⁻¹' range i from hx))⟩
  have hg : Continuous g := (q.continuous.comp continuous_subtype_val).subtype_mk _
  have hgc : IsClosedMap g := by
    intro K hK
    obtain ⟨L, hL, hLK⟩ := IsInducing.subtypeVal.isClosed_iff.mp hK
    rw [← hLK]
    have hs : g '' (Subtype.val ⁻¹' L) =
        (Subtype.val : ↥((range i)ᶜ) → Y) ⁻¹' (q '' L) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_image_of_mem q hx
      · rintro ⟨x, hxL, hxy⟩
        have hxA : x ∉ A := fun h ↦ y.property (hxy ▸
          (show x ∈ q ⁻¹' range i from hpre'.symm ▸ h))
        exact ⟨⟨x, hxA⟩, hxL, Subtype.ext hxy⟩
    rw [hs]
    exact (hclosed _ hL).preimage continuous_subtype_val
  have hgb : Function.Bijective g := by
    constructor
    · intro x y h
      have hh : x.val ∈ q ⁻¹' {q y.val} := congrArg Subtype.val h
      rw [hsing y y.property] at hh
      exact Subtype.ext hh
    · intro y
      obtain ⟨x, hx⟩ := hq.surjective y.val
      have hxA : x ∉ A := fun h ↦ y.property
        (hx ▸ (show x ∈ q ⁻¹' range i from hpre'.symm ▸ h))
      exact ⟨⟨x, hxA⟩, Subtype.ext hx⟩
  have hgEmb := (IsClosedEmbedding.of_continuous_injective_isClosedMap hg hgb.1 hgc).isEmbedding
  let E := hgEmb.toHomeomorphOfSurjective hgb.2
  exact ⟨Y, inferInstance, i, q, hiEmb, hq, hclosed, hfib, hpre', hqi, hsing, ⟨E, fun _ ↦ rfl⟩⟩

private theorem adjunction_fibers_compact_frontier
    {X Y B : Type*} [MetricSpace X] [TopologicalSpace Y] {A : Set X}
    {f : A → B} {q : X → Y} {i : B → Y}
    (hq : Function.Surjective q) (hqi : ∀ a : A, q a = i (f a))
    (hfib : ∀ b, q ⁻¹' {i b} = Subtype.val '' (f ⁻¹' {b}))
    (hsing : ∀ x ∉ A, q ⁻¹' {q x} = {x})
    (hcompact : ∀ b, IsCompact (frontier (Subtype.val '' (f ⁻¹' {b})))) :
    ∀ y, IsCompact (frontier (q ⁻¹' {y})) := by
  intro y
  obtain ⟨x, rfl⟩ := hq y
  by_cases hx : x ∈ A
  · rw [hqi ⟨x, hx⟩, hfib]
    exact hcompact _
  · rw [hsing x hx]
    exact isCompact_singleton.of_isClosed_subset isClosed_frontier
      isClosed_singleton.frontier_subset

open PaperLib.TopologicalSpace in
/-- Arens's adjunction for a closed surjection from a closed subset can be
realized by a closed quotient map into a metric space if and only if every
prescribed fiber has compact boundary in the original source. The metric
retains the prescribed target distances and the quotient restricts to a
homeomorphism of the complements. -/
theorem exists_metric_quotient_adjunction_iff {X : Type u} {B : Type v}
    [MetricSpace X] [MetricSpace B] {A : Set X} (hA : IsClosed A) (f : C(A, B))
    (hfs : Function.Surjective f) (hfc : IsClosedMap f) :
    (∃ (Y : Type u) (_ : MetricSpace Y) (i : B → Y) (q : C(X, Y)),
      Isometry i ∧ IsClosed (range i) ∧ IsQuotientMap q ∧ IsClosedMap q ∧
      (∀ b, q ⁻¹' {i b} = Subtype.val '' (f ⁻¹' {b})) ∧
      q ⁻¹' range i = A ∧ (∀ a : A, q a = i (f a)) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = q x)) ↔
      ∀ b, IsCompact (frontier (Subtype.val '' (f ⁻¹' {b}))) := by
  constructor
  · rintro ⟨Y, mY, i, q, _, _, _, hqc, hfib, _, _, _⟩ b
    let : MetricSpace Y := mY
    rw [← hfib]
    exact isCompact_frontier_fiber_of_firstCountable q.continuous hqc (i b)
  · intro hcompact
    obtain ⟨Y, tY, i, q, hi, hq, hqc, hfib, hpre, hqi, hsing, he⟩ :=
      exists_closed_quotient_adjunction hA f hfs hfc
    let : TopologicalSpace Y := tY
    have : T1Space Y := ⟨fun y ↦ by
      obtain ⟨x, rfl⟩ := hq.surjective y
      rw [← image_singleton]
      exact hqc _ isClosed_singleton⟩
    have hc := adjunction_fibers_compact_frontier hq.surjective hqi hfib hsing hcompact
    have : MetrizableSpace Y :=
      (metrizableSpace_iff_compact_frontier_fibers q.continuous hqc hq.surjective).1.mpr hc
    let j := hi.isEmbedding.toHomeomorph
    let m : CompatibleMetric (range i) :=
      PaperLib.Topology.IsEmbedding.comapCompatibleMetric j.symm.isEmbedding (CompatibleMetric.ofSelf B)
    obtain ⟨w, hw⟩ := CompatibleMetric.exists_restrict_eq_of_isClosed hi.isClosed_range m
    let : MetricSpace Y := w.toMetricSpace
    refine ⟨Y, w.toMetricSpace, i, q, Isometry.of_dist_eq fun a b ↦ ?_,
      hi.isClosed_range, hq, hqc, hfib, hpre, hqi, he⟩
    change w (i a) (i b) = dist a b
    change w.restrict (range i) (j a) (j b) = _
    rw [hw]
    change dist (j.symm (j a)) (j.symm (j b)) = _
    rw [j.symm_apply_apply, j.symm_apply_apply]

open PaperLib.TopologicalSpace in
/-- Complete version of the metric quotient adjunction for a closed
surjection. Compact fiber boundaries suffice, even with noncompact fibers.
The prescribed complete metric on the attached target is retained. -/
theorem exists_complete_metric_quotient_adjunction {X : Type u} {B : Type v}
    [MetricSpace X] [CompleteSpace X] [MetricSpace B] [CompleteSpace B]
    {A : Set X} (hA : IsClosed A) (f : C(A, B))
    (hfs : Function.Surjective f) (hfc : IsClosedMap f)
    (hcompact : ∀ b, IsCompact (frontier (Subtype.val '' (f ⁻¹' {b})))) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (i : B → Y) (q : C(X, Y)),
      Isometry i ∧ IsClosed (range i) ∧ IsQuotientMap q ∧ IsClosedMap q ∧
      (∀ b, q ⁻¹' {i b} = Subtype.val '' (f ⁻¹' {b})) ∧
      q ⁻¹' range i = A ∧ (∀ a : A, q a = i (f a)) ∧
      (∃ e : ↥(Aᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x, (e x).val = q x) := by
  obtain ⟨Y, mY, i, q, hi, hic, hq, hqc, hfib, hpre, hqi, he⟩ :=
    (exists_metric_quotient_adjunction_iff hA f hfs hfc).mpr hcompact
  let : MetricSpace Y := mY
  have hc (y : Y) : IsCompact (frontier (q ⁻¹' {y})) :=
    isCompact_frontier_fiber_of_firstCountable q.continuous hqc y
  let : IsCompletelyMetrizableSpace Y :=
    isCompletelyMetrizableSpace_of_compact_frontier_fibers q.continuous hqc hq.surjective hc
  let d := CompatibleMetric.ofSelf Y
  have hiDist (a b : B) : d (i a) (i b) = dist a b := hi.dist_eq a b
  have hcomp : (d.restrict (range i)).IsComplete := by
    let m := (d.restrict (range i)).toMetricSpace
    let j := hi.isEmbedding.toHomeomorph
    have hj : @Isometry B (range i) _ m.toPseudoEMetricSpace j :=
      @Isometry.of_dist_eq B (range i) _ m.toPseudoMetricSpace j hiDist
    have hju := @Isometry.isUniformEmbedding B (range i) _ m.toPseudoEMetricSpace j hj
    have hj₀ := @IsUniformEmbedding.isUniformInducing B (range i) _ m.toUniformSpace j hju
    exact (@IsUniformInducing.completeSpace_congr B (range i) _ m.toUniformSpace j
      hj₀ j.surjective).mp inferInstance
  obtain ⟨w, hwc, hw⟩ := CompatibleMetric.exists_isComplete_restrict_eq_of_isClosed hic hcomp
  let : MetricSpace Y := w.toMetricSpace
  refine ⟨Y, w.toMetricSpace, hwc, i, q, Isometry.of_dist_eq fun a b ↦ ?_,
    hic, hq, hqc, hfib, hpre, hqi, he⟩
  change w.restrict (range i) ⟨i a, mem_range_self a⟩ ⟨i b, mem_range_self b⟩ = dist a b
  rw [hw]
  exact hiDist a b

/-- Collapsing each closed negative half-line in `ℕ × ℝ` to its own point gives
a completely metrizable closed quotient with infinitely many noncompact
fibers. Their boundaries are single points. -/
theorem exists_complete_quotient_adjunction_noncompact_fibers :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (i : ℕ → Y)
        (q : C(ℕ × ℝ, Y)),
      Isometry i ∧ IsQuotientMap q ∧ IsClosedMap q ∧
      ∀ n, q ⁻¹' {i n} = ({n} : Set ℕ) ×ˢ Iic (0 : ℝ) ∧
        ¬ IsCompact (q ⁻¹' {i n}) := by
  let A : Set (ℕ × ℝ) := Prod.snd ⁻¹' Iic (0 : ℝ)
  have hA : IsClosed A := isClosed_Iic.preimage continuous_snd
  let f : C(A, ℕ) := ⟨fun x ↦ x.val.1, continuous_fst.comp continuous_subtype_val⟩
  have hfs : Function.Surjective f := fun n ↦ ⟨⟨(n, 0), le_rfl⟩, rfl⟩
  have hfc : IsClosedMap f := fun K _ ↦ isClosed_discrete (f '' K)
  have hfib (n : ℕ) :
      Subtype.val '' (f ⁻¹' {n}) = ({n} : Set ℕ) ×ˢ Iic (0 : ℝ) := by
    ext x
    exact ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ ⟨ha, a.property⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨⟨x, h₂⟩, h₁, rfl⟩⟩
  have hc (n : ℕ) : IsCompact (frontier (Subtype.val '' (f ⁻¹' {n}))) := by
    rw [hfib, frontier_prod_eq, isClosed_singleton.closure_eq,
      (isClopen_discrete ({n} : Set ℕ)).frontier_eq, empty_prod, union_empty]
    exact (isCompact_singleton.prod isCompact_singleton).of_isClosed_subset
      (isClosed_singleton.prod isClosed_frontier) (prod_mono_right (frontier_Iic_subset 0))
  obtain ⟨Y, mY, cY, i, q, hi, _, hq, hqc, he, _, _, _⟩ :=
    exists_complete_metric_quotient_adjunction hA f hfs hfc hc
  let : MetricSpace Y := mY
  refine ⟨Y, mY, cY, i, q, hi, hq, hqc, fun n ↦ ⟨(he n).trans (hfib n), ?_⟩⟩
  rw [he, hfib]
  intro h
  have hsub : Iic (0 : ℝ) ⊆ Prod.snd '' (({n} : Set ℕ) ×ˢ Iic (0 : ℝ)) :=
    fun y hy ↦ ⟨(n, y), ⟨rfl, hy⟩, rfl⟩
  have hbelow : BddBelow (Iic (0 : ℝ)) := (h.image continuous_snd).bddBelow.mono hsub
  obtain ⟨a, ha⟩ := hbelow
  have hz : min a 0 - 1 ∈ Iic (0 : ℝ) := by
    change min a 0 - 1 ≤ 0
    linarith [min_le_right a (0 : ℝ)]
  have hh := ha hz
  linarith [min_le_left a (0 : ℝ)]

private theorem isClosedMap_of_collapse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsClosed A) {q : X → Y} (hq : IsQuotientMap q)
    (hs : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) : IsClosedMap q := by
  intro C hC
  apply hq.isCoinducing.isClosed_preimage.mp
  by_cases h : (C ∩ A).Nonempty
  · obtain ⟨a, haC, haA⟩ := h
    have heq : q ⁻¹' (q '' C) = C ∪ A := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ((hs y x).mp hyx).elim (fun h ↦ Or.inl (h ▸ hy)) (fun h ↦ Or.inr h.2)
      · rintro (hx | hx)
        · exact mem_image_of_mem q hx
        · exact ⟨a, haC, (hs a x).mpr (Or.inr ⟨haA, hx⟩)⟩
    rw [heq]
    exact hC.union hA
  · have heq : q ⁻¹' (q '' C) = C := by
      ext x
      refine ⟨?_, fun hx ↦ mem_image_of_mem q hx⟩
      rintro ⟨y, hy, hyx⟩
      rcases (hs y x).mp hyx with he | he
      · exact he ▸ hy
      · exact (h ⟨y, hy, he.1⟩).elim
    rwa [heq]

/-- A first-countable quotient collapsing a closed set has compact boundary
at the collapsed fiber. -/
theorem isCompact_frontier_of_firstCountable_collapse
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {A : Set X} (hA : IsClosed A) {q : X → Y} (hq : IsQuotientMap q)
    (hcollapse : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    IsCompact (frontier A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hclosed := isClosedMap_of_collapse hA hq hcollapse
  have : T1Space Y := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← image_singleton]
    exact hclosed _ isClosed_singleton⟩
  have heq : q ⁻¹' {q a} = A := by
    ext x
    exact ⟨fun hx ↦ ((hcollapse x a).mp hx).elim (fun e ↦ e.symm ▸ ha) And.left,
      fun hx ↦ (hcollapse _ _).mpr (Or.inr ⟨hx, ha⟩)⟩
  exact heq ▸ isCompact_frontier_fiber_of_firstCountable hq.continuous hclosed (q a)

/-- A closed subset of a metric space with compact boundary can be
collapsed to one point in a metrizable quotient. Completeness of the
ambient metric gives complete metrizability of the quotient. Remove the
interior of the collapsed set, retaining one representative point, and
apply compact adjunction to the resulting closed subspace. -/
theorem metrizableSpace_collapse_of_isCompact_frontier {X : Type u} [MetricSpace X]
    {A : Set X} (hA : IsClosed A) (hfront : IsCompact (frontier A)) {s : Setoid X}
    (hs : ∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    MetrizableSpace (Quotient s) ∧ (CompleteSpace X → IsCompletelyMetrizableSpace (Quotient s)) := by
  let q : X → Quotient s := Quotient.mk s
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have heq (x y : X) : q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
    Quotient.eq.trans (hs x y)
  have hqc := isClosedMap_of_collapse hA hq heq
  have : T1Space (Quotient s) := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← image_singleton]
    exact hqc _ isClosed_singleton⟩
  have hc (y : Quotient s) : IsCompact (frontier (q ⁻¹' {y})) := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    by_cases hx : x ∈ A
    · have hr : q ⁻¹' {q x} = A := by
        ext z
        exact ⟨fun hz ↦ ((heq z x).mp hz).elim (fun h ↦ h.symm ▸ hx) And.left,
          fun hz ↦ (heq z x).mpr (Or.inr ⟨hz, hx⟩)⟩
      rwa [hr]
    · have hr : q ⁻¹' {q x} = {x} := by
        ext z
        exact ⟨fun hz ↦ ((heq z x).mp hz).elim (fun h ↦ h) (fun h ↦ (hx h.2).elim),
          fun hz ↦ congrArg q hz⟩
      rw [hr]
      exact isCompact_singleton.of_isClosed_subset isClosed_frontier
        isClosed_singleton.frontier_subset
  exact ⟨(metrizableSpace_iff_compact_frontier_fibers hq.continuous hqc hq.surjective).1.mpr hc,
    fun _ ↦ isCompletelyMetrizableSpace_of_compact_frontier_fibers
      hq.continuous hqc hq.surjective hc⟩

/-- The quotient collapsing a compact subset of a metric space is
metrizable, and it is completely metrizable when the ambient metric is
complete. -/
theorem metrizableSpace_collapse_of_isCompact {X : Type u} [MetricSpace X]
    {A : Set X} (hA : IsCompact A) {s : Setoid X}
    (hs : ∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    MetrizableSpace (Quotient s) ∧ (CompleteSpace X → IsCompletelyMetrizableSpace (Quotient s)) :=
  metrizableSpace_collapse_of_isCompact_frontier hA.isClosed
    (hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset) hs

/-- The quotient collapsing a closed subset of a metric space is
metrizable if and only if the boundary of the subset is compact. -/
theorem metrizableSpace_collapse_iff_isCompact_frontier {X : Type u} [MetricSpace X]
    {A : Set X} (hA : IsClosed A) {s : Setoid X}
    (hs : ∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    MetrizableSpace (Quotient s) ↔ IsCompact (frontier A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (metrizableSpace_collapse_of_isCompact_frontier hA h hs).1⟩
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  exact isCompact_frontier_of_firstCountable_collapse hA hq
    (fun x y ↦ Quotient.eq.trans (hs x y))

/-- The zero slice of `ℕ × ℝ` can be collapsed in a metric adjunction.
The quotient topology of the collapse fails metrizability, since the
boundary is the whole zero slice and its projection onto `ℕ` is infinite. -/
theorem exists_nonmetrizable_quotient_collapse_closed_zero_slice :
    ∃ (A : Set (ℕ × ℝ)) (s : Setoid (ℕ × ℝ)), IsClosed A ∧ A.Nonempty ∧
      (∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) ∧ ¬ MetrizableSpace (Quotient s) := by
  let A : Set (ℕ × ℝ) := Prod.snd ⁻¹' {0}
  let q (x : ℕ × ℝ) : Option (ℕ × ℝ) := if x.2 = 0 then none else some x
  have hA : IsClosed A := isClosed_singleton.preimage continuous_snd
  have hs (x y : ℕ × ℝ) : Setoid.ker q x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) := by
    change q x = q y ↔ x = y ∨ (x.2 = 0 ∧ y.2 = 0)
    by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0
    · simp [q, hx, hy]
    · simp [q, hx, hy, show x ≠ y from fun h ↦ hy (h ▸ hx)]
    · simp [q, hx, hy, show x ≠ y from fun h ↦ hx (h.symm ▸ hy)]
    · simp [q, hx, hy]
  refine ⟨A, Setoid.ker q, hA, ⟨(0, 0), rfl⟩, hs, fun h ↦ ?_⟩
  have hInt : interior A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    let k (t : ℝ) : ℕ × ℝ := (x.1, t)
    have hk : Continuous k := continuous_const.prodMk continuous_id
    have hOpen : IsOpen (k ⁻¹' interior A) := isOpen_interior.preimage hk
    have hk0 : k 0 ∈ interior A := by
      have hx0 : x.2 = 0 := interior_subset hx
      simpa only [k, ← hx0, Prod.mk.eta] using hx
    have heq : k ⁻¹' interior A = {0} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hk0)
      intro t ht
      have ht' : k t ∈ interior A := ht
      have hkA : k t ∈ A := interior_subset ht'
      exact hkA
    exact not_isOpen_singleton (0 : ℝ) (heq ▸ hOpen)
  have hc := (metrizableSpace_collapse_iff_isCompact_frontier hA hs).mp h
  rw [hA.frontier_eq, hInt, sdiff_empty] at hc
  have hproj : Prod.fst '' A = (univ : Set ℕ) :=
    eq_univ_of_forall fun n ↦ ⟨(n, 0), rfl, rfl⟩
  exact infinite_univ.not_finite (isCompact_iff_finite.mp (hproj ▸ hc.image continuous_fst))

section Pseudometrics

open PaperLib.TopologicalSpace (ContinuousPseudometric)

variable {X : Type u} [MetricSpace X] {A : Set X}

/-- In metric spaces, continuity of the inverse onto the image is exactly
control of the original distances by sufficiently small image distances. -/
private theorem isInducing_iff_dist_control {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {g : P → Q} (hg : Continuous g) :
    IsInducing g ↔ ∀ x, ∀ ε > 0, ∃ η > 0, ∀ y, dist (g y) (g x) < η → dist y x < ε := by
  constructor
  · intro h x ε hε
    have hb : ball x ε ∈ comap g (𝓝 (g x)) :=
      (h.nhds_eq_comap x) ▸ ball_mem_nhds x hε
    obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hb
    obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨η, hη, fun _ hy ↦ hsub (hηV hy)⟩
  · intro h
    refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm (hg.continuousAt (x := x)).le_comap ?_
    intro S hS
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨η, hη, hηε⟩ := h x ε hε
    exact Filter.mem_comap.mpr ⟨ball (g x) η, ball_mem_nhds _ hη, fun y hy ↦ hεS (hηε y hy)⟩

private noncomputable abbrev MetricQuotient (d : ContinuousPseudometric A) : Type u :=
  @SeparationQuotient A d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private noncomputable instance (d : ContinuousPseudometric A) :
    MetricSpace (MetricQuotient d) :=
  @SeparationQuotient.instMetricSpace A d.toPseudoMetricSpace

private noncomputable def metricQuotientMap (d : ContinuousPseudometric A) :
    C(A, MetricQuotient d) := by
  let q : A → MetricQuotient d := fun a ↦
    @SeparationQuotient.mk A d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace a
  have hq (a b : A) : dist (q a) (q b) = d a b := rfl
  refine ⟨q, continuous_iff_continuousAt.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hd : Continuous (fun b : A ↦ d b a) :=
    d.continuous_dist.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun b : A ↦ d b a) (𝓝 a) (𝓝 0) := by
    simpa only [d.dist_self'] using (hd.continuousAt (x := a)).tendsto
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with b hb
  rwa [hq]

private theorem surjective_metricQuotientMap (d : ContinuousPseudometric A) :
    Function.Surjective (metricQuotientMap d) :=
  @SeparationQuotient.surjective_mk A d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private def adjunctionPseudometric {T Y : Type*} [TopologicalSpace T] [MetricSpace Y] (F : C(T, Y)) :
    ContinuousPseudometric T where
  dist x y := dist (F x) (F y)
  dist_self x := dist_self (F x)
  dist_comm x y := dist_comm (F x) (F y)
  dist_triangle x y z := dist_triangle (F x) (F y) (F z)
  continuous_dist := continuous_dist.comp (F.continuous.prodMap F.continuous)

private theorem completeSpace_adjunctionPseudometric {T Y : Type*} [TopologicalSpace T]
    [MetricSpace Y] [CompleteSpace Y] (F : C(T, Y)) (hF : Function.Surjective F) :
    @CompleteSpace T (adjunctionPseudometric F).toPseudoMetricSpace.toUniformSpace := by
  let f : T → Y := F
  let : PseudoMetricSpace T := (adjunctionPseudometric F).toPseudoMetricSpace
  have h : Isometry f := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact (h.isUniformInducing.completeSpace_congr hF).mpr inferInstance

private theorem adjunctionPseudometric_controls_complement {Y : Type*} [MetricSpace Y]
    {i : Set Y} (hi : IsClosed i) {F : C(X, Y)} (hpre : F ⁻¹' i = A)
    {e : ↥(Aᶜ) ≃ₜ ↥(iᶜ)} (he : ∀ x, (e x).val = F x) :
    (∀ x : ↥(Aᶜ), ∀ ε > 0, ∃ η > 0, ∀ y : ↥(Aᶜ),
      adjunctionPseudometric F y.val x.val < η → dist y x < ε) ∧
    (∀ x ∉ A, ∃ η > 0, ∀ y, adjunctionPseudometric F y x < η → y ∉ A) := by
  constructor
  · have he' (x y : ↥(Aᶜ)) : dist (e y) (e x) = adjunctionPseudometric F y.val x.val := by
      change dist (e y).val (e x).val = dist (F y) (F x)
      rw [he, he]
    intro x ε hε
    simpa only [he'] using
      (isInducing_iff_dist_control e.continuous).mp e.isEmbedding.toIsInducing x ε hε
  · intro x hx
    have hx' : F x ∈ iᶜ := by
      change x ∉ F ⁻¹' i
      rwa [hpre]
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp (hi.isOpen_compl.mem_nhds hx')
    refine ⟨η, hη, fun y hy hyA ↦ hsub hy ?_⟩
    change y ∈ F ⁻¹' i
    rwa [hpre]

/-- Arens, Corollary 3.4. The extension of a continuous pseudometric
induces the original topology off the closed subset. Each point off the
subset has an extended pseudometric ball disjoint from it. If the given
pseudometric induces the original topology on the subset, the extension
induces the original topology everywhere. The distance conditions express
the inverse directions of these topology equalities, since both
pseudometrics are continuous in the original topologies. -/
theorem exists_pseudometric_extension_preserving_complement
    (hA : IsClosed A) (d : ContinuousPseudometric A) :
    ∃ D : ContinuousPseudometric X, D.restrict A = d ∧
      (∀ x : ↥(Aᶜ), ∀ ε > 0, ∃ η > 0, ∀ y : ↥(Aᶜ),
        D y.val x.val < η → dist y x < ε) ∧
      (∀ x ∉ A, ∃ η > 0, ∀ y, D y x < η → y ∉ A) ∧
      ((∀ a : A, ∀ ε > 0, ∃ η > 0, ∀ b : A, d b a < η → dist b a < ε) →
        ∀ x, ∀ ε > 0, ∃ η > 0, ∀ y, D y x < η → dist y x < ε) := by
  let q := metricQuotientMap d
  have hq (a b : A) : dist (q a) (q b) = d a b := rfl
  obtain ⟨Y, mY, i, F, hi, hc, hpre, hF, ⟨e, he⟩, hEmb⟩ := exists_metric_adjunction hA q
  let : MetricSpace Y := mY
  let D := adjunctionPseudometric F
  obtain ⟨hcomp, hsep⟩ := adjunctionPseudometric_controls_complement hc hpre he
  refine ⟨D, ContinuousPseudometric.ext_iff'.mpr fun a b ↦ ?_, hcomp, hsep, ?_⟩
  · change dist (F a) (F b) = d a b
    rw [hF, hF, hi.dist_eq, hq]
  · intro hd
    have hInd : IsInducing q := (isInducing_iff_dist_control q.continuous).mpr
      (fun a ε hε ↦ by simpa only [hq] using hd a ε hε)
    exact (isInducing_iff_dist_control F.continuous).mp (hEmb hInd.isEmbedding).toIsInducing

/-- A complete continuous pseudometric on a closed subset of a completely
metrizable space extends to a complete continuous pseudometric. The original
distances off the closed subset need only induce the ambient topology there.
Each point of the complement is at positive distance from the subset. -/
theorem exists_complete_pseudometric_extension_preserving_complement
    [IsCompletelyMetrizableSpace X] (hA : IsClosed A) (d : ContinuousPseudometric A)
    (hd : @CompleteSpace A d.toPseudoMetricSpace.toUniformSpace) :
    ∃ D : ContinuousPseudometric X, D.restrict A = d ∧
      @CompleteSpace X D.toPseudoMetricSpace.toUniformSpace ∧
      (∀ x : ↥(Aᶜ), ∀ ε > 0, ∃ η > 0, ∀ y : ↥(Aᶜ),
        D y.val x.val < η → dist y x < ε) ∧
      (∀ x ∉ A, ∃ η > 0, ∀ y, D y x < η → y ∉ A) := by
  let q := metricQuotientMap d
  let : CompleteSpace (MetricQuotient d) :=
    @SeparationQuotient.instCompleteSpace _ d.toPseudoMetricSpace.toUniformSpace hd
  obtain ⟨Y, mY, hY, i, F, hi, hc, hpre, hF, ⟨e, he⟩, _, _⟩ :=
    exists_complete_metric_adjunction hA q
  let : MetricSpace Y := mY
  let D := adjunctionPseudometric F
  have hsurj := surjective_of_adjunction (surjective_metricQuotientMap d) hF e.surjective he
  have hD := @completeSpace_adjunctionPseudometric _ _ _ mY hY F hsurj
  obtain ⟨hcomp, hsep⟩ := adjunctionPseudometric_controls_complement hc hpre he
  refine ⟨D, ContinuousPseudometric.ext_iff'.mpr fun a b ↦ ?_, hD, hcomp, hsep⟩
  change dist (F a) (F b) = d a b
  rw [hF, hF, hi.dist_eq]
  rfl

end Pseudometrics

end UWCommons.MichaelSelections
