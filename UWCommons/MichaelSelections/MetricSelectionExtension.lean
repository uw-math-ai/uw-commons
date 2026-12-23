module

public import UWCommons.MichaelSelections.CompactOpenSelectionExtension
public import UWCommons.MichaelSelections.LinearMetricExtension

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Compact-open extension on metrizable domains

Let `X` be metrizable, `A` a closed subset, and `F` a lower hemicontinuous
correspondence with nonempty complete convex values in a first-countable
Hausdorff locally convex real topological vector space. In the compact-open
topology, there is a jointly continuous operator that extends a selection on
`A` through a reference selection on `X`. It returns the reference whenever
its restriction is the prescription. Completeness belongs to the individual
fibers. The graph may fail to be closed.

For an open continuous surjection with complete convex fibers onto a
metrizable space, there is also a jointly continuous operator on lift data.
Its inputs are a continuous base map from a metrizable domain, a compatible
lift on a closed subset, and a reference lift. It extends the prescription
and fixes any reference lift already satisfying both constraints. The
induced map on lift data therefore has the homotopy lifting property for
every parameter space, as do restriction and the graph projection.

The construction applies the prescribed-selection form of Ernest Michael's
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
Theorem 3.2″ and Example 1.3*, to a metrizable space of compatible data.
<https://doi.org/10.2307/1969615>
It then averages the transported values by the localized partition of unity
of Richard Arens, *Extensions of functions in fully normal spaces*, Pacific
J. Math. **2** (1952), 11–23, Lemma 2.1, pp. 12–14.
<https://doi.org/10.2140/pjm.1952.2.11>
Compact-open continuity uses compact control of the sample points, as in
Michael's *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Lemma 7.2, pp. 803–804.
<https://doi.org/10.2140/pjm.1953.3.789>
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Uniformity

namespace UWCommons.MichaelSelections

namespace MetricExtensionWeights

section Averaging

variable {X E : Type*} [MetricSpace X] {A : Set X} {q : ℝ}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

variable (w : MetricExtensionWeights A q)

/-- Average a continuous kernel in the first variable using the samples for
its second variable. At a point of the closed set this is diagonal evaluation. -/
private noncomputable def averageKernel (G : C(A × X, E)) (x : X) : E :=
  w.extendFun (G.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const A x))) x

private theorem averageKernel_on (G : C(A × X, E)) (a : A) :
    w.averageKernel G a.val = G (a, a.val) :=
  w.extendFun_mem _ a

private theorem averageKernel_off (G : C(A × X, E)) (x : ↥(Aᶜ)) :
    w.averageKernel G x.val = ∑ᶠ i, w.partition i x • G (w.sample i, x.val) :=
  w.extendFun_notMem _ x

private theorem averageKernel_off_sum (G : C(A × X, E)) (x : ↥(Aᶜ)) :
    w.averageKernel G x.val = ∑ i ∈ w.partition.finsupport x,
      w.partition i x • G (w.sample i, x.val) :=
  w.extendFun_eq_sum_finsupport _ x

private theorem averageKernel_mem (G : C(A × X, E)) (x : X) {V : Set E}
    (hV : Convex ℝ V) (hG : ∀ a ∈ w.sampleSet x, G (a, x) ∈ V) :
    w.averageKernel G x ∈ V := by
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    rw [show x = a.val from rfl, w.averageKernel_on]
    exact hG a ((w.sampleSet_mem a).symm ▸ mem_singleton a)
  · let z : ↥(Aᶜ) := ⟨x, hx⟩
    rw [show x = z.val from rfl, w.averageKernel_off]
    refine w.partition.finsum_smul_mem_convex (g := fun i z ↦ G (w.sample i, z.val))
      (mem_univ z) (fun i hi ↦ hG _ ?_) hV
    rw [show x = z.val from rfl, w.sampleSet_notMem]
    exact mem_image_of_mem _ (subset_closure hi)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private theorem continuous_averageKernel (hA : IsClosed A) (hq : 0 ≤ q)
    (G : C(A × X, E)) : Continuous (w.averageKernel G) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    change Tendsto (w.averageKernel G) (𝓝 a.val) (𝓝 (w.averageKernel G a.val))
    rw [w.averageKernel_on, (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (G (a, a.val))).tendsto_right_iff]
    rintro V ⟨hV, hVc⟩
    have hg : G ⁻¹' V ∈ 𝓝 (a, a.val) := (G.continuous.continuousAt (x := (a, a.val))).preimage_mem_nhds hV
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hg
    obtain ⟨U', hU'U, hU'o, haU'⟩ := mem_nhds_iff.mp hU
    have hsample : ∀ᶠ z in 𝓝 a.val, w.sampleSet z ⊆ U' :=
      (upperHemicontinuous_iff_forall_isOpen.mp (w.upperHemicontinuous_sampleSet hA hq))
        a.val U' hU'o (by rw [w.sampleSet_mem, singleton_subset_iff]; exact haU')
    filter_upwards [hsample, hW] with z hz hzW
    exact w.averageKernel_mem G z hVc (fun b hb ↦ hUW ⟨hU'U (hz hb), hzW⟩)
  · apply ContinuousOn.continuousAt _ (hA.isOpen_compl.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (w.partition.continuous_finsum_smul
      (g := fun i (z : ↥(Aᶜ)) ↦ G (w.sample i, z.val)) (fun i _ _ ↦ ?_)).congr
        (fun z ↦ (w.averageKernel_off G z).symm)
    exact (G.continuous.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt

/-- The localized weights average a continuous kernel on `A × X` to a
continuous function on `X`. This linear map is continuous for compact
convergence even for metrizable spaces that are not locally compact. -/
noncomputable def averageKernelCLM (hA : IsClosed A) (hq : 0 ≤ q) :
    C(A × X, E) →L[ℝ] C(X, E) := by
  let L : C(A × X, E) →ₗ[ℝ] C(X, E) :=
    { toFun := fun G ↦ ⟨w.averageKernel G, w.continuous_averageKernel hA hq G⟩
      map_add' := fun G H ↦ ContinuousMap.ext fun x ↦ by
        change w.averageKernel (G + H) x = w.averageKernel G x + w.averageKernel H x
        by_cases hx : x ∈ A
        · let a : A := ⟨x, hx⟩
          change w.averageKernel (G + H) a.val = w.averageKernel G a.val + w.averageKernel H a.val
          simp only [w.averageKernel_on, ContinuousMap.add_apply]
        · let z : ↥(Aᶜ) := ⟨x, hx⟩
          change w.averageKernel (G + H) z.val = w.averageKernel G z.val + w.averageKernel H z.val
          simp only [w.averageKernel_off_sum, ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r G ↦ ContinuousMap.ext fun x ↦ by
        change w.averageKernel (r • G) x = r • w.averageKernel G x
        by_cases hx : x ∈ A
        · let a : A := ⟨x, hx⟩
          change w.averageKernel (r • G) a.val = r • w.averageKernel G a.val
          simp only [w.averageKernel_on, ContinuousMap.smul_apply]
        · let z : ↥(Aᶜ) := ⟨x, hx⟩
          change w.averageKernel (r • G) z.val = r • w.averageKernel G z.val
          simp only [w.averageKernel_off_sum, ContinuousMap.smul_apply, smul_comm _ r, Finset.smul_sum] }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  rw [ContinuousAt, map_zero, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hU₀
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact .of_forall fun _ ↦ mapsTo_empty _ _
  let S := ⋃ x ∈ K, w.sampleSet x
  have hS : IsCompact S := w.isCompact_image_sampleSet hA hq hK
  have hzero : (0 : E) ∈ U := hU₀ hx₀
  obtain ⟨W, ⟨hW, hWconv⟩, hWU⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (0 : E)).mem_iff.mp (hU.mem_nhds hzero)
  have hevent : ∀ᶠ G : C(A × X, E) in 𝓝 0, MapsTo G (S ×ˢ K) (interior W) :=
    ContinuousMap.eventually_mapsTo (hS.prod hK) isOpen_interior
      (fun _ _ ↦ mem_interior_iff_mem_nhds.mpr hW)
  filter_upwards [hevent] with G hG
  intro x hx
  exact hWU (w.averageKernel_mem G x hWconv (fun a ha ↦
    interior_subset (hG ⟨mem_iUnion₂.mpr ⟨x, hx, ha⟩, hx⟩)))

@[simp] theorem averageKernelCLM_on (hA : IsClosed A) (hq : 0 ≤ q) (G : C(A × X, E)) (a : A) :
    w.averageKernelCLM hA hq G a.val = G (a, a.val) :=
  w.averageKernel_on G a

/-- Averages preserve any convex constraint satisfied by the sampled values
at the point of evaluation. -/
theorem averageKernelCLM_mem (hA : IsClosed A) (hq : 0 ≤ q) (G : C(A × X, E))
    (x : X) {V : Set E} (hV : Convex ℝ V) (hG : ∀ a ∈ w.sampleSet x, G (a, x) ∈ V) :
    w.averageKernelCLM hA hq G x ∈ V :=
  w.averageKernel_mem G x hV hG

end Averaging

end MetricExtensionWeights

section Transport

variable {X H : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [T2Space H] [IsUniformAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [FirstCountableTopology H]

/-- The data consist of an input and a reference value in their respective
fibers, and the difference from the reference at the input point. When
both points coincide, the supplied difference must be the actual difference. -/
private abbrev transportData (F : X → Set H) : Set ((selectionGraph F × selectionGraph F) × H) :=
  {d |
    d.1.1.val.1 = d.1.2.val.1 → d.1.1.val.2 = d.1.2.val.2 + d.2}

private theorem exists_transport_with_reference {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ T : C(transportData F, H), (∀ d, T d ∈ F d.val.1.2.val.1) ∧
      (∀ d, d.val.1.1.val.1 = d.val.1.2.val.1 → T d = d.val.1.1.val.2) ∧
      ∀ d, d.val.2 = 0 → T d = d.val.1.2.val.2 := by
  classical
  let : (𝓤 H).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetrizableSpace H := UniformSpace.metrizableSpace
  let D := ↥(transportData F)
  let : MetrizableSpace D := inferInstanceAs (MetrizableSpace ↥(transportData F))
  let a (d : D) := d.val.1.1.val.1
  let x (d : D) := d.val.1.2.val.1
  let u (d : D) := d.val.1.1.val.2
  let v (d : D) := d.val.1.2.val.2
  let δ (d : D) := d.val.2
  have ha : Continuous a := by unfold a; fun_prop
  have hx : Continuous x := by unfold x; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have hδ : Continuous δ := continuous_snd.comp continuous_subtype_val
  let A : Set D := {d | a d = x d}
  let B : Set D := {d | δ d = 0}
  have hA : IsClosed A := isClosed_eq ha hx
  have hB : IsClosed B := isClosed_eq hδ continuous_const
  let g (d : D) := if d ∈ A then u d else v d
  have hgA (d : D) (hd : d ∈ A) : g d = u d := ite_eq_left hd
  have hgB (d : D) (hd : d ∈ B) : g d = v d := by
    by_cases hm : d ∈ A
    · rw [hgA d hm]
      have hd' : δ d = 0 := hd
      simpa only [δ, hd', add_zero] using d.property hm
    · exact ite_eq_right hm
  have hgc : ContinuousOn g (A ∪ B) :=
    (hu.continuousOn.congr hgA).union_of_isClosed (hv.continuousOn.congr hgB) hA hB
  let g₀ : C(↥(A ∪ B), H) := ⟨fun d ↦ g d.val, hgc.domRestrict⟩
  have hg₀ (d : ↥(A ∪ B)) : g₀ d ∈ F (x d.val) := by
    change g d.val ∈ F (x d.val)
    rcases d.property with hd | hd
    · rw [hgA d.val hd, ← show a d.val = x d.val from hd]
      exact d.val.val.1.1.property
    · rw [hgB d.val hd]
      exact d.val.val.1.2.property
  obtain ⟨T, hT, hTg⟩ := exists_continuous_selection_extend_of_isComplete
    (hF.comp hx) (fun d ↦ hne (x d)) (fun d ↦ hcomplete (x d)) (fun d ↦ hconv (x d))
    (hA.union hB) (g := g₀) hg₀
  refine ⟨T, hT, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · exact (DFunLike.congr_fun hTg ⟨d, Or.inl hd⟩).trans (hgA d hd)
  · exact (DFunLike.congr_fun hTg ⟨d, Or.inr hd⟩).trans (hgB d hd)

/-- Continuous compact-open families of compatible transport data give
continuous compact-open families of transported values. -/
private theorem exists_transportKernel {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {Q V : Type*} [TopologicalSpace Q] [TopologicalSpace V]
    (u v : C(Q, C(V, selectionGraph F))) (δ : C(Q, C(V, H)))
    (hcompat : ∀ p z, (u p z).val.1 = (v p z).val.1 → (u p z).val.2 = (v p z).val.2 + δ p z) :
    ∃ K : C(Q, C(V, H)), (∀ p z, K p z ∈ F (v p z).val.1) ∧
      (∀ p z, (u p z).val.1 = (v p z).val.1 → K p z = (u p z).val.2) ∧
      ∀ p z, δ p z = 0 → K p z = (v p z).val.2 := by
  obtain ⟨T, hT, hdiag, hzero⟩ := exists_transport_with_reference hF hne hcomplete hconv
  let D (p : Q) : C(V, transportData F) :=
    ⟨fun z ↦ ⟨((u p z, v p z), δ p z), hcompat p z⟩,
      (((u p).continuous.prodMk (v p).continuous).prodMk (δ p).continuous).subtype_mk _⟩
  have hD : Continuous D := by
    apply (ContinuousMap.isInducing_postcomp (ContinuousMap.subtypeVal (transportData F))
      IsInducing.subtypeVal).continuous_iff.mpr
    exact ContinuousMap.continuous_prodMk.comp
      ((ContinuousMap.continuous_prodMk.comp (u.continuous.prodMk v.continuous)).prodMk δ.continuous)
  exact ⟨⟨fun p ↦ T.comp (D p), (ContinuousMap.continuous_postcomp T).comp hD⟩,
    fun p z ↦ hT (D p z), fun p z ↦ hdiag (D p z), fun p z ↦ hzero (D p z)⟩

end Transport

/-- A graph-valued family is continuous in the compact-open topology when
its two coordinate families are continuous. -/
private theorem continuous_graphFamily {X H Q V : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [TopologicalSpace Q] [TopologicalSpace V] [R1Space X] [R1Space H] {F : X → Set H}
    {f : Q → C(V, selectionGraph F)} {b : Q → C(V, X)} {g : Q → C(V, H)}
    (hb : Continuous b) (hg : Continuous g) (hf : ∀ p z, (f p z).val = (b p z, g p z)) :
    Continuous f := by
  apply (ContinuousMap.isInducing_postcomp (ContinuousMap.subtypeVal (selectionGraph F))
    IsInducing.subtypeVal).continuous_iff.mpr
  exact (ContinuousMap.continuous_prodMk.comp (hb.prodMk hg)).congr
    (fun p ↦ ContinuousMap.ext (fun z ↦ (hf p z).symm))

section Operator

variable {X H : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [T2Space H] [IsUniformAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [FirstCountableTopology H]

/-- For a metrizable domain, extension from a closed subset is jointly
continuous in the prescription and a reference selection. The reference
is fixed whenever it already extends the prescription. -/
theorem exists_compactOpenSelection_extensionOperator_of_metrizableSpace_of_isComplete
    {F : X → Set H} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) :
    ∃ S : C(compactOpenSelections (fun a : A ↦ F a.val) × compactOpenSelections F,
        compactOpenSelections F),
      (∀ g f, restrictCompactOpenSelection A (S (g, f)) = g) ∧
        ∀ f, S (restrictCompactOpenSelection A f, f) = f := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨ContinuousMap.snd, fun _ _ ↦ Subtype.ext (ContinuousMap.ext fun a ↦ a.property.elim),
      fun _ ↦ rfl⟩
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨w⟩ := nonempty_metricExtensionWeights hA hAne (q := 2) (by norm_num)
  have hq : (0 : ℝ) ≤ 2 := by norm_num
  let Q := compactOpenSelections (fun a : A ↦ F a.val) × compactOpenSelections F
  let k : C(A × X, A) := ContinuousMap.fst
  let i : C(A × X, X) := (ContinuousMap.subtypeVal A).comp k
  let j : C(A × X, X) := ContinuousMap.snd
  let g (p : Q) := p.1.val.comp k
  let f (p : Q) (b : C(A × X, X)) := p.2.val.comp b
  have hg : Continuous g := (ContinuousMap.continuous_precomp k).comp
    (continuous_subtype_val.comp continuous_fst)
  have hf (b : C(A × X, X)) : Continuous (fun p ↦ f p b) :=
    (ContinuousMap.continuous_precomp b).comp (continuous_subtype_val.comp continuous_snd)
  let u₀ (p : Q) : C(A × X, selectionGraph F) :=
    ⟨fun z ↦ ⟨(i z, g p z), p.1.property z.1⟩, (i.continuous.prodMk (g p).continuous).subtype_mk _⟩
  let v₀ (p : Q) : C(A × X, selectionGraph F) :=
    ⟨fun z ↦ ⟨(j z, f p j z), p.2.property z.2⟩, (j.continuous.prodMk (f p j).continuous).subtype_mk _⟩
  let u : C(Q, C(A × X, selectionGraph F)) :=
    ⟨u₀, continuous_graphFamily (b := fun _ ↦ i) continuous_const hg (fun _ _ ↦ rfl)⟩
  let v : C(Q, C(A × X, selectionGraph F)) :=
    ⟨v₀, continuous_graphFamily (b := fun _ ↦ j) continuous_const (hf j) (fun _ _ ↦ rfl)⟩
  let δ : C(Q, C(A × X, H)) := ⟨fun p ↦ g p - f p i, hg.sub (hf i)⟩
  have hcompat (p : Q) (z : A × X) (hz : (u p z).val.1 = (v p z).val.1) :
      (u p z).val.2 = (v p z).val.2 + δ p z := by
    change z.1.val = z.2 at hz
    change p.1.val z.1 = p.2.val z.2 + (p.1.val z.1 - p.2.val z.1.val)
    rw [← hz]
    abel
  obtain ⟨K, hK, hdiag, hzero⟩ := exists_transportKernel hF hne hcomplete hconv u v δ hcompat
  let L := w.averageKernelCLM (E := H) hA hq
  let S (p : Q) : C(X, H) := L (K p)
  have hS : Continuous S := L.continuous.comp K.continuous
  have hmem (p : Q) (x : X) : S p x ∈ F x :=
    w.averageKernelCLM_mem hA hq _ x (hconv x) (fun a _ ↦ hK p (a, x))
  refine ⟨⟨fun p ↦ ⟨S p, hmem p⟩, hS.subtype_mk hmem⟩,
    fun g f ↦ Subtype.ext (ContinuousMap.ext fun a ↦ ?_),
    fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  · rw [restrictCompactOpenSelection_val]
    change L (K (g, f)) a.val = g.val a
    rw [w.averageKernelCLM_on]
    exact hdiag (g, f) (a, a.val) rfl
  · change L (K (restrictCompactOpenSelection A f, f)) x = f.val x
    exact mem_singleton_iff.mp (w.averageKernelCLM_mem hA hq _ x (convex_singleton (f.val x))
      (fun a _ ↦ mem_singleton_iff.mpr (hzero (restrictCompactOpenSelection A f, f) (a, x) (by
        change (restrictCompactOpenSelection A f).val a - f.val a.val = 0
        rw [restrictCompactOpenSelection_val, ContinuousMap.restrict_apply, sub_self]))))

end Operator

section HomotopyLifting

variable {X H : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [T2Space H] [IsUniformAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [FirstCountableTopology H]

/-- A single map transports any graph point to any specified fiber,
continuously in the point and the destination, and fixes points whose
destination is their own fiber. -/
theorem exists_selectionGraph_transport {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ T : C(selectionGraph F × X, selectionGraph F),
      (∀ p, (T p).val.1 = p.2) ∧ ∀ p : selectionGraph F, T (p, p.val.1) = p := by
  let : (𝓤 H).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetrizableSpace H := UniformSpace.metrizableSpace
  let D := ↥(selectionGraph F) × X
  let base : C(↥(selectionGraph F), X) := ⟨fun p ↦ p.val.1,
    continuous_fst.comp continuous_subtype_val⟩
  let value : C(↥(selectionGraph F), H) := ⟨fun p ↦ p.val.2,
    continuous_snd.comp continuous_subtype_val⟩
  let J : Set D := {p | base p.1 = p.2}
  have hJ : IsClosed J := isClosed_eq (base.continuous.comp continuous_fst) continuous_snd
  let g : C(J, H) := (value.comp ContinuousMap.fst).restrict J
  have hg (p : J) : g p ∈ F p.val.2 := by
    change p.val.1.val.2 ∈ F p.val.2
    rw [← show p.val.1.val.1 = p.val.2 from p.property]
    exact p.val.1.property
  obtain ⟨r, hr, hrg⟩ := exists_continuous_selection_extend_of_isComplete
    (hF.comp (continuous_snd : Continuous (Prod.snd : D → X)))
    (fun p ↦ hne p.2) (fun p ↦ hcomplete p.2) (fun p ↦ hconv p.2) hJ hg
  let T : C(D, selectionGraph F) :=
    ⟨fun p ↦ ⟨(p.2, r p), hr p⟩, (continuous_snd.prodMk r.continuous).subtype_mk _⟩
  refine ⟨T, fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext rfl ?_)⟩
  exact DFunLike.congr_fun hrg ⟨(p, p.val.1), rfl⟩

/-- For nonempty complete convex fibers on a metrizable domain, lower
hemicontinuity is equivalent to simultaneous continuous transport, including
the requirement that transport to the starting fiber fixes the point. -/
theorem lowerHemicontinuous_iff_exists_selectionGraph_transport {F : X → Set H}
    (hne : ∀ x, (F x).Nonempty) (hcomplete : ∀ x, IsComplete (F x))
    (hconv : ∀ x, Convex ℝ (F x)) :
    LowerHemicontinuous F ↔ ∃ T : C(selectionGraph F × X, selectionGraph F),
      (∀ p, (T p).val.1 = p.2) ∧ ∀ p : selectionGraph F, T (p, p.val.1) = p := by
  refine ⟨fun hF ↦ exists_selectionGraph_transport hF hne hcomplete hconv, ?_⟩
  rintro ⟨T, hT, hfix⟩
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hyF, hyU⟩
  let p : selectionGraph F := ⟨(x, y), hyF⟩
  let g (z : X) := (T (p, z)).val.2
  have hg : Continuous g := by unfold g; fun_prop
  have hgx : g x = y := congrArg (fun q : selectionGraph F ↦ q.val.2) (hfix p)
  have hx : x ∈ g ⁻¹' U := by
    change g x ∈ U
    rwa [hgx]
  refine mem_of_superset ((hU.preimage hg).mem_nhds hx) (fun z hz ↦ ⟨g z, ?_, hz⟩)
  change (T (p, z)).val.2 ∈ F z
  have hbase : (T (p, z)).val.1 = z := hT (p, z)
  have hm : (T (p, z)).val.2 ∈ F (T (p, z)).val.1 := (T (p, z)).property
  simpa only [hbase] using hm

/-- Any homotopy has a lift starting at a prescribed lift of its initial
map. The lift returns to the initial point whenever the homotopy returns
to its initial value at that parameter. -/
theorem exists_regular_homotopyLift_selectionGraph_of_metrizableSpace {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {Y : Type*} [TopologicalSpace Y] (f : C(Y, selectionGraph F))
    (b : C(unitInterval × Y, X)) (hf : ∀ y, b (0, y) = (f y).val.1) :
    ∃ G : C(unitInterval × Y, selectionGraph F),
      (∀ p, (G p).val.1 = b p) ∧ (∀ y, G (0, y) = f y) ∧
        ∀ t y, b (t, y) = b (0, y) → G (t, y) = f y := by
  obtain ⟨T, hT, hfix⟩ := exists_selectionGraph_transport hF hne hcomplete hconv
  let G := T.comp ((f.comp ContinuousMap.snd).prodMk b)
  have hG (t : unitInterval) (y : Y) (h : b (t, y) = b (0, y)) : G (t, y) = f y := by
    change T (f y, b (t, y)) = f y
    rw [h, hf]
    exact hfix (f y)
  exact ⟨G, fun p ↦ hT (f p.2, b p), fun y ↦ hG 0 y rfl, hG⟩

/-- The graph projection is a Hurewicz fibration over a metrizable base. -/
theorem hasHomotopyLiftingProperty_selectionGraph_fst_of_metrizableSpace {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (Y : Type*) [TopologicalSpace Y] :
    TauCeti.HasHomotopyLiftingProperty (fun p : selectionGraph F ↦ p.val.1) Y := by
  intro f b hf
  obtain ⟨G, hG, hG₀, _⟩ := exists_regular_homotopyLift_selectionGraph_of_metrizableSpace
    hF hne hcomplete hconv f b hf
  exact ⟨G, funext hG, hG₀⟩

/-- Compact-open restriction on a metrizable domain is a Hurewicz fibration
for complete convex fibers. -/
theorem hasHomotopyLiftingProperty_restrictCompactOpenSelection_of_metrizableSpace {F : X → Set H}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) (Y : Type*) [TopologicalSpace Y] :
    TauCeti.HasHomotopyLiftingProperty (restrictCompactOpenSelection (F := F) A) Y := by
  intro f b hf
  obtain ⟨S, hS, hfix⟩ :=
    exists_compactOpenSelection_extensionOperator_of_metrizableSpace_of_isComplete
      hF hne hcomplete hconv hA
  let G := S.comp (b.prodMk (f.comp ContinuousMap.snd))
  refine ⟨G, funext fun p ↦ hS (b p) (f p.2), fun y ↦ ?_⟩
  change S (b (0, y), f y) = f y
  rw [hf, hfix]

end HomotopyLifting

/-- A graph with compact convex fibers can have the homotopy lifting
property for all spaces while failing to be closed in the ambient product. -/
theorem exists_nonclosedGraph_compactConvex_homotopyLiftingProperty :
    ∃ F : unitInterval → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x)) ∧
      ¬ IsClosed (selectionGraph F) ∧
      ∀ (Y : Type*) [TopologicalSpace Y],
        TauCeti.HasHomotopyLiftingProperty (fun p : selectionGraph F ↦ p.val.1) Y := by
  obtain ⟨F, hF, hvals, hno⟩ := exists_compactConvex_no_fiberwise_retraction
  have hne (x : unitInterval) := (hvals x).1
  have hconv (x : unitInterval) := (hvals x).2.2
  refine ⟨F, hF, hvals, fun hclosed ↦ hno ?_, fun Y _ ↦ ?_⟩
  · exact (isClosed_selectionGraph_and_lowerHemicontinuous_iff_exists_fiberwise_retraction hne hconv).mp
      ⟨hclosed, hF⟩
  · exact hasHomotopyLiftingProperty_selectionGraph_fst_of_metrizableSpace hF hne
      (fun x ↦ (hvals x).2.1.isComplete) hconv Y

/-- The first projection of the graph, bundled as a continuous map. -/
@[expose] def selectionGraphProjection {Z H : Type*} [TopologicalSpace Z] [TopologicalSpace H]
    (F : Z → Set H) : C(selectionGraph F, Z) :=
  ContinuousMap.fst.comp (ContinuousMap.subtypeVal (selectionGraph F))

section LiftData

variable {X Z H : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [TopologicalSpace Z] [MetrizableSpace Z]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [T2Space H] [IsUniformAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [FirstCountableTopology H]

/-- For a graph projection over a metrizable base, the entire lifting problem
on a metrizable domain has a continuous solver in the compact-open topology.
The inputs are the desired base map, a compatible lift on a closed subset,
and a reference lift. The solver returns the reference whenever it already
has the desired base map and restriction. -/
theorem exists_compactOpenLiftData_operator_selectionGraph_of_metrizableSpace
    {F : Z → Set H} (hF : LowerHemicontinuous F) (hne : ∀ z, (F z).Nonempty)
    (hcomplete : ∀ z, IsComplete (F z)) (hconv : ∀ z, Convex ℝ (F z))
    {A : Set X} (hA : IsClosed A) :
    ∃ L : C(compactOpenLiftData (selectionGraphProjection F) A × C(X, selectionGraph F),
        C(X, selectionGraph F)),
      (∀ d f, compactOpenLiftDataMap (selectionGraphProjection F) A (L (d, f)) = d) ∧
        ∀ f, L (compactOpenLiftDataMap (selectionGraphProjection F) A f, f) = f := by
  let π := selectionGraphProjection F
  let value : C(selectionGraph F, H) := ContinuousMap.snd.comp (ContinuousMap.subtypeVal (selectionGraph F))
  let Q := compactOpenLiftData π A × C(X, selectionGraph F)
  let b (q : Q) := q.1.val.1
  let g (q : Q) := q.1.val.2
  have hb : Continuous b := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hbg (q : Q) (a : A) : (g q a).val.1 = b q a.val := DFunLike.congr_fun q.1.property a
  obtain ⟨T, hT, hfix⟩ := exists_selectionGraph_transport hF hne hcomplete hconv
  let ref (q : Q) : C(X, selectionGraph F) := T.comp (q.2.prodMk (b q))
  have href : Continuous ref := (ContinuousMap.continuous_postcomp T).comp
    (ContinuousMap.continuous_prodMk.comp (continuous_snd.prodMk hb))
  have href_base (q : Q) (x : X) : (ref q x).val.1 = b q x := hT (q.2 x, b q x)
  have href_fix (f : C(X, selectionGraph F)) : ref (compactOpenLiftDataMap π A f, f) = f := by
    apply ContinuousMap.ext fun x ↦ ?_
    change T (f x, (compactOpenLiftDataMap π A f).val.1 x) = f x
    rw [compactOpenLiftDataMap_val]
    exact hfix (f x)
  have liftData (L : C(Q, C(X, selectionGraph F))) (hLb : ∀ q x, (L q x).val.1 = b q x)
      (hLg : ∀ q a, L q a.val = g q a) (d : compactOpenLiftData π A) (f : C(X, selectionGraph F)) :
      compactOpenLiftDataMap π A (L (d, f)) = d := by
    apply Subtype.ext
    rw [compactOpenLiftDataMap_val]
    exact Prod.ext (ContinuousMap.ext (hLb (d, f))) (ContinuousMap.ext (hLg (d, f)))
  by_cases hAne : A.Nonempty
  swap
  · exact ⟨⟨ref, href⟩, liftData ⟨ref, href⟩ href_base (fun _ a ↦ (hAne ⟨a.val, a.property⟩).elim),
      href_fix⟩
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨w⟩ := nonempty_metricExtensionWeights hA hAne (q := 2) (by norm_num)
  have hq : (0 : ℝ) ≤ 2 := by norm_num
  let k : C(A × X, A) := ContinuousMap.fst
  let i : C(A × X, X) := (ContinuousMap.subtypeVal A).comp k
  let j : C(A × X, X) := ContinuousMap.snd
  let u : C(Q, C(A × X, selectionGraph F)) :=
    ⟨fun q ↦ (g q).comp k, (ContinuousMap.continuous_precomp k).comp hg⟩
  let v : C(Q, C(A × X, selectionGraph F)) :=
    ⟨fun q ↦ (ref q).comp j, (ContinuousMap.continuous_precomp j).comp href⟩
  let refAtSample (q : Q) := value.comp ((ref q).comp i)
  have hRefAtSample : Continuous refAtSample :=
    (ContinuousMap.continuous_postcomp value).comp ((ContinuousMap.continuous_precomp i).comp href)
  let δ : C(Q, C(A × X, H)) :=
    ⟨fun q ↦ value.comp (u q) - refAtSample q,
      ((ContinuousMap.continuous_postcomp value).comp u.continuous).sub hRefAtSample⟩
  -- Distinct domain points can have the same base value. Include the domain
  -- point in the transport base so the diagonal rule only applies there.
  let F' (p : X × Z) := F p.2
  let e₀ (q : Q) : C(A × X, X × Z) := i.prodMk ((b q).comp i)
  let e₁ (q : Q) : C(A × X, X × Z) := j.prodMk ((b q).comp j)
  have he₀ : Continuous e₀ := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp i).comp hb))
  have he₁ : Continuous e₁ := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp j).comp hb))
  have hu' (q : Q) (z : A × X) : (e₀ q z, value (u q z)) ∈ selectionGraph F' := by
    change (g q z.1).val.2 ∈ F (b q z.1.val)
    have hm : (g q z.1).val.2 ∈ F (g q z.1).val.1 := (g q z.1).property
    simpa only [hbg q z.1] using hm
  have hv' (q : Q) (z : A × X) : (e₁ q z, value (v q z)) ∈ selectionGraph F' := by
    change (ref q z.2).val.2 ∈ F (b q z.2)
    have hm : (ref q z.2).val.2 ∈ F (ref q z.2).val.1 := (ref q z.2).property
    simpa only [href_base q z.2] using hm
  let u'₀ (q : Q) : C(A × X, selectionGraph F') :=
    ⟨fun z ↦ ⟨(e₀ q z, value (u q z)), hu' q z⟩,
      ((e₀ q).continuous.prodMk (value.comp (u q)).continuous).subtype_mk _⟩
  let v'₀ (q : Q) : C(A × X, selectionGraph F') :=
    ⟨fun z ↦ ⟨(e₁ q z, value (v q z)), hv' q z⟩,
      ((e₁ q).continuous.prodMk (value.comp (v q)).continuous).subtype_mk _⟩
  let u' : C(Q, C(A × X, selectionGraph F')) :=
    ⟨u'₀, continuous_graphFamily he₀ ((ContinuousMap.continuous_postcomp value).comp u.continuous)
      (fun _ _ ↦ rfl)⟩
  let v' : C(Q, C(A × X, selectionGraph F')) :=
    ⟨v'₀, continuous_graphFamily he₁ ((ContinuousMap.continuous_postcomp value).comp v.continuous)
      (fun _ _ ↦ rfl)⟩
  have hcompat (q : Q) (z : A × X) (hz : (u' q z).val.1 = (v' q z).val.1) :
      (u' q z).val.2 = (v' q z).val.2 + δ q z := by
    have hx : z.1.val = z.2 := congrArg Prod.fst hz
    change value (g q z.1) = value (ref q z.2) + (value (g q z.1) - value (ref q z.1.val))
    rw [← hx]
    abel
  obtain ⟨K, hK, hdiag, hzero⟩ := exists_transportKernel (hF.comp (continuous_snd : Continuous
    (Prod.snd : X × Z → Z))) (fun p ↦ hne p.2) (fun p ↦ hcomplete p.2) (fun p ↦ hconv p.2)
    u' v' δ hcompat
  let L := w.averageKernelCLM (E := H) hA hq
  let s (q : Q) : C(X, H) := L (K q)
  have hs : Continuous s := L.continuous.comp K.continuous
  have hmem (q : Q) (x : X) : s q x ∈ F (b q x) := w.averageKernelCLM_mem hA hq
    _ x (hconv (b q x)) (fun a _ ↦ hK q (a, x))
  let result (q : Q) : C(X, selectionGraph F) :=
    ⟨fun x ↦ ⟨(b q x, s q x), hmem q x⟩,
      ((b q).continuous.prodMk (s q).continuous).subtype_mk _⟩
  let R : C(Q, C(X, selectionGraph F)) := ⟨result, continuous_graphFamily hb hs (fun _ _ ↦ rfl)⟩
  refine ⟨R, liftData R (fun _ _ ↦ rfl) ?_, ?_⟩
  · intro q a
    apply Subtype.ext (Prod.ext (hbg q a).symm ?_)
    change L (K q) a.val = value (g q a)
    rw [w.averageKernelCLM_on]
    exact hdiag q (a, a.val) rfl
  · intro f
    let q : Q := (compactOpenLiftDataMap π A f, f)
    apply ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change b q x = (f x).val.1
      rw [show b q = (compactOpenLiftDataMap π A f).val.1 from rfl, compactOpenLiftDataMap_val]
      rfl
    · change L (K q) x = value (f x)
      refine mem_singleton_iff.mp (w.averageKernelCLM_mem hA hq _ x (convex_singleton _) ?_)
      intro a _
      have hzero' : δ q (a, x) = 0 := by
        change value (g q a) - value (ref q a.val) = 0
        rw [href_fix f, show g q = (compactOpenLiftDataMap π A f).val.2 from rfl,
          compactOpenLiftDataMap_val, ContinuousMap.restrict_apply, sub_self]
      exact mem_singleton_iff.mpr ((hzero q (a, x) hzero').trans (by
        change value (ref q x) = value (f x)
        rw [href_fix f]))

/-- For metrizable domains and metrizable quotients, lifting an open map
with complete convex fibers and extending its prescription on a closed
subset are jointly continuous operations in the compact-open topology. -/
theorem exists_compactOpenLiftData_operator_of_metrizableSpace
    {S : Set H} {p : C(S, Z)} (hpo : IsOpenMap p) (hps : Function.Surjective p)
    (hcomplete : ∀ z, IsComplete (Subtype.val '' (p ⁻¹' ({z} : Set Z))))
    (hconv : ∀ z, Convex ℝ (Subtype.val '' (p ⁻¹' ({z} : Set Z))))
    {A : Set X} (hA : IsClosed A) :
    ∃ L : C(compactOpenLiftData p A × C(X, S), C(X, S)),
      (∀ d f, compactOpenLiftDataMap p A (L (d, f)) = d) ∧
        ∀ f, L (compactOpenLiftDataMap p A f, f) = f := by
  let F (z : Z) := Subtype.val '' (p ⁻¹' ({z} : Set Z))
  have hF : LowerHemicontinuous F := lowerHemicontinuous_image_of_continuous continuous_subtype_val
    (isOpenMap_iff_lowerHemicontinuous.mp hpo)
  have hne (z : Z) : (F z).Nonempty := by
    obtain ⟨x, hx⟩ := hps z
    exact ⟨x.val, x, mem_singleton_iff.mpr hx, rfl⟩
  let π := selectionGraphProjection F
  let I : C(S, selectionGraph F) :=
    ⟨fun x ↦ ⟨(p x, x.val), ⟨x, mem_singleton _, rfl⟩⟩,
      (p.continuous.prodMk continuous_subtype_val).subtype_mk _⟩
  have hJS (x : selectionGraph F) : x.val.2 ∈ S := by
    obtain ⟨y, _, hy⟩ := x.property
    exact hy ▸ y.property
  let J : C(selectionGraph F, S) :=
    ⟨fun x ↦ ⟨x.val.2, hJS x⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have hJ (x : selectionGraph F) : p (J x) = x.val.1 := by
    obtain ⟨y, hy, heq⟩ := x.property
    have heq' : y = J x := Subtype.ext heq
    exact heq' ▸ mem_singleton_iff.mp hy
  let D₀ (d : compactOpenLiftData p A) : compactOpenLiftData π A :=
    ⟨(d.val.1, I.comp d.val.2), ContinuousMap.ext fun a ↦ DFunLike.congr_fun d.property a⟩
  have hD : Continuous D₀ := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((ContinuousMap.continuous_postcomp I).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  obtain ⟨L₀, hL₀, hfix⟩ := exists_compactOpenLiftData_operator_selectionGraph_of_metrizableSpace
    hF hne hcomplete hconv hA
  let Q := compactOpenLiftData p A × C(X, S)
  let D : C(Q, compactOpenLiftData π A × C(X, selectionGraph F)) :=
    ⟨fun q ↦ (D₀ q.1, I.comp q.2), (hD.comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp I).comp continuous_snd)⟩
  let L : C(Q, C(X, S)) := ⟨fun q ↦ J.comp (L₀ (D q)),
    (ContinuousMap.continuous_postcomp J).comp (L₀.continuous.comp D.continuous)⟩
  refine ⟨L, fun d f ↦ Subtype.ext ?_, fun f ↦ ?_⟩
  · have h := congrArg Subtype.val (hL₀ (D₀ d) (I.comp f))
    rw [compactOpenLiftDataMap_val] at h ⊢
    apply Prod.ext
    · apply ContinuousMap.ext fun x ↦ ?_
      change p (J (L₀ (D₀ d, I.comp f) x)) = d.val.1 x
      exact (hJ _).trans (DFunLike.congr_fun (congrArg Prod.fst h) x)
    · apply ContinuousMap.ext fun a ↦ ?_
      change J (L₀ (D₀ d, I.comp f) a.val) = d.val.2 a
      have heq : L₀ (D₀ d, I.comp f) a.val = I (d.val.2 a) :=
        DFunLike.congr_fun (congrArg Prod.snd h) a
      exact (congrArg J heq).trans (Subtype.ext rfl)
  · have hd : D₀ (compactOpenLiftDataMap p A f) = compactOpenLiftDataMap π A (I.comp f) := by
      apply Subtype.ext
      rw [compactOpenLiftDataMap_val]
      apply Prod.ext <;> apply ContinuousMap.ext
      · intro x
        change (compactOpenLiftDataMap p A f).val.1 x = p (f x)
        rw [compactOpenLiftDataMap_val]
        rfl
      · intro a
        change I ((compactOpenLiftDataMap p A f).val.2 a) = I (f a.val)
        rw [compactOpenLiftDataMap_val]
        rfl
    change J.comp (L₀ (D₀ (compactOpenLiftDataMap p A f), I.comp f)) = f
    rw [hd, hfix]
    exact ContinuousMap.ext fun _ ↦ Subtype.ext rfl

/-- The map taking a lift to its base map and its closed-set prescription
has the homotopy lifting property for arbitrary parameter spaces. -/
theorem hasHomotopyLiftingProperty_compactOpenLiftDataMap_of_metrizableSpace
    {S : Set H} {p : C(S, Z)} (hpo : IsOpenMap p) (hps : Function.Surjective p)
    (hcomplete : ∀ z, IsComplete (Subtype.val '' (p ⁻¹' ({z} : Set Z))))
    (hconv : ∀ z, Convex ℝ (Subtype.val '' (p ⁻¹' ({z} : Set Z))))
    {A : Set X} (hA : IsClosed A) (Y : Type*) [TopologicalSpace Y] :
    TauCeti.HasHomotopyLiftingProperty (compactOpenLiftDataMap p A) Y := by
  intro f b hf
  obtain ⟨L, hL, hfix⟩ := exists_compactOpenLiftData_operator_of_metrizableSpace hpo hps hcomplete hconv hA
  let G := L.comp (b.prodMk (f.comp ContinuousMap.snd))
  refine ⟨G, funext fun q ↦ hL (b q) (f q.2), fun y ↦ ?_⟩
  change L (b (0, y), f y) = f y
  rw [hf, hfix]

end LiftData

end UWCommons.MichaelSelections
