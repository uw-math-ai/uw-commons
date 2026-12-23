module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import PaperLib.Topology.Separation.BingHanner
public import UWCommons.MichaelSelections.LinearMetricExtension
public import UWCommons.MichaelSelections.OrdinalTails

import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.PerfectlyNormal
import PaperLib.Topology.Compactification.Realcompact
import PaperLib.Topology.MetricSpace.SeparatedSet
import PaperLib.Topology.Order.SorgenfreyPlane
import TauCeti.Topology.MetricSpace.Kuratowski
import UWCommons.MichaelSelections.BingPerfectExample
import UWCommons.MichaelSelections.ClosedAttachment
import UWCommons.MichaelSelections.SelectionApplications

/-!
# Ordinary convex-hull extensions from closed metrizable subspaces

Michael's *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, footnote 3 and §3, <https://doi.org/10.2307/1969615>, gives
extension into closed convex subsets of Banach spaces. Dugundji's
*An extension of Tietze's theorem*, Pacific J. Math. **1** (1951), 353–367,
Theorem 4.1, <https://doi.org/10.2140/pjm.1951.1.353>, gives the ordinary
convex hull of the prescribed range when the entire domain is metrizable.
The metric factorization is Michael's *Some extension theorems for
continuous functions*, Pacific J. Math. **3** (1953), 789–806,
Lemma 4.3, pp. 795–796, <https://doi.org/10.2140/pjm.1953.3.789>.
In full, a continuous map from a closed subset of X into a metric space M
factors through a closed embedding of M into a metric space if either M
is complete or the closed subset is a Gδ. The source assumes either a
paracompact Hausdorff X or a normal Hausdorff X and separable M. Here collectionwise
normality takes the place of paracompactness, and complete metrizability
of M suffices. The factorization gives the sufficient implications of
Theorem 3.1(a)–(d) for metric absolute (neighborhood) extensors.

Theorem 3.1(b), p. 793, states that a metrizable absolute extensor
(resp. absolute neighborhood extensor) for metrizable spaces is an
absolute extensor (resp. absolute neighborhood extensor) for paracompact
Hausdorff spaces if and only if it is completely metrizable. Theorem 3.2(b)
gives the corresponding equivalences for absolute (neighborhood) retracts.
For the necessary condition, pp. 797–798, equip the metric completion
with the Bing–Hanner topology that isolates the points outside the target.
The target is then closed, and PaperLib proves paracompactness of the
modified space. A neighborhood retraction in that topology produces
arbitrarily small displacement on ordinary open neighborhoods of the
target. Their intersection is the target, so it is a Gδ in the original
completion. For sufficiency, Banach extension from the 1956 selection
theorem gives the collectionwise normality needed for the metric
factorization.

For normal Hausdorff domains, Theorem 3.1(d), p. 793, requires separability
as well as complete metrizability. Proposition 5.1, p. 798, shows that a
neighborhood extensor for normal Hausdorff spaces has only countable
pairwise disjoint families of nonempty open sets. The source uses Bing's
Example H. A sequence of copies of Example G gives a perfectly normal
Hausdorff test space with an unexpandable closed discrete family. A metric
space with this countability property is separable by taking a countable
union of maximal separated nets.

Theorem 3.1(c), p. 793, states that a metrizable absolute extensor
(resp. absolute neighborhood extensor) for metrizable spaces is an
absolute extensor (resp. absolute neighborhood extensor) for perfectly
normal Hausdorff spaces if and only if it is separable. Theorem 3.2(c)
gives the same equivalences for metrizable absolute retracts and
absolute neighborhood retracts. The sufficient implications use the
closed-Gδ alternative of Lemma 4.3. The necessary retraction
implications first attach the perfectly normal domain to the target
along the closed prescription and use Proposition 2.4.

Theorem 3.1(a), p. 793, states that every metrizable absolute
(neighborhood) extensor for metrizable spaces is also one for perfectly
normal paracompact Hausdorff spaces. The associated retraction result
applies in a paracompact Hausdorff space whenever the metrizable
absolute (neighborhood) retract is embedded as a closed Gδ.

Theorem 3.1(e), p. 793, states that a metrizable absolute (neighborhood)
extensor for metrizable spaces is one for completely regular Hausdorff
spaces exactly when it has at most one point. A fixed domain on which
all two-valued prescriptions have neighborhood extensions into any
one nontrivial Hausdorff target must be normal. The pinned Sorgenfrey
plane provides a completely regular Hausdorff domain that fails this test.

Let `A` be a closed metrizable subset of a collectionwise normal space
`X`. Suppose that `A` is completely metrizable or that it is the zero
set of a continuous real function on `X`. For every real locally convex
topological vector space `E`, restriction of continuous maps from `X`
to `A` has a continuous linear right inverse for the compact-open topology.
For nonempty `A`, a single operator is an embedding for pointwise,
compact-open, and uniform convergence, and extends every map with range
in the ordinary convex hull of its prescribed range. For normed `E`
there is also a linear isometric right inverse on bounded continuous
functions with the same range conclusion. When `A` is separable, normality
of `X` suffices for both operators. The compact-subset case of the remark
following Theorem 7.1, p. 805, uses the Stone–Čech compactification to get
the same three topologies for a completely regular Hausdorff domain.

More generally, a prescribed map from a nonempty closed subset into a
real locally convex space has an extension into the ordinary convex hull
of its range whenever the range itself is metrizable and either the range
is completely metrizable or the closed subset is a zero set. Normality
suffices if the range is separable.

The same factorization transfers metric absolute retract and absolute
neighborhood retract extension to these pairs. In particular a map
into a completely metrizable absolute neighborhood retract extends to a
neighborhood of any closed subset of a collectionwise normal space, and
normality suffices when the target is separable.

For the metric factorization used below, embed the prescribed metric
target into a Banach space by the Kuratowski embedding and extend the resulting
map by Michael's Banach-valued extension. Completeness makes the
isometric image closed. For the zero-set case, add one real coordinate
and work in the metrizable subspace where the slice at zero consists
exactly of the embedded metric target. In either case the prescription
factors through a map into a closed subspace of a metrizable space.
The existence of these closed metric factorizations for completely
metrizable targets also characterizes collectionwise normality. For
the converse, take a Banach target, extend the inverse of its closed
embedding by Dugundji's theorem, and compose with the factorization.

Arens, *Extensions of functions in fully normal spaces*, Pacific J.
Math. **2** (1952), 11–23, Theorem 4.1, p. 18,
<https://doi.org/10.2140/pjm.1952.2.11>, gives the extension result cited
in footnote 3 of the 1956 paper. A continuous map from a closed subset
of a paracompact Hausdorff space into a nonempty complete metrizable
convex subset of a locally convex real topological vector space extends
over the whole space with values in that subset. The metric is on the
convex subset. The surrounding vector space need only be locally
convex. Collectionwise normality suffices, and normality suffices
when the convex target is separable. For a nonempty prescribed subset,
the extension can take values in the closure of the convex hull of the
prescribed range relative to the target.
-/

public section

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

universe u v

section MetricFactor

variable {X : Type u} [TopologicalSpace X] [NormalSpace X] {A : Set X}

private theorem exists_isometry_extension {M : Type v} [MetricSpace M]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace M)
    (hA : IsClosed A) (g : C(A, M)) (o : M) :
    ∃ (j : M → (M →ᵇ ℝ)) (q : C(X, M →ᵇ ℝ)),
      Isometry j ∧ ∀ a : A, q a.val = j (g a) := by
  let j := TauCeti.kuratowskiEmbedding o
  have hj : Isometry j := TauCeti.isometry_kuratowskiEmbedding o
  let f : C(A, M →ᵇ ℝ) := ⟨j ∘ g, hj.continuous.comp g.continuous⟩
  have hext : ∃ F : C(X, M →ᵇ ℝ), F.restrict A = f := by
    rcases hX with hX | hM
    · exact hasBanachExtensions_of_collectionwiseNormal hX _ A hA f
    · by_cases hne : A.Nonempty
      · have hsep : IsSeparable (range f) :=
          ((isSeparable_univ_iff.mpr hM).image hj.continuous).mono (by
            rintro _ ⟨a, rfl⟩
            exact mem_image_of_mem _ (mem_univ (g a)))
        obtain ⟨F, hF, _⟩ :=
          exists_extension_range_subset_closedConvexHull_of_isSeparable hA hne f hsep
        exact ⟨F, hF⟩
      · exact ⟨0, ContinuousMap.ext fun a ↦ (hne ⟨a.val, a.property⟩).elim⟩
  obtain ⟨q, hq⟩ := hext
  exact ⟨j, q, hj, fun a ↦ DFunLike.congr_fun hq a⟩

variable {M : Type v} [TopologicalSpace M]

/-- A continuous map into a completely metrizable space on a closed subset factors
through a closed embedding into a metrizable space and a map on the full domain.
Collectionwise normality suffices, and normality suffices for separable targets. -/
theorem exists_closedMetricFactor_of_isCompletelyMetrizableSpace
    [IsCompletelyMetrizableSpace M]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace M)
    (hA : IsClosed A) (g : C(A, M)) (o : M) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧ ∀ a : A, q a.val = j (g a) := by
  let := upgradeIsCompletelyMetrizable M
  obtain ⟨j, q, hj, hq⟩ := exists_isometry_extension hX hA g o
  exact ⟨_, inferInstance, j, q, hj.isClosedEmbedding, hq⟩

omit [NormalSpace X] in
/-- The construction in Michael's Lemma 4.2. Given an ambient continuous
map extending the prescription into a metric space, one more coordinate
makes the embedded target closed and its preimage exactly the zero set. -/
theorem exists_closedMetricFactor_of_zeroSet_of_extension
    {E : Type v} [MetricSpace E] (t : C(X, ℝ)) (hA : A = t ⁻¹' {0})
    (g : C(A, M)) {i : M → E} (hi : IsEmbedding i) (e : C(X, E))
    (he : ∀ a : A, e a.val = i (g a)) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧ (∀ a : A, q a.val = j (g a)) ∧ q ⁻¹' range j = A := by
  let Z : Set (E × ℝ) := {p | p.2 = 0 → p.1 ∈ range i}
  let j (m : M) : Z := ⟨(i m, 0), fun _ ↦ mem_range_self m⟩
  have hjc : Continuous j := (hi.continuous.prodMk continuous_const).subtype_mk _
  have hj : IsEmbedding j :=
    ⟨.of_comp hjc (continuous_fst.comp continuous_subtype_val) hi.isInducing,
      fun x y h ↦ hi.injective (congrArg (fun z : Z ↦ z.val.1) h)⟩
  let q : C(X, Z) :=
    ⟨fun x ↦ ⟨(e x, t x), fun ht ↦ by
      have hx : x ∈ A := by rw [hA]; exact mem_singleton_iff.mpr ht
      exact ⟨g ⟨x, hx⟩, (he ⟨x, hx⟩).symm⟩⟩,
      (e.continuous.prodMk t.continuous).subtype_mk _⟩
  have hslice : range j = (fun z : Z ↦ z.val.2) ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      rfl
    · intro hz
      have hz' : z.val.2 = 0 := hz
      obtain ⟨m, hm⟩ := z.property hz'
      exact ⟨m, Subtype.ext (Prod.ext hm hz'.symm)⟩
  have hjClosed : IsClosed (range j) := by
    rw [hslice]
    exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  refine ⟨Z, inferInstance, j, q, ⟨hj, hjClosed⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    exact Prod.ext (he a) (mem_singleton_iff.mp (hA ▸ a.property))
  · rw [hslice, hA]
    rfl

/-- A continuous map into a metrizable space on a zero set has a closed metric
factorization. Collectionwise normality suffices, and normality suffices for separable
targets. The metric model can distinguish the zero set from its complement. -/
theorem exists_closedMetricFactor_of_zeroSet [MetrizableSpace M]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace M)
    (t : C(X, ℝ)) (hA : A = t ⁻¹' {0}) (g : C(A, M)) (o : M) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧ (∀ a : A, q a.val = j (g a)) ∧ q ⁻¹' range j = A := by
  let : MetricSpace M := metrizableSpaceMetric M
  have hAc : IsClosed A := hA ▸ isClosed_singleton.preimage t.continuous
  obtain ⟨i, e, hi, he⟩ := exists_isometry_extension hX hAc g o
  exact exists_closedMetricFactor_of_zeroSet_of_extension t hA g hi.isEmbedding e he

private theorem exists_closedMetricFactor [MetrizableSpace M]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace M) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace M ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0})
    (g : C(A, M)) (o : M) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧ ∀ a : A, q a.val = j (g a) := by
  rcases hM with hM | ⟨t, ht⟩
  · exact exists_closedMetricFactor_of_isCompletelyMetrizableSpace hX hA g o
  · obtain ⟨Z, hZ, j, q, hj, hq, _⟩ := exists_closedMetricFactor_of_zeroSet hX t ht g o
    exact ⟨Z, hZ, j, q, hj, hq⟩

private theorem exists_zeroSet_of_isClosed_isGδ (hA : IsClosed A) (hG : IsGδ A) :
    ∃ t : C(X, ℝ), A = t ⁻¹' {0} := by
  obtain ⟨U, hU, hEq⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hdisj (n : ℕ) : Disjoint A (U n)ᶜ :=
    Set.disjoint_left.mpr fun x hx hn ↦ hn (mem_iInter.mp (hEq ▸ hx) n)
  choose f hfA hfU _ using fun n ↦
    exists_continuous_zero_one_of_isClosed hA (hU n).isClosed_compl (hdisj n)
  let Z (n : ℕ) := f n ⁻¹' {0}
  have hZ (n : ℕ) : Z n ∈ zeroSets X := mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨f n, rfl⟩
  obtain ⟨t, ht⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp (iInter_mem_zeroSets hZ)
  refine ⟨t, ?_⟩
  rw [← ht]
  ext x
  refine ⟨fun hx ↦ mem_iInter.mpr fun n ↦ hfA n hx, fun hx ↦ ?_⟩
  rw [hEq]
  refine mem_iInter.mpr fun n ↦ ?_
  by_contra hxU
  have hz : f n x = 0 := mem_iInter.mp hx n
  exact zero_ne_one (hz.symm.trans (hfU n hxU))

/-- Michael's Lemma 4.2, for a continuous map already defined on the
whole domain. After changing the metric range, the prescribed part has
closed image and has precisely the original closed Gδ preimage. -/
theorem exists_closedMetricFactor_of_ambient_map {E : Type v} [MetricSpace E]
    (hA : IsClosed A) (hG : IsGδ A) (g : C(X, E)) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : range (g.restrict A) → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧
      (∀ a : A, q a.val = j ⟨g a.val, mem_range_self a⟩) ∧ q ⁻¹' range j = A := by
  obtain ⟨t, ht⟩ := exists_zeroSet_of_isClosed_isGδ hA hG
  let f : C(A, range (g.restrict A)) :=
    ⟨fun a ↦ ⟨g a.val, mem_range_self a⟩,
      (g.restrict A).continuous.subtype_mk (fun a ↦ mem_range_self a)⟩
  exact exists_closedMetricFactor_of_zeroSet_of_extension t ht f
    IsEmbedding.subtypeVal g (fun _ ↦ rfl)

/-- Michael's Lemma 4.3, with collectionwise normality in place of paracompactness.
The completely metrizable target and the closed Gδ prescription are alternative
sufficient conditions, and normality suffices for a separable target. -/
theorem exists_closedMetricFactor_of_complete_or_isGdelta [MetrizableSpace M]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace M) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace M ∨ IsGδ A) (g : C(A, M)) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
      IsClosedEmbedding j ∧ ∀ a : A, q a.val = j (g a) := by
  rcases isEmpty_or_nonempty M with h | ⟨o⟩
  · let j : M → PUnit.{v + 1} := fun _ ↦ PUnit.unit
    have hrange : range j = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨m, _⟩ ↦ h.false m
    have hj : IsClosedEmbedding j := ⟨IsEmbedding.of_subsingleton j, hrange ▸ isClosed_empty⟩
    exact ⟨_, inferInstance, j, ContinuousMap.const X PUnit.unit, hj, fun a ↦ (h.false (g a)).elim⟩
  · obtain ⟨o⟩ := ‹Nonempty M›
    exact exists_closedMetricFactor hX hA (hM.imp id (exists_zeroSet_of_isClosed_isGδ hA)) g o

end MetricFactor

/-- At a limit ordinal of countable cofinality, a real-valued
continuous function can vanish exactly at the endpoint. Every tail
then contains a point where the function differs from its endpoint
value. This exhibits the role of cofinality in Lemma 5.2(a). -/
theorem exists_continuous_not_constant_on_tail_of_countable_cof {ξ : Ordinal.{u}}
    (hξ : Order.IsSuccLimit ξ) (hc : ξ.cof ≤ Cardinal.aleph0) :
    ∃ f : C(Iic ξ, ℝ), f ⊤ = 0 ∧
      ∀ a : Iio (⊤ : Iic ξ), ∃ q : Iic ξ, (a : Iic ξ) < q ∧ f q ≠ f ⊤ := by
  let A : Set (Iic ξ) := {⊤}
  have hG : IsGδ A := (isGDelta_singleton_top_Iic_iff_cof_le_aleph0 ξ).2 hc
  obtain ⟨f, hf⟩ := exists_zeroSet_of_isClosed_isGδ (isClosed_singleton (x := (⊤ : Iic ξ))) hG
  have ht : (⊤ : Iic ξ) ∈ f ⁻¹' ({0} : Set ℝ) := by
    rw [← hf]
    exact mem_singleton _
  have hf0 : f ⊤ = 0 := ht
  refine ⟨f, hf0, fun a ↦ ?_⟩
  have ha : a.val.val < ξ := a.property
  obtain ⟨q, hq⟩ := hξ.lt_iff_nonempty_Ioo.mp ha
  let q' : Iic ξ := ⟨q, hq.2.le⟩
  refine ⟨q', hq.1, fun heq ↦ ?_⟩
  have hq0 : q' ∈ f ⁻¹' ({0} : Set ℝ) := heq.trans hf0
  have hqt : q' ∈ ({⊤} : Set (Iic ξ)) := hf.symm ▸ hq0
  have heq' : q' = (⊤ : Iic ξ) := mem_singleton_iff.mp hqt
  exact hq.2.ne (congrArg (fun a : Iic ξ ↦ a.val) heq')


/-- The extension characterization of collectionwise normality in §3 can be
expressed by factoring each completely metrizable prescription through a closed
subspace of a metrizable space. It suffices to use target and factor spaces in
the universe of the domain. -/
theorem collectionwiseNormal_iff_closedMetricFactorizations
    {X : Type u} [TopologicalSpace X] :
    CollectionwiseNormalSpace X ↔
      ∀ (M : Type u) [TopologicalSpace M] [IsCompletelyMetrizableSpace M] [Nonempty M]
        (A : Set X), IsClosed A → ∀ g : C(A, M),
        ∃ (Z : Type u) (_ : MetricSpace Z) (j : M → Z) (q : C(X, Z)),
          IsClosedEmbedding j ∧ ∀ a : A, q a.val = j (g a) := by
  constructor
  · intro hX M _ _ _ A hA g
    obtain ⟨o⟩ := ‹Nonempty M›
    exact exists_closedMetricFactor_of_isCompletelyMetrizableSpace (Or.inl hX) hA g o
  · intro h
    apply collectionwiseNormal_of_hasBanachExtensions
    intro E _ _ _ A hA g
    obtain ⟨Z, hZ, j, q, hj, hq⟩ := h E A hA g
    let e := hj.isEmbedding.toHomeomorph
    let k : C(range j, E) := ⟨e.symm, e.symm.continuous⟩
    obtain ⟨F, hF, _⟩ := dugundji_extension_space hj.isClosed_range k
    refine ⟨F.comp q, ContinuousMap.ext fun a ↦ ?_⟩
    change F (q a.val) = g a
    rw [hq a]
    exact (DFunLike.congr_fun hF (e (g a))).trans (e.symm_apply_apply _)

/-- At the uncountable limit ordinal ω₁ + ω, both failures in the
cardinality-only formulation of Lemma 5.2 can occur. A continuous real
function varies on every tail, and an open neighborhood of the endpoint
slice over a countable discrete space contains no uniform tail. -/
theorem ordinal_tail_counterexample_Iic_omegaOne_add_omega :
    let Q := Iic (Ordinal.omega 1 + Ordinal.omega 0 : Ordinal.{u})
    (∃ f : C(Q, ℝ), f ⊤ = 0 ∧
      ∀ a : Iio (⊤ : Q), ∃ q : Q, (a : Q) < q ∧ f q ≠ f ⊤) ∧
    (∃ U : Set (Q × ℕ), IsOpen U ∧ (∀ n, (⊤, n) ∈ U) ∧
      ∀ a : Iio (⊤ : Q), ¬ (Ioi (a : Q) ×ˢ (univ : Set ℕ) ⊆ U)) := by
  let ξ : Ordinal.{u} := Ordinal.omega 1 + Ordinal.omega 0
  let Q := Iic ξ
  have hξ : Order.IsSuccLimit ξ := by
    apply Ordinal.isSuccLimit_add
    rw [Ordinal.omega_zero]
    exact Ordinal.isSuccLimit_omega0
  have hcf : ξ.cof ≤ Cardinal.aleph0 :=
    (isGDelta_singleton_top_Iic_iff_cof_le_aleph0 ξ).1 isGDelta_singleton_top_Iic_omegaOne_add_omega
  obtain ⟨f, hf0, hf⟩ := exists_continuous_not_constant_on_tail_of_countable_cof hξ hcf
  let U : Set (Q × ℕ) := {p | |f p.1| < (1 : ℝ) / (p.2 + 1)}
  refine ⟨⟨f, hf0, hf⟩, U, ?_, ?_, ?_⟩
  · have ha : Continuous (fun p : Q × ℕ ↦ |f p.1|) :=
      (f.continuous.comp continuous_fst).abs
    have hb : Continuous (fun p : Q × ℕ ↦ (1 : ℝ) / (p.2 + 1)) :=
      (continuous_of_discreteTopology (f := fun n : ℕ ↦ (1 : ℝ) / (n + 1))).comp continuous_snd
    exact isOpen_lt ha hb
  · intro n
    change |f ⊤| < (1 : ℝ) / (n + 1)
    rw [hf0, abs_zero]
    positivity
  · intro a ha
    obtain ⟨q, haq, hq⟩ := hf a
    have hp : 0 < |f q| := abs_pos.mpr (hf0 ▸ hq)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    have hm : (q, n) ∈ U := ha ⟨haq, mem_univ _⟩
    exact (not_lt_of_ge hn.le) hm


section LinearExtension

variable {X : Type u} [TopologicalSpace X] [NormalSpace X] {A : Set X} [MetrizableSpace A]

/-- The simultaneous extension in Michael's Theorem 7.1 works in all three
topologies under the hypotheses of the closed metric factorization in Lemma 4.3.
Collectionwise normality suffices, and normality suffices for a separable
prescribed subspace. -/
theorem exists_linear_extension_convexHull_three_topologies_of_metrizable_subspace
    {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace A) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace A ∨ IsGδ A) (hne : A.Nonempty) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (∀ f, range (T f) ⊆ convexHull ℝ (range f)) ∧
      IsEmbedding T ∧
      @IsEmbedding _ _ (ContinuousMap.pointwiseTopology A E) (ContinuousMap.pointwiseTopology X E) T ∧
      @IsEmbedding _ _ (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
        (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace T := by
  obtain ⟨Z, hZ, j, q, hj, hq⟩ :=
    exists_closedMetricFactor_of_complete_or_isGdelta hX hA hM (ContinuousMap.id A)
  exact exists_linear_extension_convexHull_three_topologies_of_closedMetricFactor hne hj hq

/-- A closed completely metrizable subspace, or a metrizable zero set, has one
compact-open continuous linear extension operator preserving the ordinary convex hull
of the prescribed range. The ambient space can be collectionwise normal, or normal
when the subspace is separable. -/
theorem exists_continuousLinearMap_extension_convexHull_of_metrizable_subspace
    {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace A) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace A ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0}) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · subst A
    exact ⟨0, fun _ ↦ ContinuousMap.ext fun a ↦ a.property.elim,
      fun h ↦ (not_nonempty_empty h).elim⟩
  obtain ⟨Z, hZ, j, q, hj, hq⟩ :=
    exists_closedMetricFactor hX hA hM (ContinuousMap.id A) ⟨a₀, ha₀⟩
  obtain ⟨T, hT, hHull, _, _, _⟩ :=
    exists_linear_extension_convexHull_three_topologies_of_closedMetricFactor (E := E) ⟨a₀, ha₀⟩ hj hq
  exact ⟨T, hT, fun _ ↦ hHull⟩

/-- The same metric factorization gives a linear isometric extension of bounded
continuous functions, with the ordinary convex hull as a pointwise range bound. -/
theorem exists_linearIsometry_bounded_extension_convexHull_of_metrizable_subspace
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace A) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace A ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0}) :
    ∃ T : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E), (∀ (f : A →ᵇ E) (a : A), T f a.val = f a) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  obtain ⟨L, hL, hLrange⟩ :=
    exists_continuousLinearMap_extension_convexHull_of_metrizable_subspace (E := E) hX hA hM
  exact exists_linearIsometry_bounded_extension_convexHull_of_linear_extension L.toLinearMap hL hLrange

end LinearExtension

/-- Michael's remark following Theorem 7.1, pp. 804–805, case (c).
For a nonempty compact metrizable subset of a completely regular Hausdorff
space, simultaneous extension preserves the ordinary convex hull and is
an embedding for all three topologies. -/
theorem exists_linear_extension_convexHull_three_topologies_of_compact_subspace
    {X : Type u} [TopologicalSpace X] [T35Space X] {A : Set X} [MetrizableSpace A]
    {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (∀ f, range (T f) ⊆ convexHull ℝ (range f)) ∧
      IsEmbedding T ∧
      @IsEmbedding _ _ (ContinuousMap.pointwiseTopology A E) (ContinuousMap.pointwiseTopology X E) T ∧
      @IsEmbedding _ _ (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
        (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace T := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : MetricSpace A := metrizableSpaceMetric A
  let j : A → StoneCech X := stoneCechUnit ∘ Subtype.val
  have hj : IsEmbedding j := isEmbedding_stoneCechUnit.comp IsEmbedding.subtypeVal
  have hB : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  let e := hj.toHomeomorph
  let g : C(range j, A) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨Z, hZ, k, q, hk, hq⟩ :=
    exists_closedMetricFactor_of_isCompletelyMetrizableSpace
      (Or.inr (inferInstance : SeparableSpace A)) hB g ⟨a, ha⟩
  let qX := q.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  apply exists_linear_extension_convexHull_three_topologies_of_closedMetricFactor ⟨a, ha⟩ hk (q := qX)
  intro b
  exact (hq (e b)).trans (congrArg k (e.symm_apply_apply b))

section ExtensionByRange

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X}

/-- Ordinary convex-hull extension can be applied through the range of a single
prescription, even for a nonmetrizable prescribed subset and an incomplete target. -/
theorem exists_extension_range_subset_convexHull_of_metrizable_range
    (hA : IsClosed A) (hne : A.Nonempty) (g : C(A, E)) [MetrizableSpace (range g)]
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace (range g))
    (hM : IsCompletelyMetrizableSpace (range g) ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0}) :
    ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ convexHull ℝ (range g) := by
  obtain ⟨a₀, ha₀⟩ := hne
  let gr : C(A, range g) :=
    ⟨fun a ↦ ⟨g a, mem_range_self a⟩, g.continuous.subtype_mk _⟩
  obtain ⟨Z, hZ, j, q, hj, hq⟩ := exists_closedMetricFactor hX hA hM gr (gr ⟨a₀, ha₀⟩)
  let e := hj.isEmbedding.toHomeomorph
  let k : C(range j, E) := ⟨fun b ↦ (e.symm b).val, continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨F, hF, hFhull⟩ := dugundji_extension_space hj.isClosed_range k
  have hB : (range j).Nonempty := ⟨j (gr ⟨a₀, ha₀⟩), mem_range_self _⟩
  have hk : range k ⊆ range g := by
    rintro _ ⟨b, rfl⟩
    exact (e.symm b).property
  refine ⟨F.comp q, ContinuousMap.ext fun a ↦ ?_, ?_⟩
  · change F (q a.val) = g a
    rw [hq a]
    exact (DFunLike.congr_fun hF (e (gr a))).trans
      (congrArg Subtype.val (e.symm_apply_apply (gr a)))
  · rintro _ ⟨x, rfl⟩
    exact convexHull_mono hk (hFhull hB (mem_range_self (q x)))

/-- On a perfectly normal space a prescription with a separable metrizable range
extends within its ordinary convex hull. -/
theorem exists_extension_range_subset_convexHull_of_perfectlyNormalSpace
    {W : Type*} [TopologicalSpace W] [PerfectlyNormalSpace W] {B : Set W}
    (hB : IsClosed B) (hne : B.Nonempty) (g : C(B, E))
    [MetrizableSpace (range g)] [SeparableSpace (range g)] :
    ∃ f : C(W, E), f.restrict B = g ∧ range f ⊆ convexHull ℝ (range g) := by
  obtain ⟨t, ht, _⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstance : PerfectlyNormalSpace W) B hB
  exact exists_extension_range_subset_convexHull_of_metrizable_range hB hne g
    (Or.inr inferInstance) (Or.inr ⟨t, ht⟩)

end ExtensionByRange

section Retracts

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y]
  {A : Set X}

/-- An absolute retract for metrizable spaces gives global extension on these
closed pairs, including when the source is collectionwise normal and the target
is completely metrizable. -/
theorem exists_extension_of_metricAbsoluteRetract
    (hY : IsAbsoluteRetractForMetrizable Y)
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace Y) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace Y ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0})
    (g : C(A, Y)) : ∃ f : C(X, Y), f.restrict A = g := by
  have := hY.metrizableSpace
  obtain ⟨o⟩ := hY.nonempty
  obtain ⟨Z, hZ, j, q, hj, hq⟩ := exists_closedMetricFactor hX hA hM g o
  let e := hj.isEmbedding.toHomeomorph
  let k : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨F, hF⟩ := hY.exists_extension hj.isClosed_range k
  refine ⟨F.comp q, ContinuousMap.ext fun a ↦ ?_⟩
  change F (q a.val) = g a
  rw [hq a]
  exact (DFunLike.congr_fun hF (e (g a))).trans (e.symm_apply_apply _)

/-- Neighborhood extension into an absolute neighborhood retract for metrizable
spaces transfers to the same closed pairs. -/
theorem exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract
    (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y)
    (hX : CollectionwiseNormalSpace X ∨ SeparableSpace Y) (hA : IsClosed A)
    (hM : IsCompletelyMetrizableSpace Y ∨ ∃ t : C(X, ℝ), A = t ⁻¹' {0})
    (g : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
      ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a := by
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · subst A
    exact ⟨∅, isOpen_empty, Subset.rfl, g, fun _ ↦ rfl⟩
  have := hY.metrizableSpace
  obtain ⟨Z, hZ, j, q, hj, hq⟩ := exists_closedMetricFactor hX hA hM g (g ⟨a₀, ha₀⟩)
  let e := hj.isEmbedding.toHomeomorph
  let k : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨V, hV, hBV, F, hF⟩ := hY.exists_extension hj.isClosed_range k
  let U : Set X := q ⁻¹' V
  have hAU : A ⊆ U := fun a ha ↦ show q a ∈ V from hBV ⟨g ⟨a, ha⟩, (hq ⟨a, ha⟩).symm⟩
  refine ⟨U, hV.preimage q.continuous, hAU, F.comp (q.restrictPreimage V), fun a ↦ ?_⟩
  have hqa : q.restrictPreimage V ⟨a.val, hAU a.property⟩ = ⟨j (g a), hBV (e (g a)).property⟩ :=
    Subtype.ext (hq a)
  change F (q.restrictPreimage V ⟨a.val, hAU a.property⟩) = g a
  rw [hqa]
  exact (hF (e (g a))).trans (e.symm_apply_apply _)

end Retracts

section CompletelyMetrizableConvexExtension

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} {D : Set E}

/-- Arens's Theorem 4.1, cited in Michael's footnote 3, with the domain
hypotheses of Michael's closed metric factorization. The convex subset
carries a completely metrizable topology inherited from a locally convex
space. -/
theorem exists_extension_to_completelyMetrizable_convex [NormalSpace X]
    [IsCompletelyMetrizableSpace D] (hX : CollectionwiseNormalSpace X ∨ SeparableSpace D)
    (hD : Convex ℝ D) (hne : D.Nonempty) (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g :=
  exists_extension_of_metricAbsoluteRetract
    (isAbsoluteRetractForMetrizable_of_convex hne hD) hX hA (.inl inferInstance) g

omit [LocallyConvexSpace ℝ E] in
/-- In a metrizable convex subset of a topological vector space, taking the
relative closed convex hull preserves separability. Each finite barycenter
map is continuous into the convex subset with its relative topology. -/
theorem isSeparable_relative_closedConvexHull [MetrizableSpace D]
    (hD : Convex ℝ D) {s : Set D} (hs : IsSeparable s) :
    IsSeparable ((Subtype.val : D → E) ⁻¹' closure (convexHull ℝ (Subtype.val '' s))) := by
  classical
  let T : Set E := convexHull ℝ (Subtype.val '' s)
  have hTD : T ⊆ D := convexHull_min (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) hD
  let R : Set D := Subtype.val ⁻¹' T
  have hR : (Subtype.val : D → E) '' R = T := by
    exact image_preimage_eq_inter_range.trans
      (inter_eq_left.mpr (by simpa only [Subtype.range_coe] using hTD))
  change IsSeparable ((Subtype.val : D → E) ⁻¹' closure T)
  rw [← hR, ← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  apply IsSeparable.closure
  let : SeparableSpace s := hs.separableSpace
  let weights (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let P (n : ℕ) := weights n × (Fin n → s)
  let barycenter (n : ℕ) (p : P n) : E := ∑ i, p.1.val i • (p.2 i).val.val
  have hbarycenter (n : ℕ) (p : P n) : barycenter n p ∈ T :=
    mem_convexHull_of_exists_fintype p.1.val (fun i ↦ (p.2 i).val.val)
      p.1.property.1 p.1.property.2 (fun i ↦ mem_image_of_mem _ (p.2 i).property) rfl
  let b (n : ℕ) (p : P n) : D := ⟨barycenter n p, hTD (hbarycenter n p)⟩
  have hb (n : ℕ) : Continuous (b n) := by
    refine (continuous_finsetSum _ fun i _ ↦ ?_).subtype_mk _
    exact ((continuous_apply i).comp continuous_subtype_val |>.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd)))
  have hcover : R ⊆ ⋃ n, range (b n) := by
    intro x hx
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose a ha heq using hz
    let e := Fintype.equivFin ι
    let w' : weights (Fintype.card ι) :=
      ⟨w ∘ e.symm, fun i ↦ hw₀ (e.symm i), (e.symm.sum_comp w).trans hw₁⟩
    let a' (i : Fin (Fintype.card ι)) : s := ⟨a (e.symm i), ha (e.symm i)⟩
    refine mem_iUnion.mpr ⟨Fintype.card ι, ⟨(w', a'), Subtype.ext ?_⟩⟩
    change (∑ i, w (e.symm i) • (a (e.symm i)).val) = x.val
    simp only [heq]
    exact (e.symm.sum_comp (fun i ↦ w i • z i)).trans hsum
  exact (IsSeparable.iUnion fun n ↦ isSeparable_range (hb n)).mono hcover

/-- The extension can stay in the relative closed convex hull of the
prescribed values within a completely metrizable convex target. A separable
prescribed range suffices on a normal domain. -/
theorem exists_extension_range_subset_relative_closedConvexHull [NormalSpace X]
    [IsCompletelyMetrizableSpace D]
    (hD : Convex ℝ D) (hA : IsClosed A) (hne : A.Nonempty) (g : C(A, D))
    (hX : CollectionwiseNormalSpace X ∨ IsSeparable (range g)) :
    ∃ f : C(X, D), f.restrict A = g ∧
      Subtype.val '' range f ⊆ closure (convexHull ℝ (Subtype.val '' range g)) := by
  let H : Set E := D ∩ closure (convexHull ℝ (Subtype.val '' range g))
  have hH (a : A) : (g a).val ∈ H :=
    ⟨(g a).property, subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ (mem_range_self a)))⟩
  have hHD : H ⊆ D := inter_subset_left
  have hi : IsClosedEmbedding (inclusion hHD) := by
    apply IsClosedEmbedding.inclusion
    have heq : Subtype.val ⁻¹' H = (Subtype.val : D → E) ⁻¹'
        closure (convexHull ℝ (Subtype.val '' range g)) := by
      ext x
      simp [H]
    rw [heq]
    exact isClosed_closure.preimage continuous_subtype_val
  let : IsCompletelyMetrizableSpace H := hi.IsCompletelyMetrizableSpace
  have hX' : CollectionwiseNormalSpace X ∨ SeparableSpace H := hX.imp id fun hsep ↦ by
    have hs : IsSeparable (range (inclusion hHD)) := by
      rw [range_inclusion]
      exact (isSeparable_relative_closedConvexHull hD hsep).mono fun _ hx ↦ hx.2
    let : SeparableSpace (range (inclusion hHD)) := hs.separableSpace
    let e := hi.isEmbedding.toHomeomorph
    exact e.symm.surjective.denseRange.separableSpace e.symm.continuous
  obtain ⟨a, ha⟩ := hne
  let gH : C(A, H) := ⟨fun a ↦ ⟨(g a).val, hH a⟩,
    (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  obtain ⟨F, hF⟩ := exists_extension_to_completelyMetrizable_convex hX'
    (hD.inter (convex_convexHull ℝ _).closure) ⟨_, hH ⟨a, ha⟩⟩ hA gH
  let i : C(H, D) := ⟨inclusion hHD, hi.continuous⟩
  refine ⟨i.comp F, ContinuousMap.ext fun a ↦ ?_, ?_⟩
  · exact congrArg i (DFunLike.congr_fun hF a)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact (F x).property.2

end CompletelyMetrizableConvexExtension

section CompleteMetrizability

open UniformSpace

/-- The closed core of a Bing–Hanner modification is a Gδ in the modified
topology exactly when the original subset is a Gδ. Open neighborhoods of
the core in the modified topology contain ordinary open neighborhoods of
the entire subset. -/
theorem isGδ_bingHanner_core_iff {M : Type*} [TopologicalSpace M] {A : Set M} :
    IsGδ (BingHanner.val ⁻¹' A : Set (BingHanner M A)) ↔ IsGδ A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage continuous_val_bingHanner⟩
  obtain ⟨W, hWo, hW⟩ := h.eq_iInter_nat
  choose V hVo D hD heq using fun n ↦ isOpen_bingHanner_iff.mp (hWo n)
  have hA : A = ⋂ n, V n := by
    ext x
    constructor
    · intro hx
      have hxW : BingHanner.of x ∈ ⋂ n, W n := hW ▸ hx
      refine mem_iInter.mpr fun n ↦ ?_
      have hn := mem_iInter.mp hxW n
      rw [heq n] at hn
      exact (show x ∈ V n ∪ D n from hn).resolve_right (fun hxn ↦ hD n hxn hx)
    · intro hx
      have hxW : BingHanner.of x ∈ ⋂ n, W n := mem_iInter.mpr fun n ↦ by
        rw [heq n]
        exact Or.inl (mem_iInter.mp hx n)
      rw [← hW] at hxW
      exact hxW
  exact hA ▸ IsGδ.iInter_of_isOpen hVo

/-- Hanner's necessity argument used in Michael, Theorem 3.2(b), pp. 797–798.
A subset of a metric space is a Gδ if it is a neighborhood retract after
isolating all the points outside it. -/
theorem isGδ_of_bingHanner_neighborhood_retraction {M : Type*} [MetricSpace M]
    {A : Set M} {U : Set (BingHanner M A)} (hU : IsOpen U)
    (hAU : (BingHanner.val ⁻¹' A : Set (BingHanner M A)) ⊆ U) (r : C(U, A))
    (hr : ∀ a : A, r ⟨BingHanner.of a.val, hAU a.property⟩ = a) :
    IsGδ A := by
  let displacement (x : U) := dist (r x).val x.val.val
  have hcont : Continuous displacement :=
    (continuous_subtype_val.comp r.continuous).dist
      (continuous_val_bingHanner.comp continuous_subtype_val)
  let W (n : ℕ) : Set (BingHanner M A) :=
    Subtype.val '' {x : U | displacement x < 1 / (n + 1 : ℝ)}
  have hWo (n : ℕ) : IsOpen (W n) :=
    hU.isOpenMap_subtype_val _ (isOpen_lt hcont continuous_const)
  have hAW (n : ℕ) (a : A) : BingHanner.of a.val ∈ W n := by
    refine ⟨⟨BingHanner.of a.val, hAU a.property⟩, ?_, rfl⟩
    change dist (r ⟨BingHanner.of a.val, hAU a.property⟩).val a.val < 1 / (n + 1 : ℝ)
    rw [hr a, dist_self]
    positivity
  apply isGδ_bingHanner_core_iff.mp
  have hA : (BingHanner.val ⁻¹' A : Set (BingHanner M A)) = ⋂ n, W n := by
    refine Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun n ↦ ?_) ?_
    · simpa only [BingHanner.of_val] using hAW n ⟨x.val, hx⟩
    intro x hx
    have hxn (n : ℕ) := mem_iInter.mp hx n
    have hxu : x ∈ U := by
      obtain ⟨z, _, hz⟩ := hxn 0
      exact hz ▸ z.property
    let z : U := ⟨x, hxu⟩
    have hsmall (n : ℕ) : displacement z < 1 / (n + 1 : ℝ) := by
      obtain ⟨y, hy, hyz⟩ := hxn n
      have : y = z := Subtype.ext hyz
      exact this ▸ hy
    have hzero : displacement z = 0 := by
      by_contra h
      have hd : 0 < displacement z := lt_of_le_of_ne dist_nonneg (Ne.symm h)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      exact (not_lt_of_ge hn.le) (hsmall n)
    have heq : (r z).val = x.val := eq_of_dist_eq_zero hzero
    change x.val ∈ A
    exact heq ▸ (r z).property
  exact hA ▸ IsGδ.iInter_of_isOpen hWo

/-- The necessary implication of Michael's Theorem 3.2(b) for neighborhood
retracts. The only ambient space needed is the modified metric completion. -/
theorem isCompletelyMetrizableSpace_of_paracompact_neighborhood_retraction
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (retract : ∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) :
    IsCompletelyMetrizableSpace Y := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let A := range ((↑) : Y → Completion Y)
  let e : Y ≃ₜ A := (Completion.coe_isometry (α := Y)).isEmbedding.toHomeomorph
  let B : Set (BingHanner (Completion Y) A) := BingHanner.val ⁻¹' A
  let core := bingHannerCoreHomeomorph A
  let j : Y → BingHanner (Completion Y) A := Subtype.val ∘ core.symm ∘ e
  have hj : IsClosedEmbedding j :=
    isClosed_preimage_bingHanner.isClosedEmbedding_subtypeVal.comp
      (core.symm.isClosedEmbedding.comp e.isClosedEmbedding)
  have hrange : range j = B := by
    rw [show j = Subtype.val ∘ (core.symm ∘ e) from rfl,
      (core.symm.surjective.comp e.surjective).range_comp, Subtype.range_val]
  obtain ⟨U, hU, hjU, r, hr⟩ := retract _ j hj
  have hBU : B ⊆ U := hrange ▸ hjU
  let f : C(U, A) := ⟨e ∘ r, e.continuous.comp r.continuous⟩
  have hf (a : A) : f ⟨BingHanner.of a.val, hBU a.property⟩ = a := by
    have ha : j (e.symm a) = BingHanner.of a.val := by
      change (core.symm (e (e.symm a))).val = _
      rw [e.apply_symm_apply, bingHannerCoreHomeomorph_symm_apply]
    have harg : (⟨j (e.symm a), hjU (mem_range_self _)⟩ : U) =
        ⟨BingHanner.of a.val, hBU a.property⟩ := Subtype.ext ha
    change e (r ⟨BingHanner.of a.val, hBU a.property⟩) = a
    rw [← harg, hr, e.apply_symm_apply]
  have : IsCompletelyMetrizableSpace A :=
    (isGδ_of_bingHanner_neighborhood_retraction hU hBU f hf).isCompletelyMetrizableSpace
  exact e.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- The necessary implication of Michael's Theorem 3.1(b) for neighborhood
extensors, using the inverse of a closed embedding as the prescription. -/
theorem isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (extend : ∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) :
    IsCompletelyMetrizableSpace Y := by
  apply isCompletelyMetrizableSpace_of_paracompact_neighborhood_retraction
  intro X _ _ _ j hj
  let e := hj.isEmbedding.toHomeomorph
  let g : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨U, hU, hJU, r, hr⟩ := extend X (range j) hj.isClosed_range g
  exact ⟨U, hU, hJU, r, fun y ↦ (hr (e y)).trans (e.symm_apply_apply y)⟩

/-- The selection extension theorem gives disjoint open expansions of
discrete closed families on a paracompact Hausdorff domain. -/
theorem collectionwiseNormalSpace_of_paracompactHausdorff
    (X : Type*) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    CollectionwiseNormalSpace X :=
  collectionwiseNormal_of_hasBanachExtensions (fun E _ _ _ _ hA g ↦ by
    obtain ⟨f, _, hf⟩ := exists_continuous_selection_extend
      (F := fun _ ↦ (univ : Set E)) LowerHemicontinuous.const (fun _ ↦ univ_nonempty)
      (fun _ ↦ isClosed_univ) (fun _ ↦ convex_univ) hA (g := g) (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩)

/-- The original paracompact Hausdorff case of Arens's Theorem 4.1. -/
theorem exists_extension_to_completelyMetrizable_convex_of_paracompactSpace
    {X : Type u} {E : Type v} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} {D : Set E}
    [IsCompletelyMetrizableSpace D]
    (hD : Convex ℝ D) (hne : D.Nonempty) (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g :=
  exists_extension_to_completelyMetrizable_convex
    (.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hD hne hA g

/-- Michael, Theorem 3.1(b), neighborhood case. A metric absolute neighborhood
retract extends prescriptions to neighborhoods in every paracompact Hausdorff
domain exactly when it is completely metrizable. -/
theorem paracompactNeighborhoodExtension_iff_isCompletelyMetrizableSpace
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : IsAbsoluteNeighborhoodExtensorForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) ↔ IsCompletelyMetrizableSpace Y := by
  refine ⟨isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension, ?_⟩
  intro hM X _ _ _ A hA g
  have hR := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mpr
    ⟨inferInstance, hY⟩
  exact exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract hR
    (Or.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hA (Or.inl hM) g

/-- Michael, Theorem 3.1(b), global case. A metric absolute retract extends
prescriptions on closed subsets of every paracompact Hausdorff domain exactly
when it is completely metrizable. -/
theorem paracompactExtension_iff_isCompletelyMetrizableSpace
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : IsAbsoluteExtensorForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) ↔
      IsCompletelyMetrizableSpace Y := by
  constructor
  · intro h
    apply isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension
    intro X _ _ _ A hA g
    obtain ⟨f, hf⟩ := h X A hA g
    exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ, fun a ↦ DFunLike.congr_fun hf a⟩
  · intro hM X _ _ _ A hA g
    have hR := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mpr
      ⟨inferInstance, hY⟩
    exact exists_extension_of_metricAbsoluteRetract hR
      (Or.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hA (Or.inl hM) g

/-- Michael, Theorem 3.2(b), neighborhood case. A metric absolute neighborhood
retract is an absolute neighborhood retract for paracompact Hausdorff spaces
exactly when it is completely metrizable. -/
theorem paracompactNeighborhoodRetract_iff_isCompletelyMetrizableSpace
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
      IsCompletelyMetrizableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mp hY
  exact paracompactNeighborhoodRetract_iff_paracompactNeighborhoodExtension.trans
    (paracompactNeighborhoodExtension_iff_isCompletelyMetrizableSpace he)

/-- Michael, Theorem 3.2(b), global case. A metric absolute retract is an
absolute retract for paracompact Hausdorff spaces exactly when it is completely
metrizable. -/
theorem paracompactRetract_iff_isCompletelyMetrizableSpace
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
      IsCompletelyMetrizableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mp hY
  exact paracompactRetract_iff_paracompactExtension.trans
    (paracompactExtension_iff_isCompletelyMetrizableSpace he)

/-- Michael's Proposition 5.1, p. 798, with the test restricted to perfectly
normal Hausdorff domains. A neighborhood extensor for these domains has the
countable chain condition. -/
theorem countable_disjoint_open_of_perfectlyNormal_neighborhood_extension
    {Y : Type u} [TopologicalSpace Y]
    (extend : ∀ (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a)
    {ι : Type u} {V : ι → Set Y} (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hVne : ∀ i, (V i).Nonempty) :
    Countable ι := by
  choose y hy using hVne
  let X := BingPerfectExample ι
  let K (i : ι) : Set X := {BingPerfectExample.marked i}
  let A := ⋃ i, K i
  have hK : IsDiscreteFamily K := BingPerfectExample.isDiscreteFamily_marked
  have hA : IsClosed A := hK.locallyFinite.isClosed_iUnion (fun _ ↦ isClosed_singleton)
  obtain ⟨g, hg⟩ := exists_continuous_on_discrete_family hK y
  obtain ⟨U, hU, hAU, f, hf⟩ := extend X A hA g
  let W (i : ι) : Set X := Subtype.val '' (f ⁻¹' V i)
  have hWo (i : ι) : IsOpen (W i) :=
    hU.isOpenMap_subtype_val _ ((hVo i).preimage f.continuous)
  have hWd : Pairwise fun i j ↦ Disjoint (W i) (W j) := by
    intro i j hij
    exact (Set.disjoint_image_iff Subtype.val_injective).mpr ((hVd hij).preimage f)
  have hW (i : ι) : ∃ d, BingPerfectExample.marked d ∈ W i := by
    let x : A := ⟨BingPerfectExample.marked i, mem_iUnion_of_mem i (mem_singleton _)⟩
    refine ⟨i, ⟨⟨x.val, hAU x.property⟩, ?_, rfl⟩⟩
    change f ⟨x.val, hAU x.property⟩ ∈ V i
    rw [hf x, hg i x (mem_singleton _)]
    exact hy i
  exact BingPerfectExample.countable_of_pairwiseDisjoint_of_mem_range_marked hWo hWd hW

/-- Michael, Proposition 5.1, p. 798, for neighborhood extensors on
normal Hausdorff domains. -/
theorem countable_disjoint_open_of_normal_neighborhood_extension
    {Y : Type u} [TopologicalSpace Y]
    (extend : ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a)
    {ι : Type u} {V : ι → Set Y} (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hVne : ∀ i, (V i).Nonempty) :
    Countable ι :=
  countable_disjoint_open_of_perfectlyNormal_neighborhood_extension
    (fun X _ _ _ A hA g ↦ extend X A hA g) hVo hVd hVne

private theorem separableSpace_of_countable_disjoint_open
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (countable : ∀ {ι : Type u} (V : ι → Set Y), (∀ i, IsOpen (V i)) →
      (Pairwise fun i j ↦ Disjoint (V i) (V j)) → (∀ i, (V i).Nonempty) → Countable ι) :
    SeparableSpace Y := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let radius (n : ℕ) : ℝ := 1 / (n + 1)
  have hp (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  choose D _ hDs hDc _ using fun n ↦
    Metric.exists_maximal_isSeparatedBy (C := (univ : Set Y)) (hp n)
  have hcount (n : ℕ) : (D n).Countable := by
    apply Set.countable_coe_iff.mp
    refine countable (fun x : D n ↦ Metric.ball x.val (radius n / 2))
      (fun _ ↦ Metric.isOpen_ball) ?_ (fun x ↦ ⟨x.val, Metric.mem_ball_self (half_pos (hp n))⟩)
    intro x y hxy
    apply disjoint_left.mpr
    intro z hx hy
    have hx' : dist z x.val < radius n / 2 := hx
    have hy' : dist z y.val < radius n / 2 := hy
    have hsep := hDs n x.property y.property (fun h ↦ hxy (Subtype.ext h))
    have htri := dist_triangle x.val z y.val
    rw [dist_comm x.val z] at htri
    linarith
  refine ⟨⟨⋃ n, D n, countable_iUnion hcount, Metric.dense_iff.mpr ?_⟩⟩
  intro y ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx, hd⟩ := mem_iUnion₂.mp (hDc n (mem_univ y))
  have hdist : dist y x < ε := (Metric.mem_ball.mp hd).trans hn
  exact ⟨x, Metric.mem_ball.mpr (by simpa only [dist_comm x y] using hdist),
    mem_iUnion_of_mem n hx⟩

/-- Michael, Theorem 3.1(d), neighborhood case. A metric absolute neighborhood
extensor extends to neighborhoods in every normal Hausdorff space exactly when
it is separable and completely metrizable. -/
theorem normalNeighborhoodExtension_iff_separable_completelyMetrizable
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : IsAbsoluteNeighborhoodExtensorForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) ↔
      SeparableSpace Y ∧ IsCompletelyMetrizableSpace Y := by
  constructor
  · intro h
    refine ⟨separableSpace_of_countable_disjoint_open (fun _ hVo ↦
      countable_disjoint_open_of_normal_neighborhood_extension h hVo),
      isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension ?_⟩
    intro X _ _ _ A hA g
    exact h X A hA g
  · rintro ⟨hsep, hM⟩ X _ _ _ A hA g
    have hR := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mpr
      ⟨inferInstance, hY⟩
    exact exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract hR
      (Or.inr hsep) hA (Or.inl hM) g

/-- Michael, Theorem 3.1(d), global case. A metric absolute extensor extends
maps from all closed subsets of normal Hausdorff spaces exactly when it is
separable and completely metrizable. -/
theorem normalExtension_iff_separable_completelyMetrizable
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : IsAbsoluteExtensorForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) ↔
      SeparableSpace Y ∧ IsCompletelyMetrizableSpace Y := by
  constructor
  · intro h
    have hAR := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mpr
      ⟨inferInstance, hY⟩
    have hANE : IsAbsoluteNeighborhoodExtensorForMetrizable Y := by
      intro X _ _ A hA g
      obtain ⟨f, hf⟩ := hAR.exists_extension hA g
      exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ, fun a ↦ DFunLike.congr_fun hf a⟩
    apply (normalNeighborhoodExtension_iff_separable_completelyMetrizable hANE).mp
    intro X _ _ _ A hA g
    obtain ⟨f, hf⟩ := h X A hA g
    exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ, fun a ↦ DFunLike.congr_fun hf a⟩
  · rintro ⟨hsep, hM⟩ X _ _ _ A hA g
    have hR := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mpr
      ⟨inferInstance, hY⟩
    exact exists_extension_of_metricAbsoluteRetract hR (Or.inr hsep) hA (Or.inl hM) g

/-- Michael, Theorem 3.2(d), neighborhood case. The neighborhood retraction
property for all normal Hausdorff spaces is equivalent to separability and
complete metrizability for a metric absolute neighborhood retract. -/
theorem normalNeighborhoodRetract_iff_separable_completelyMetrizable
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
      SeparableSpace Y ∧ IsCompletelyMetrizableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mp hY
  exact normalNeighborhoodRetract_iff_normalNeighborhoodExtension.trans
    (normalNeighborhoodExtension_iff_separable_completelyMetrizable he)

/-- Michael, Theorem 3.2(d), global case. The retraction property for all
normal Hausdorff spaces is equivalent to separability and complete
metrizability for a metric absolute retract. -/
theorem normalRetract_iff_separable_completelyMetrizable
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
      SeparableSpace Y ∧ IsCompletelyMetrizableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mp hY
  exact normalRetract_iff_normalExtension.trans (normalExtension_iff_separable_completelyMetrizable he)

end CompleteMetrizability

section SeparableRetractionTests

/-- The convex hull of a separable subspace of a real normed space is
separable. It is the countable union of the images of finite powers of
the subspace times the corresponding coefficient simplices. -/
private theorem separableSpace_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} [SeparableSpace S] : SeparableSpace (convexHull ℝ S) := by
  classical
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  let W (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let comb (n : ℕ) (p : W n × (Fin n → S)) : E := ∑ i, p.1.val i • (p.2 i).val
  have hcontinuous (n : ℕ) : Continuous (comb n) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  apply IsSeparable.separableSpace
  refine (IsSeparable.iUnion fun n ↦ isSeparable_range (hcontinuous n)).mono ?_
  intro x hx
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let eqv := Fintype.equivFin ι
  let w' (j : Fin (Fintype.card ι)) := w (eqv.symm j)
  have hw' : w' ∈ W (Fintype.card ι) :=
    ⟨fun j ↦ hw₀ _, (eqv.symm.sum_comp w).trans hw₁⟩
  let a (j : Fin (Fintype.card ι)) : S := ⟨z (eqv.symm j), hz _⟩
  refine mem_iUnion.mpr ⟨Fintype.card ι, ⟨(⟨w', hw'⟩, a), ?_⟩⟩
  exact (eqv.symm.sum_comp (fun i ↦ w i • z i)).trans hsum

/-- Michael, Proposition 2.3 (Hu), p. 791, global case. For a separable
metrizable target it suffices to test absolute retraction against separable
metrizable ambient spaces. PaperLib's Wojdysławski embedding supplies a
closed test embedding into a separable convex hull. -/
theorem isAbsoluteRetractForMetrizable_iff_forall_separable
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔
      ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
        (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j := by
  refine ⟨fun h X _ _ _ j hj ↦ h.2 X j hj, fun h ↦ ?_⟩
  have hne : Nonempty Y := by
    by_contra hY
    have : IsEmpty Y := not_nonempty_iff.mp hY
    let j : Y → ULift.{u} Unit := isEmptyElim
    have hj : IsClosedEmbedding j :=
      IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
        (fun y ↦ isEmptyElim y) fun s _ ↦ by
          rw [show j '' s = ∅ from eq_empty_of_forall_notMem fun _ ⟨y, _, _⟩ ↦ isEmptyElim y]
          exact isClosed_empty
    obtain ⟨r, _⟩ := h _ j hj
    exact hY ⟨r ⟨()⟩⟩
  obtain ⟨y₀⟩ := hne
  let : MetricSpace Y := metrizableSpaceMetric Y
  let C := convexHull ℝ (range (TauCeti.kuratowskiEmbedding y₀))
  let e (y : Y) : C :=
    ⟨TauCeti.kuratowskiEmbedding y₀ y, subset_convexHull ℝ _ (mem_range_self y)⟩
  have he := isClosedEmbedding_kuratowskiEmbedding_convexHull y₀
  have : SeparableSpace (range (TauCeti.kuratowskiEmbedding y₀)) :=
    (isSeparable_range (TauCeti.isometry_kuratowskiEmbedding y₀).continuous).separableSpace
  have : SeparableSpace C := separableSpace_convexHull
  obtain ⟨r, hr⟩ := h C e he
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor
    (fun X _ _ A hA g ↦ ?_)
  obtain ⟨G, hG, _⟩ := dugundji_extension_of_convex hA ⟨(e y₀).val, (e y₀).property⟩ (convex_convexHull ℝ _)
    ((⟨e, he.continuous⟩ : C(Y, C)).comp g)
  exact ⟨r.comp G, ContinuousMap.ext fun a ↦
    (congrArg r (DFunLike.congr_fun hG a)).trans (hr (g a))⟩

/-- Michael, Proposition 2.3 (Hu), p. 791, neighborhood case. For a separable
metrizable target it suffices to test absolute neighborhood retraction
against separable metrizable ambient spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_separable
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y ↔
      ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
        (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y := by
  refine ⟨fun h X _ _ _ j hj ↦ h.2 hj, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty Y with hE | hne
  · exact isAbsoluteNeighborhoodRetractForMetrizable_of_isEmpty Y
  obtain ⟨y₀⟩ := hne
  let : MetricSpace Y := metrizableSpaceMetric Y
  let C := convexHull ℝ (range (TauCeti.kuratowskiEmbedding y₀))
  let e (y : Y) : C :=
    ⟨TauCeti.kuratowskiEmbedding y₀ y, subset_convexHull ℝ _ (mem_range_self y)⟩
  have he := isClosedEmbedding_kuratowskiEmbedding_convexHull y₀
  have : SeparableSpace (range (TauCeti.kuratowskiEmbedding y₀)) :=
    (isSeparable_range (TauCeti.isometry_kuratowskiEmbedding y₀).continuous).separableSpace
  have : SeparableSpace C := separableSpace_convexHull
  obtain ⟨V, hVo, heV, r, hr⟩ := h C e he
  refine (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mpr
    ⟨inferInstance, fun X _ _ A hA g ↦ ?_⟩
  obtain ⟨G, hG, _⟩ := dugundji_extension_of_convex hA ⟨(e y₀).val, (e y₀).property⟩ (convex_convexHull ℝ _)
    ((⟨e, he.continuous⟩ : C(Y, C)).comp g)
  have heq (a : A) : G a = e (g a) := DFunLike.congr_fun hG a
  have hAU : A ⊆ G ⁻¹' V := by
    intro x hx
    exact mem_preimage.mpr (heq ⟨x, hx⟩ ▸ heV (mem_range_self (g ⟨x, hx⟩)))
  refine ⟨G ⁻¹' V, hVo.preimage G.continuous, hAU, r.comp (G.restrictPreimage V), fun a ↦ ?_⟩
  have ha : G.restrictPreimage V ⟨a.val, hAU a.property⟩ =
      ⟨e (g a), heV (mem_range_self (g a))⟩ := Subtype.ext (heq a)
  exact (congrArg r ha).trans (hr (g a))

end SeparableRetractionTests

section PerfectNormality

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}

/-- Michael, Theorem 3.1(a), p. 793, in the global extension case.
The proof applies to any closed Gδ prescription on a paracompact
Hausdorff domain. -/
theorem exists_extension_of_metricAbsoluteRetract_of_closed_isGdelta
    [T2Space X] [ParacompactSpace X] (hY : IsAbsoluteRetractForMetrizable Y)
    (hA : IsClosed A) (hG : IsGδ A) (g : C(A, Y)) :
    ∃ f : C(X, Y), f.restrict A = g :=
  exists_extension_of_metricAbsoluteRetract hY
    (Or.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hA
    (Or.inr (exists_zeroSet_of_isClosed_isGδ hA hG)) g

/-- Michael, Theorem 3.1(a), p. 793, in the neighborhood extension case.
A closed Gδ prescription suffices on a paracompact Hausdorff domain. -/
theorem exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract_of_closed_isGdelta
    [T2Space X] [ParacompactSpace X] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y)
    (hA : IsClosed A) (hG : IsGδ A) (g : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
      ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a :=
  exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract hY
    (Or.inl (collectionwiseNormalSpace_of_paracompactHausdorff X)) hA
    (Or.inr (exists_zeroSet_of_isClosed_isGδ hA hG)) g

/-- Michael, Theorem 3.2(a), p. 793. A metrizable absolute retract
embedded as a closed Gδ in a paracompact Hausdorff space is a retract. -/
theorem exists_retraction_of_metricAbsoluteRetract_of_closed_isGdelta
    [T2Space X] [ParacompactSpace X] (hY : IsAbsoluteRetractForMetrizable Y)
    {j : Y → X} (hj : IsClosedEmbedding j) (hG : IsGδ (range j)) :
    ∃ r : C(X, Y), Function.LeftInverse r j := by
  let e := hj.isEmbedding.toHomeomorph
  let g : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨r, hr⟩ :=
    exists_extension_of_metricAbsoluteRetract_of_closed_isGdelta hY hj.isClosed_range hG g
  exact ⟨r, fun y ↦ (DFunLike.congr_fun hr (e y)).trans (e.symm_apply_apply y)⟩

/-- Michael, Theorem 3.2(a), p. 793, in the neighborhood retraction case. -/
theorem exists_neighborhood_retraction_of_metricAbsoluteNeighborhoodRetract_of_closed_isGdelta
    [T2Space X] [ParacompactSpace X] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y)
    {j : Y → X} (hj : IsClosedEmbedding j) (hG : IsGδ (range j)) :
    ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
      ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y := by
  let e := hj.isEmbedding.toHomeomorph
  let g : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨U, hU, hJU, r, hr⟩ :=
    exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract_of_closed_isGdelta
      hY hj.isClosed_range hG g
  exact ⟨U, hU, hJU, r, fun y ↦ (hr (e y)).trans (e.symm_apply_apply y)⟩

/-- Michael, Theorem 3.1(c), p. 793. A metrizable absolute neighborhood
extensor for metrizable spaces is an absolute neighborhood extensor for
perfectly normal Hausdorff spaces if and only if it is separable. -/
theorem perfectlyNormalNeighborhoodExtension_iff_separable
    [MetrizableSpace Y] (hY : IsAbsoluteNeighborhoodExtensorForMetrizable Y) :
    (∀ (Z : Type u) [TopologicalSpace Z] [PerfectlyNormalSpace Z] [T2Space Z]
      (B : Set Z), IsClosed B → ∀ g : C(B, Y),
        ∃ (U : Set Z) (_ : IsOpen U) (hBU : B ⊆ U) (f : C(U, Y)),
          ∀ b : B, f ⟨b.val, hBU b.property⟩ = g b) ↔ SeparableSpace Y := by
  constructor
  · intro h
    exact separableSpace_of_countable_disjoint_open (fun _ hVo ↦
      countable_disjoint_open_of_perfectlyNormal_neighborhood_extension h hVo)
  · intro hsep Z _ _ _ B hB g
    have hR := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mpr
      ⟨inferInstance, hY⟩
    exact exists_neighborhood_extension_of_metricAbsoluteNeighborhoodRetract hR
      (Or.inr hsep) hB (Or.inr (exists_zeroSet_of_isClosed_isGδ hB hB.isGδ)) g

/-- Michael, Theorem 3.1(c), p. 793. A metrizable absolute extensor for
metrizable spaces is an absolute extensor for perfectly normal Hausdorff
spaces if and only if it is separable. -/
theorem perfectlyNormalExtension_iff_separable
    [MetrizableSpace Y] (hY : IsAbsoluteExtensorForMetrizable Y) :
    (∀ (Z : Type u) [TopologicalSpace Z] [PerfectlyNormalSpace Z] [T2Space Z]
      (B : Set Z), IsClosed B → ∀ g : C(B, Y), ∃ f : C(Z, Y), f.restrict B = g) ↔
      SeparableSpace Y := by
  constructor
  · intro h
    exact separableSpace_of_countable_disjoint_open (fun _ hVo ↦
      countable_disjoint_open_of_perfectlyNormal_neighborhood_extension
        (fun Z _ _ _ B hB g ↦ by
          obtain ⟨f, hf⟩ := h Z B hB g
          exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ,
            fun b ↦ DFunLike.congr_fun hf b⟩) hVo)
  · intro hsep Z _ _ _ B hB g
    have hR := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mpr
      ⟨inferInstance, hY⟩
    exact exists_extension_of_metricAbsoluteRetract hR
      (Or.inr hsep) hB (Or.inr (exists_zeroSet_of_isClosed_isGδ hB hB.isGδ)) g

/-- Michael, Theorem 3.2(c), p. 793. A metrizable absolute neighborhood
retract for metrizable spaces is an absolute neighborhood retract for
perfectly normal Hausdorff spaces if and only if it is separable. -/
theorem perfectlyNormalNeighborhoodRetract_iff_separable
    (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    (∀ (Z : Type u) [TopologicalSpace Z] [PerfectlyNormalSpace Z] [T2Space Z]
      (j : Y → Z), IsClosedEmbedding j →
        ∃ (U : Set Z) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔ SeparableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor Y).mp hY
  exact perfectlyNormalNeighborhoodRetract_iff_perfectlyNormalNeighborhoodExtension.trans
    (perfectlyNormalNeighborhoodExtension_iff_separable he)

/-- Michael, Theorem 3.2(c), p. 793. A metrizable absolute retract for
metrizable spaces is an absolute retract for perfectly normal Hausdorff
spaces if and only if it is separable. -/
theorem perfectlyNormalRetract_iff_separable (hY : IsAbsoluteRetractForMetrizable Y) :
    (∀ (Z : Type u) [TopologicalSpace Z] [PerfectlyNormalSpace Z] [T2Space Z]
      (j : Y → Z), IsClosedEmbedding j → ∃ r : C(Z, Y), Function.LeftInverse r j) ↔
      SeparableSpace Y := by
  obtain ⟨hm, he⟩ := (isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mp hY
  exact perfectlyNormalRetract_iff_perfectlyNormalExtension.trans (perfectlyNormalExtension_iff_separable he)

end PerfectNormality

/-- If maps from closed subsets into a nontrivial Hausdorff target extend
to open neighborhoods, the domain is normal. It suffices to extend a map
which is constant on each of two disjoint closed subsets. -/
theorem normalSpace_of_neighborhood_extension {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nontrivial Y]
    (extend : ∀ (A : Set X), IsClosed A → ∀ g : C(A, Y),
      ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
        ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) :
    NormalSpace X := by
  classical
  constructor
  intro S T hS hT hST
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  obtain ⟨V, W, hV, hW, hyV, hzW, hVW⟩ := t2_separation hyz
  let k (x : X) := if x ∈ S then y else z
  have hks : EqOn k (fun _ ↦ y) S := fun _ hx ↦ ite_eq_left hx
  have hkt : EqOn k (fun _ ↦ z) T :=
    fun _ hx ↦ ite_eq_right (fun hs ↦ Set.disjoint_left.mp hST hs hx)
  have hk : ContinuousOn k (S ∪ T) :=
    (continuousOn_const.congr hks).union_of_isClosed (continuousOn_const.congr hkt) hS hT
  let g : C((S ∪ T : Set X), Y) := ⟨_, hk.domRestrict⟩
  obtain ⟨U, hU, hAU, f, hf⟩ := extend (S ∪ T) (hS.union hT) g
  let V' := Subtype.val '' (f ⁻¹' V)
  let W' := Subtype.val '' (f ⁻¹' W)
  refine ⟨V', W', hU.isOpenMap_subtype_val _ (hV.preimage f.continuous),
    hU.isOpenMap_subtype_val _ (hW.preimage f.continuous), ?_, ?_,
    (Set.disjoint_image_iff Subtype.val_injective).mpr (hVW.preimage f)⟩
  · intro x hx
    have hxa : x ∈ S ∪ T := Or.inl hx
    refine ⟨⟨x, hAU hxa⟩, ?_, rfl⟩
    change f ⟨x, hAU hxa⟩ ∈ V
    rw [hf ⟨x, hxa⟩]
    change k x ∈ V
    rw [hks hx]
    exact hyV
  · intro x hx
    have hxa : x ∈ S ∪ T := Or.inr hx
    refine ⟨⟨x, hAU hxa⟩, ?_, rfl⟩
    change f ⟨x, hAU hxa⟩ ∈ W
    rw [hf ⟨x, hxa⟩]
    change k x ∈ W
    rw [hkt hx]
    exact hzW

/-- Michael, Theorem 3.1(e), p. 793, for neighborhood extensors.
The characterization holds for every Hausdorff target. -/
theorem completelyRegularHausdorffNeighborhoodExtension_iff_subsingleton
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [T35Space X] (A : Set X), IsClosed A →
      ∀ g : C(A, Y), ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
        ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) ↔ Subsingleton Y := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial Y with hY | hY
    · exact hY
    let X := ULift.{u} (SorgenfreyLine × SorgenfreyLine)
    let e : X ≃ₜ (SorgenfreyLine × SorgenfreyLine) := Homeomorph.ulift
    let : T35Space X := e.isEmbedding.t35Space
    let : NormalSpace X := normalSpace_of_neighborhood_extension (h X)
    exact (SorgenfreyLine.not_normalSpace_prod e.normalSpace).elim
  · intro hY X _ _ A _ g
    rcases isEmpty_or_nonempty Y with hE | hNE
    · have hA : A ⊆ ∅ := fun x hx ↦ (hE.false (g ⟨x, hx⟩)).elim
      let f : C((∅ : Set X), Y) := ⟨fun a ↦ a.property.elim, continuous_of_discreteTopology⟩
      exact ⟨∅, isOpen_empty, hA, f, fun a ↦ (hE.false (g a)).elim⟩
    · obtain ⟨y⟩ := hNE
      exact ⟨univ, isOpen_univ, subset_univ _, ContinuousMap.const _ y,
        fun _ ↦ Subsingleton.elim _ _⟩

/-- Michael, Theorem 3.1(e), p. 793, for global extensors.
A nonempty Hausdorff target is an extensor for all completely regular
Hausdorff domains exactly when it has a single point. -/
theorem completelyRegularHausdorffExtension_iff_subsingleton
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] :
    (∀ (X : Type u) [TopologicalSpace X] [T35Space X] (A : Set X), IsClosed A →
      ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) ↔ Subsingleton Y := by
  constructor
  · intro h
    apply completelyRegularHausdorffNeighborhoodExtension_iff_subsingleton.mp
    intro X _ _ A hA g
    obtain ⟨f, hf⟩ := h X A hA g
    exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ, fun a ↦ DFunLike.congr_fun hf a⟩
  · intro hY X _ _ A _ g
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨ContinuousMap.const X y, ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The parabola with the abscissa given by the canonical map to the real line. -/
def bingHannerParabola (A : Set ℝ) : C(BingHanner ℝ A, ℝ × ℝ) :=
  ⟨fun x ↦ (x.val, x.val ^ 2), continuous_val_bingHanner.prodMk
    (continuous_val_bingHanner.pow 2)⟩

/-- The parabola prescription on the closed core of a Bing–Hanner
modification extends inside the ordinary convex hull of its range if
and only if the nonempty core is a Gδ in the original real line.

At a missing abscissa the tangent line gives a strict affine half-space
containing the entire prescribed image. The original parabola point at
that abscissa is excluded from its convex hull. Thus the coincidence set
of any convex-hull-preserving extension with the original parabola map is
exactly the core. The sufficiency is the closed-Gδ case of the metric
factorization in Michael's Lemma 4.3, pp. 795–796. -/
theorem isGDelta_iff_bingHanner_parabola_extension (A : Set ℝ) (hne : A.Nonempty) :
    let B : Set (BingHanner ℝ A) := BingHanner.val ⁻¹' A
    let g := (bingHannerParabola A).restrict B
    IsGδ A ↔ ∃ f : C(BingHanner ℝ A, ℝ × ℝ),
      f.restrict B = g ∧ range f ⊆ convexHull ℝ (range g) := by
  let B : Set (BingHanner ℝ A) := BingHanner.val ⁻¹' A
  let g := (bingHannerParabola A).restrict B
  constructor
  · intro hG
    have hB : IsClosed B := isClosed_preimage_bingHanner
    have hBne : B.Nonempty := hne.preimage BingHanner.val_surjective
    have hg : IsGδ B := isGδ_bingHanner_core_iff.mpr hG
    exact exists_extension_range_subset_convexHull_of_metrizable_range hB hBne g
      (Or.inl inferInstance)
      (Or.inr (exists_zeroSet_of_isClosed_isGδ hB hg))
  · rintro ⟨f, hf, hfHull⟩
    have hEq : B = {x | f x = bingHannerParabola A x} := by
      ext x
      constructor
      · intro hx
        exact DFunLike.congr_fun hf ⟨x, hx⟩
      · intro hx
        by_contra hxB
        let ℓ : (ℝ × ℝ) →ₗ[ℝ] ℝ := (2 * x.val) • LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
        have hℓ : range g ⊆ ℓ ⁻¹' Iio (x.val ^ 2) := by
          rintro _ ⟨y, rfl⟩
          have hne' : y.val.val ≠ x.val := by
            intro he
            apply hxB
            change x.val ∈ A
            rw [← he]
            exact y.property
          change 2 * x.val * y.val.val - y.val.val ^ 2 < x.val ^ 2
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne')]
        have hHull := convexHull_min hℓ ((convex_Iio (x.val ^ 2)).linear_preimage ℓ)
          (hfHull (mem_range_self x))
        rw [show f x = bingHannerParabola A x from hx] at hHull
        change 2 * x.val * x.val - x.val ^ 2 < x.val ^ 2 at hHull
        linarith
    have hdiag : IsGδ ({x | f x = bingHannerParabola A x} : Set (BingHanner ℝ A)) :=
      (isClosed_eq continuous_fst continuous_snd : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) |
        p.1 = p.2}).isGδ.preimage (f.continuous.prodMk (bingHannerParabola A).continuous)
    apply isGδ_bingHanner_core_iff.mp
    change IsGδ B
    rwa [hEq]

/-- On the Michael line, the closed metrizable separable rational core has a
continuous real-plane prescription with no extension into the ordinary
convex hull of its range. This gives a counterexample to the paracompact
and normal cases of the remark after Theorem 7.1, pp. 804–805, without the
additional complete-subspace or closed-Gδ assumption in Lemma 4.3. -/
theorem exists_extension_into_closedConvexHull_not_convexHull_michaelLine :
    let A := range ((↑) : ℚ → ℝ)
    let X := BingHanner ℝ A
    let B : Set X := BingHanner.val ⁻¹' A
    ParacompactSpace X ∧ T2Space X ∧ IsClosed B ∧ MetrizableSpace B ∧ SeparableSpace B ∧
      ∃ g : C(B, ℝ × ℝ),
        (∃ f : C(X, ℝ × ℝ), f.restrict B = g ∧ range f ⊆ closure (convexHull ℝ (range g))) ∧
        ¬ ∃ f : C(X, ℝ × ℝ), f.restrict B = g ∧ range f ⊆ convexHull ℝ (range g) := by
  let A := range ((↑) : ℚ → ℝ)
  let B : Set (BingHanner ℝ A) := BingHanner.val ⁻¹' A
  let h := bingHannerCoreHomeomorph A
  have hB : MetrizableSpace B := h.isEmbedding.metrizableSpace
  have : Countable A := (countable_range _).to_subtype
  have : Countable B := h.injective.countable
  have hclosed : IsClosed B := isClosed_preimage_bingHanner
  have hAne : A.Nonempty := range_nonempty _
  let g := (bingHannerParabola A).restrict B
  refine ⟨inferInstance, inferInstance, hclosed, hB, inferInstance, g, ?_, ?_⟩
  · exact exists_extension_range_subset_closedConvexHull hclosed
      (hAne.preimage BingHanner.val_surjective) g
  · exact fun he ↦ not_gDeltaClosedSpace_michaelLine
      (gDeltaClosedSpace_bingHanner_iff.mpr
        ((isGDelta_iff_bingHanner_parabola_extension A hAne).mpr he))

end UWCommons.MichaelSelections
