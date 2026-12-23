module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import UWCommons.MichaelSelections.PointFiniteCover

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.Kuratowski
import UWCommons.MichaelSelections.SelectionApplications

/-!
# Continuous pseudometric extension and collectionwise normality

Michael's *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, §3 and footnote 3, <https://doi.org/10.2307/1969615>, gives the
closed-subset extension characterization of collectionwise normality
using Banach-valued maps. Here a topological space is collectionwise
normal if and only if every continuous pseudometric on each closed
subset extends to a continuous pseudometric on the entire space.
R. Arens, *Extensions of functions in fully normal spaces*, Pacific J.
Math. **2** (1952), 11–23, Theorem 3.5, p. 18,
<https://doi.org/10.2140/pjm.1952.2.11>, gives the forward implication
for fully normal spaces.
Every prescribed finite upper bound on the pseudometric can be retained.
For the converse, it suffices to extend pseudometrics taking only
the two values zero and one on the union of a discrete closed family.

For extension, the Fréchet–Kuratowski embedding realizes the prescribed
pseudometric as a distance in a Banach space. Apply the closed convex
range form of Banach-valued extension and pull back the distance.
The diameter of the closed convex hull equals the diameter of the
prescribed range. The proof makes no compatibility assumption on
the prescribed pseudometric. On a normal source, the same construction
works for pseudometrics with separable metric quotient.

PaperLib's `ContinuousPseudometric` provides the type of continuous
pseudometrics and its restriction map. Its compatible metric extension
theorems deal with a metrizable ambient space and preserve compatibility.
-/

public section

open Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal

namespace UWCommons.MichaelSelections

open PaperLib.TopologicalSpace (ContinuousPseudometric)

section Extension

universe u

variable {X : Type u} [TopologicalSpace X] {A : Set X}

private def distancePullback {Y : Type*} [PseudoMetricSpace Y] (f : C(X, Y)) :
    ContinuousPseudometric X where
  dist x y := dist (f x) (f y)
  dist_self x := dist_self (f x)
  dist_comm x y := dist_comm (f x) (f y)
  dist_triangle x y z := dist_triangle (f x) (f y) (f z)
  continuous_dist := continuous_dist.comp (f.continuous.prodMap f.continuous)

private noncomputable abbrev PseudometricCoordinateSpace {Y : Type*} [TopologicalSpace Y]
    (d : ContinuousPseudometric Y) :=
  @BoundedContinuousFunction Y ℝ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Real.pseudoMetricSpace

private noncomputable def pseudometricCoordinates {Y : Type*} [TopologicalSpace Y]
    (d : ContinuousPseudometric Y) (o : Y) : C(Y, PseudometricCoordinateSpace d) := by
  let m := d.toPseudoMetricSpace
  let e := @TauCeti.kuratowskiEmbedding Y m o
  have he (a b : Y) : dist (e a) (e b) = d a b := by
    let : PseudoMetricSpace Y := m
    exact (TauCeti.isometry_kuratowskiEmbedding o).dist_eq a b
  refine ⟨e, continuous_iff_continuousAt.mpr fun a ↦ ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : Continuous (fun b : Y ↦ d b a) :=
    d.continuous_dist.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen {b : Y | d b a < ε} := isOpen_Iio.preimage hd
  filter_upwards [hopen.mem_nhds (show d a a < ε by rw [d.dist_self]; exact hε)] with b hb
  rwa [he]

private theorem pseudometricCoordinates_dist {Y : Type*} [TopologicalSpace Y]
    (d : ContinuousPseudometric Y) (o a b : Y) :
    dist (pseudometricCoordinates d o a) (pseudometricCoordinates d o b) = d a b := by
  let : PseudoMetricSpace Y := d.toPseudoMetricSpace
  exact (TauCeti.isometry_kuratowskiEmbedding o).dist_eq a b

/-- A continuous pseudometric is realized by the distances of a continuous
map to a metric space. The map identifies precisely the points at distance zero. -/
theorem exists_metric_realization_of_continuousPseudometric (d : ContinuousPseudometric X) :
    ∃ (M : Type u) (_ : MetricSpace M) (p : C(X, M)), ∀ a b : X, dist (p a) (p b) = d a b := by
  by_cases h : Nonempty X
  · obtain ⟨o⟩ := h
    exact ⟨PseudometricCoordinateSpace d, inferInstance, pseudometricCoordinates d o,
      pseudometricCoordinates_dist d o⟩
  · exact ⟨PseudometricCoordinateSpace d, inferInstance, ContinuousMap.const X 0,
      fun a _ ↦ (h ⟨a⟩).elim⟩

private theorem exists_pseudometricCoordinates_extension_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) (hA : IsClosed A) (d : ContinuousPseudometric A)
    (o : A) :
    ∃ f : C(X, PseudometricCoordinateSpace d),
      f.restrict A = pseudometricCoordinates d o ∧
      range f ⊆ closure (convexHull ℝ (range (pseudometricCoordinates d o))) := by
  let g := pseudometricCoordinates d o
  let K := closure (convexHull ℝ (range g))
  have hK (a : A) : g a ∈ K := subset_closure (subset_convexHull ℝ _ (mem_range_self a))
  let gK : C(A, K) := ⟨fun a ↦ ⟨g a, hK a⟩, g.continuous.subtype_mk _⟩
  obtain ⟨F, hF⟩ := exists_extension_to_closedConvex_of_collectionwiseNormal hX
    isClosed_closure ⟨g o, hK o⟩ (convex_convexHull ℝ _).closure hA gK
  let i : C(K, PseudometricCoordinateSpace d) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨i.comp F, ContinuousMap.ext fun a ↦ ?_, fun _ ⟨x, hx⟩ ↦ hx ▸ (F x).property⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hF a)

private theorem exists_pseudometricCoordinates_extension_of_countable_dense [NormalSpace X]
    (hA : IsClosed A) (d : ContinuousPseudometric A)
    (hsep : ∃ s : Set A, s.Countable ∧ ∀ a : A, ∀ ε > 0, ∃ b ∈ s, d a b < ε)
    (o : A) :
    ∃ f : C(X, PseudometricCoordinateSpace d),
      f.restrict A = pseudometricCoordinates d o ∧
      range f ⊆ closure (convexHull ℝ (range (pseudometricCoordinates d o))) := by
  obtain ⟨s, hs, hdense⟩ := hsep
  let g := pseudometricCoordinates d o
  have hg : IsSeparable (range g) := by
    refine ⟨g '' s, hs.image g, ?_⟩
    rintro _ ⟨a, rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b, hb, hab⟩ := hdense a ε hε
    exact ⟨g b, mem_image_of_mem g hb, by rwa [pseudometricCoordinates_dist]⟩
  exact exists_extension_range_subset_closedConvexHull_of_isSeparable hA ⟨o.val, o.property⟩ g hg

private theorem exists_dist_eq_on_of_coordinates (d : ContinuousPseudometric A)
    (hext : ∀ o : A, ∃ f : C(X, PseudometricCoordinateSpace d),
      f.restrict A = pseudometricCoordinates d o ∧
      range f ⊆ closure (convexHull ℝ (range (pseudometricCoordinates d o)))) :
    ∃ (M : Type u) (_ : MetricSpace M) (p : C(X, M)), ∀ a b : A, dist (p a) (p b) = d a b := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨PseudometricCoordinateSpace d, inferInstance, ContinuousMap.const X 0, fun a _ ↦ ?_⟩
    simpa [hA] using a.property
  obtain ⟨f, hf, _⟩ := hext ⟨hA.some, hA.some_mem⟩
  refine ⟨PseudometricCoordinateSpace d, inferInstance, f, fun a b ↦ ?_⟩
  change dist (f.restrict A a) (f.restrict A b) = _
  rw [hf, pseudometricCoordinates_dist]

/-- A continuous pseudometric on a closed subset of a collectionwise normal space
is realized by a continuous map from the whole space into a metric space. -/
theorem exists_dist_eq_on_of_collectionwiseNormal (hX : CollectionwiseNormalSpace X)
    (hA : IsClosed A) (d : ContinuousPseudometric A) :
    ∃ (M : Type u) (_ : MetricSpace M) (p : C(X, M)), ∀ a b : A, dist (p a) (p b) = d a b :=
  exists_dist_eq_on_of_coordinates d (exists_pseudometricCoordinates_extension_of_collectionwiseNormal hX hA d)

/-- For a continuous pseudometric with a countable dense family, normality suffices
for realization by a continuous map into a metric space. -/
theorem exists_dist_eq_on_of_countable_dense [NormalSpace X] (hA : IsClosed A)
    (d : ContinuousPseudometric A)
    (hsep : ∃ s : Set A, s.Countable ∧ ∀ a : A, ∀ ε > 0, ∃ b ∈ s, d a b < ε) :
    ∃ (M : Type u) (_ : MetricSpace M) (p : C(X, M)), ∀ a b : A, dist (p a) (p b) = d a b :=
  exists_dist_eq_on_of_coordinates d (exists_pseudometricCoordinates_extension_of_countable_dense hA d hsep)

private theorem exists_continuousPseudometric_extension_of_coordinates
    (d : ContinuousPseudometric A)
    (hext : ∀ o : A, ∃ f : C(X, PseudometricCoordinateSpace d),
      f.restrict A = pseudometricCoordinates d o ∧
      range f ⊆ closure (convexHull ℝ (range (pseudometricCoordinates d o)))) :
    ∃ D : ContinuousPseudometric X, D.restrict A = d ∧
      ∀ {r : ℝ}, 0 ≤ r → (∀ a b : A, d a b ≤ r) → ∀ x y, D x y ≤ r := by
  rcases A.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · subst A
    let D := distancePullback (ContinuousMap.const X (0 : ℝ))
    refine ⟨D, ContinuousPseudometric.ext_iff'.mpr fun a _ ↦ a.property.elim, ?_⟩
    intro r hr _ x y
    change dist (0 : ℝ) 0 ≤ r
    rwa [dist_self]
  let o : A := ⟨x₀, hx₀⟩
  obtain ⟨f, hf, hfrange⟩ := hext o
  refine ⟨distancePullback f, ContinuousPseudometric.ext_iff'.mpr fun a b ↦ ?_, ?_⟩
  · change dist (f.restrict A a) (f.restrict A b) = d a b
    rw [hf, pseudometricCoordinates_dist]
  · intro r hr hd x y
    have hdiam : Metric.ediam (range (pseudometricCoordinates d o)) ≤ ENNReal.ofReal r := by
      apply Metric.ediam_le_iff.mpr
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [edist_dist, pseudometricCoordinates_dist]
      exact ENNReal.ofReal_le_ofReal (hd a b)
    have hbound : Metric.ediam (closure (convexHull ℝ (range (pseudometricCoordinates d o)))) ≤
        ENNReal.ofReal r := by
      simpa only [Metric.ediam_closure, convexHull_ediam] using hdiam
    have hxy := Metric.edist_le_ediam_of_mem (hfrange (mem_range_self x)) (hfrange (mem_range_self y))
    change dist (f x) (f y) ≤ r
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (edist_dist (f x) (f y) ▸ hxy.trans hbound)

/-- A continuous pseudometric on a closed subset of a collectionwise normal space
extends with every finite diameter bound preserved. -/
theorem exists_continuousPseudometric_extension_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) (hA : IsClosed A) (d : ContinuousPseudometric A) :
    ∃ D : ContinuousPseudometric X, D.restrict A = d ∧
      ∀ {r : ℝ}, 0 ≤ r → (∀ a b : A, d a b ≤ r) → ∀ x y, D x y ≤ r :=
  exists_continuousPseudometric_extension_of_coordinates d
    (exists_pseudometricCoordinates_extension_of_collectionwiseNormal hX hA d)

/-- Normality suffices for a continuous pseudometric having a countable dense family.
The extension retains every finite upper bound on the prescribed pseudometric. -/
theorem exists_continuousPseudometric_extension_of_countable_dense [NormalSpace X]
    (hA : IsClosed A) (d : ContinuousPseudometric A)
    (hsep : ∃ s : Set A, s.Countable ∧ ∀ a : A, ∀ ε > 0, ∃ b ∈ s, d a b < ε) :
    ∃ D : ContinuousPseudometric X, D.restrict A = d ∧
      ∀ {r : ℝ}, 0 ≤ r → (∀ a b : A, d a b ≤ r) → ∀ x y, D x y ≤ r :=
  exists_continuousPseudometric_extension_of_coordinates d
    (exists_pseudometricCoordinates_extension_of_countable_dense hA d hsep)

end Extension

section Characterization

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Extending the two-valued pseudometrics on closed subsets suffices to separate
every discrete closed family. The open expansion uses the half-unit neighborhoods
of the family members in an extended pseudometric. -/
theorem disjointOpenExpansions_of_binaryPseudometricExtensions (ι : Type v)
    (extend : ∀ (A : Set X), IsClosed A → ∀ d : ContinuousPseudometric A,
      (∀ a b : A, d a b = 0 ∨ d a b = 1) →
      ∃ D : ContinuousPseudometric X, D.restrict A = d) :
    HasDisjointOpenExpansions X ι := by
  classical
  intro K hK hKc
  let A := ⋃ i, K i
  have hA : IsClosed A := hK.locallyFinite.isClosed_iUnion hKc
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨g, hg⟩ := exists_continuous_on_discrete_family hK (id : ι → ι)
  let δ (i j : ι) : ℝ := if i = j then 0 else 1
  have hδ₀ (i j : ι) : 0 ≤ δ i j := by by_cases hij : i = j <;> simp [δ, hij]
  have hδsymm (i j : ι) : δ i j = δ j i := by simp [δ, eq_comm]
  have hδtriangle (i j k : ι) : δ i k ≤ δ i j + δ j k := by
    by_cases hik : i = k
    · rw [show δ i k = 0 by simp [δ, hik]]
      exact add_nonneg (hδ₀ i j) (hδ₀ j k)
    · by_cases hij : i = j
      · simp [hij, δ]
      · rw [show δ i k = 1 by simp [δ, hik], show δ i j = 1 by simp [δ, hij]]
        exact le_add_of_nonneg_right (hδ₀ j k)
  have hδc : Continuous (fun p : ι × ι ↦ δ p.1 p.2) := continuous_of_discreteTopology
  let d : ContinuousPseudometric A :=
    { dist := fun a b ↦ δ (g a) (g b)
      dist_self := fun a ↦ by simp [δ]
      dist_comm := fun a b ↦ hδsymm (g a) (g b)
      dist_triangle := fun a b c ↦ hδtriangle (g a) (g b) (g c)
      continuous_dist := hδc.comp (g.continuous.prodMap g.continuous) }
  have hd (a b : A) : d a b = 0 ∨ d a b = 1 := by
    change δ (g a) (g b) = 0 ∨ δ (g a) (g b) = 1
    by_cases hab : g a = g b <;> simp [δ, hab]
  obtain ⟨D, hD⟩ := extend A hA d hd
  let V (i : ι) : Set X := ⋃ a : K i, {x | D x a.val < 1 / 2}
  refine ⟨V, fun i ↦ isOpen_iUnion fun a ↦ ?_, fun i x hx ↦ ?_, fun i j hij ↦ ?_⟩
  · exact isOpen_Iio.preimage (D.continuous_dist.comp (continuous_id.prodMk continuous_const))
  · refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change D x x < 1 / 2
    rw [D.dist_self']
    norm_num
  · refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    have hai := mem_iUnion_of_mem i a.property
    have hbj := mem_iUnion_of_mem j b.property
    have hab : D a.val b.val = 1 := by
      change D.restrict A ⟨a.val, hai⟩ ⟨b.val, hbj⟩ = 1
      rw [hD]
      change δ (g ⟨a.val, hai⟩) (g ⟨b.val, hbj⟩) = 1
      rw [hg i _ a.property, hg j _ b.property]
      simp [δ, hij]
    have ha' : D x a.val < 1 / 2 := ha
    have hb' : D x b.val < 1 / 2 := hb
    have htriangle := D.dist_triangle a.val x b.val
    rw [hab, D.dist_comm a.val x] at htriangle
    linarith

/-- Continuous pseudometric extension from every closed subset is equivalent
to collectionwise normality. -/
theorem collectionwiseNormal_iff_continuousPseudometric_extensions :
    CollectionwiseNormalSpace X ↔
      ∀ (A : Set X), IsClosed A → ∀ d : ContinuousPseudometric A,
        ∃ D : ContinuousPseudometric X, D.restrict A = d := by
  constructor
  · intro hX A hA d
    obtain ⟨D, hD, _⟩ := exists_continuousPseudometric_extension_of_collectionwiseNormal hX hA d
    exact ⟨D, hD⟩
  · intro h
    exact ⟨fun {ι K} hKc hK ↦
      disjointOpenExpansions_of_binaryPseudometricExtensions ι (fun A hA d _ ↦ h A hA d) K hK hKc⟩

end Characterization

end UWCommons.MichaelSelections
