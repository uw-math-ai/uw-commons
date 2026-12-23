module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import PaperLib.Dynamics.Topological.SetValued.Defs
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Linear extension in the compact-open topology

Dugundji's *An extension of Tietze's theorem*, Pacific J. Math. **1** (1951),
353–367, Theorem 4.1, <https://doi.org/10.2140/pjm.1951.1.353>, extends
each continuous map from a closed subset of a metrizable space into a
nonempty convex subset of a real locally convex space. If the closed
subset is nonempty, the extension has range in the convex hull of the
original range. Michael relates the extension theorem to the convex
selection theorem in *Selection theorems for continuous functions*,
Proc. ICM 1954, vol. 2, pp. 241–242, Theorem 1, and proves a paracompact
Banach-valued extension in *Continuous Selections. I*, footnote 3,
<https://doi.org/10.2307/1969615>.

For a metrizable space X and a closed subset A, and any real locally
convex topological vector space E, restriction from C(X, E) to C(A, E)
has a continuous linear right inverse in the compact-open topology.
When A is nonempty, this operator takes each function to an extension
with range in the ordinary convex hull of its range. On any compact subset of X, all the
points of A having positive weight lie in a common compact subset of A.
This gives compact-open continuity. In the proof of Lemma 7.2, pp. 803–804,
Michael forms an upper hemicontinuous correspondence with finite values.
It assigns each point on the closed subset its singleton and each point
of the complement the sample points of all supports containing it. The
union of the values over a compact or finite set of test points is again
compact or finite, and works simultaneously for every prescription.

Arens's *Extensions of functions in fully normal spaces*, Pacific J. Math.
**2** (1952), 11–23, Lemma 2.1, pp. 12–14,
<https://doi.org/10.2140/pjm.1952.2.11>, supplies the localized weights that
Michael uses in Theorem 7.1. If A is a nonempty closed subset of a metric
space X, there is a locally finite continuous partition of unity on X ∖ A
whose terms have labels in A. Each term extends continuously by zero
across A. If the term with label b is positive at x, then for every a ∈ A,
`dist a b < 3 * dist a x` and `dist a x < dist a b + 2 * infDist x A`.
The construction below gives `dist x b < q * infDist x A` for any fixed
`q > 1`. Its finite convex combinations consistently extend continuous
functions into convex subsets of real locally convex spaces. They commute
with continuous affine maps as in Theorem 2.5, p. 14, and preserve convex
combinations as in Theorem 2.6, pp. 14–15. If a function is constant near
a point of A, its extension is constant near that point in X, as in
addendum 2.7, p. 15.

Michael's *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Theorem 7.1, pp. 802–804,
<https://doi.org/10.2140/pjm.1953.3.789>, states the full simultaneous
extension theorem. For a metrizable space X, a nonempty closed subset A,
and a real locally convex topological vector space E, one linear map
from C(A, E) to C(X, E) extends every function and takes values in the
ordinary convex hull of its range. This same map is a topological
embedding for pointwise convergence, compact-open convergence, and
uniform convergence on all continuous maps. Its inverse on the image
is restriction. The empty subset has the zero extension operator, and
the ordinary convex-hull bound is stated for nonempty subsets.

The remark after Theorem 7.1, pp. 804–805, uses a metric factorization
to transfer the operator to other ambient spaces. If the inclusion of
the prescribed subset factors through a closed embedding into a
metrizable space, precomposition on both ends gives the same conclusions
for all three topologies.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators BoundedContinuousFunction Uniformity UniformConvergence

namespace ContinuousMap

/-- The topology of pointwise convergence on continuous maps. -/
abbrev pointwiseTopology (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] :
    TopologicalSpace C(X, E) := TopologicalSpace.induced (fun f : C(X, E) ↦ (f : X → E)) inferInstance

/-- The uniformity of uniform convergence on continuous maps into a topological additive group. -/
abbrev uniformConvergenceSpace (X E : Type*) [TopologicalSpace X] [TopologicalSpace E]
    [AddCommGroup E] [IsTopologicalAddGroup E] : UniformSpace C(X, E) :=
  @UniformSpace.comap _ _ (fun f : C(X, E) ↦ UniformFun.ofFun f)
    (@UniformFun.uniformSpace X E (IsTopologicalAddGroup.rightUniformSpace E))

end ContinuousMap

namespace UWCommons.MichaelSelections

section MetricWeights

open Metric

variable {X : Type*} [MetricSpace X] {A : Set X}

/-- The weights and sample points in Arens's extension on the open complement.
The support estimate holds even on the topological support in that complement. -/
structure MetricExtensionWeights (A : Set X) (q : ℝ) where
  partition : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ))
  sample : (↥(Aᶜ)) → A
  dist_lt (i x : ↥(Aᶜ)) (hx : x ∈ tsupport (partition i)) :
    dist x.val (sample i).val < q * infDist x.val A
  support_away (i : ↥(Aᶜ)) :
    ∃ r > 0, ∀ x ∈ tsupport (partition i), r ≤ infDist x.val A

/-- Quantitative form of Arens, Lemma 2.1. Refine balls about points off the
closed set and label each by a point whose distance to its center is close
to the infimum. -/
theorem nonempty_metricExtensionWeights (hA : IsClosed A) (hne : A.Nonempty)
    {q : ℝ} (hq : 1 < q) : Nonempty (MetricExtensionWeights A q) := by
  let c : ℝ := (q + 1) / 2
  let δ : ℝ := (q - 1) / (2 * (q + 1))
  have hq₀ : 0 < q := by linarith
  have hc : 1 < c := by dsimp [c]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbalance : (q + 1) * δ + c = q := by
    dsimp [δ, c]
    field_simp; ring
  have hδ₁ : δ < 1 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hpos (i : ↥(Aᶜ)) : 0 < infDist i.val A :=
    (hA.notMem_iff_infDist_pos hne).mp i.property
  let U (i : ↥(Aᶜ)) := ball i (δ * infDist i.val A)
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun _ ↦ isOpen_ball) (fun i _ ↦ mem_iUnion.mpr ⟨i, mem_ball_self (mul_pos hδ (hpos i))⟩)
  have hsample (i : ↥(Aᶜ)) : ∃ a : A, dist i.val a.val < c * infDist i.val A := by
    obtain ⟨a, ha, hdist⟩ := (infDist_lt_iff hne).mp
      (lt_mul_of_one_lt_left (hpos i) hc)
    exact ⟨⟨a, ha⟩, hdist⟩
  choose a ha using hsample
  have hnear (i x : ↥(Aᶜ)) :
      infDist i.val A ≤ infDist x.val A + dist x.val i.val := by
    rw [dist_comm]
    exact infDist_le_infDist_add_dist
  refine ⟨⟨p, a, ?_, ?_⟩⟩
  · intro i x hx
    have hball : dist x.val i.val < δ * infDist i.val A := hp i hx
    have htriangle := dist_triangle x.val i.val (a i).val
    have hlocal : (q + 1) * dist x.val i.val < (q - c) * infDist i.val A := by
      calc
        _ < (q + 1) * (δ * infDist i.val A) :=
          mul_lt_mul_of_pos_left hball (by linarith)
        _ = _ := by rw [← mul_assoc, show (q + 1) * δ = q - c by linarith]
    nlinarith [ha i, mul_le_mul_of_nonneg_left (hnear i x) hq₀.le]
  · intro i
    refine ⟨(1 - δ) * infDist i.val A, mul_pos (sub_pos.mpr hδ₁) (hpos i), ?_⟩
    intro x hx
    have hball : dist x.val i.val < δ * infDist i.val A := hp i hx
    linarith [hnear i x]

namespace MetricExtensionWeights

variable {q : ℝ} (w : MetricExtensionWeights A q)

private theorem dist_sample_lt_of_mem_tsupport (hq : 0 ≤ q) {i x : ↥(Aᶜ)}
    (hx : x ∈ tsupport (w.partition i)) (a : A) :
    dist a.val (w.sample i).val < (q + 1) * dist a.val x.val ∧
      dist a.val x.val < dist a.val (w.sample i).val + q * infDist x.val A := by
  have h := w.dist_lt i x hx
  have ha := infDist_le_dist_of_mem (x := x.val) a.property
  rw [dist_comm x.val a.val] at ha
  constructor
  · calc
      _ ≤ dist a.val x.val + dist x.val (w.sample i).val := dist_triangle _ _ _
      _ < dist a.val x.val + q * dist a.val x.val :=
        add_lt_add_right (h.trans_le (mul_le_mul_of_nonneg_left ha hq)) _
      _ = _ := by ring
  · rw [dist_comm a.val x.val, dist_comm a.val (w.sample i).val]
    exact (dist_triangle x.val (w.sample i).val a.val).trans_lt (by linarith)

/-- Arens's two distance inequalities are the case `q = 2`. -/
theorem dist_sample_lt (hq : 0 ≤ q) {i x : ↥(Aᶜ)} (hx : w.partition i x ≠ 0) (a : A) :
    dist a.val (w.sample i).val < (q + 1) * dist a.val x.val ∧
      dist a.val x.val < dist a.val (w.sample i).val + q * infDist x.val A :=
  w.dist_sample_lt_of_mem_tsupport hq (subset_closure hx) a

/-- The finite set of possible source evaluations in Michael's Lemma 7.2. -/
noncomputable def sampleSet (x : X) : Set A := open Classical in
  if hx : x ∈ A then {⟨x, hx⟩}
  else w.sample '' {i | (⟨x, hx⟩ : ↥(Aᶜ)) ∈ tsupport (w.partition i)}

@[simp] theorem sampleSet_mem (a : A) : w.sampleSet a.val = {a} := by
  simp [sampleSet, a.property]

theorem sampleSet_notMem (x : ↥(Aᶜ)) :
    w.sampleSet x.val = w.sample '' {i | x ∈ tsupport (w.partition i)} := by
  simp [sampleSet, show x.val ∉ A from x.property]

theorem nonempty_sampleSet (x : X) : (w.sampleSet x).Nonempty := by
  by_cases hx : x ∈ A
  · rw [w.sampleSet_mem ⟨x, hx⟩]
    exact singleton_nonempty _
  · let b : ↥(Aᶜ) := ⟨x, hx⟩
    obtain ⟨i, hi⟩ := w.partition.exists_pos (mem_univ b)
    rw [w.sampleSet_notMem b]
    exact ⟨w.sample i, mem_image_of_mem w.sample (subset_closure hi.ne')⟩

theorem finite_sampleSet (x : X) : (w.sampleSet x).Finite := by
  by_cases hx : x ∈ A
  · rw [w.sampleSet_mem ⟨x, hx⟩]
    exact finite_singleton _
  · let b : ↥(Aᶜ) := ⟨x, hx⟩
    rw [w.sampleSet_notMem b]
    exact (w.partition.locallyFinite_tsupport.point_finite b).image _

/-- Michael's Lemma 7.2, pp. 803–804. The set of sample points is upper
hemicontinuous, including when the test point crosses the closed subset. -/
theorem upperHemicontinuous_sampleSet (hA : IsClosed A) (hq : 0 ≤ q) :
    UpperHemicontinuous w.sampleSet := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x U hU hxU
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    have ha : a ∈ U := hxU (w.sampleSet_mem a ▸ mem_singleton a)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
    have hq' : 0 < q + 1 := by linarith
    filter_upwards [ball_mem_nhds x (div_pos hr hq')] with y hy
    have hy' : (q + 1) * dist y x < r := by
      simpa only [mul_comm] using (lt_div_iff₀ hq').mp (mem_ball.mp hy)
    by_cases hya : y ∈ A
    · let b : A := ⟨y, hya⟩
      rw [w.sampleSet_mem b]
      exact singleton_subset_iff.mpr (hball
        ((le_mul_of_one_le_left dist_nonneg (by linarith)).trans_lt hy'))
    · let b : ↥(Aᶜ) := ⟨y, hya⟩
      rw [w.sampleSet_notMem b]
      rintro _ ⟨i, hi, rfl⟩
      apply hball
      change dist (w.sample i).val x < r
      rw [dist_comm (w.sample i).val x]
      rw [dist_comm y x] at hy'
      exact ((w.dist_sample_lt_of_mem_tsupport hq hi a).1).trans hy'
  · let b : ↥(Aᶜ) := ⟨x, hx⟩
    let D := ⋃ i : {i // w.sample i ∉ U}, tsupport (w.partition i.val)
    have hD : IsClosed D :=
      (w.partition.locallyFinite_tsupport.comp_injective Subtype.val_injective).isClosed_iUnion
        (fun _ ↦ isClosed_closure)
    have hb : b ∉ D := by
      intro hb
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact i.property (hxU (w.sampleSet_notMem b ▸ mem_image_of_mem w.sample hi))
    rw [← (hA.isOpen_compl.isOpenEmbedding_subtypeVal).map_nhds_eq b]
    change ∀ᶠ y : ↥(Aᶜ) in 𝓝 b, w.sampleSet y.val ⊆ U
    filter_upwards [hD.isOpen_compl.mem_nhds hb] with y hy
    rw [w.sampleSet_notMem y]
    rintro _ ⟨i, hi, rfl⟩
    by_contra h
    exact hy (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)

/-- The union of the finite sets of sample points over a compact set is compact. -/
theorem isCompact_image_sampleSet (hA : IsClosed A) (hq : 0 ≤ q)
    {K : Set X} (hK : IsCompact K) :
    IsCompact (⋃ x ∈ K, w.sampleSet x) :=
  SetValuedMap.isCompact_image_of_upperHemicontinuous
    (w.upperHemicontinuous_sampleSet hA hq) (fun x ↦ (w.finite_sampleSet x).isCompact) hK

/-- Each individual term of the partition extends by zero to the ambient
space. Local finiteness of the partition is taken on the complement. -/
theorem exists_continuous_weight (hA : IsClosed A) (i : ↥(Aᶜ)) :
    ∃ g : C(X, ℝ), (∀ x : A, g x.val = 0) ∧ ∀ x : ↥(Aᶜ), g x.val = w.partition i x := by
  classical
  let g (x : X) : ℝ := if hx : x ∈ A then 0 else w.partition i ⟨x, hx⟩
  have hg₀ (x : A) : g x.val = 0 := dite_eq_left x.property
  have hg (x : ↥(Aᶜ)) : g x.val = w.partition i x := dite_eq_right x.property
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩, hg₀, hg⟩
  by_cases hx : x ∈ A
  · obtain ⟨r, hr, haway⟩ := w.support_away i
    have hzero : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      by_cases hyA : y ∈ A
      · exact hg₀ ⟨y, hyA⟩
      · rw [hg ⟨y, hyA⟩]
        by_contra hne
        exact ((haway ⟨y, hyA⟩ (subset_closure hne)).trans
          (infDist_le_dist_of_mem hx)).not_gt hy
    rw [ContinuousAt, hg₀ ⟨x, hx⟩]
    exact tendsto_const_nhds.congr' hzero.symm
  · apply ContinuousOn.continuousAt _ (hA.isOpen_compl.mem_nhds hx)
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((w.partition i).continuous.congr fun y ↦ (hg y).symm)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The barycenter on the complement and direct evaluation on the closed set. -/
noncomputable def extendFun (f : C(A, E)) (x : X) : E := open Classical in
  if hx : x ∈ A then f ⟨x, hx⟩ else ∑ᶠ i, w.partition i ⟨x, hx⟩ • f (w.sample i)

@[simp] theorem extendFun_mem (f : C(A, E)) (x : A) : w.extendFun f x.val = f x := by
  simp [extendFun, x.property]

theorem extendFun_notMem (f : C(A, E)) (x : ↥(Aᶜ)) :
    w.extendFun f x.val = ∑ᶠ i, w.partition i x • f (w.sample i) := by
  simp [extendFun, show x.val ∉ A from x.property]

theorem extendFun_eq_sum_finsupport (f : C(A, E)) (x : ↥(Aᶜ)) :
    w.extendFun f x.val =
      ∑ i ∈ w.partition.finsupport x, w.partition i x • f (w.sample i) :=
  (w.extendFun_notMem f x).trans
    (w.partition.sum_finsupport_smul_eq_finsum (fun i _ ↦ f (w.sample i))).symm

private theorem extendFun_mem_of_sample {S : Set E} (hS : Convex ℝ S) (f : C(A, E))
    (x : ↥(Aᶜ)) (h : ∀ i, w.partition i x ≠ 0 → f (w.sample i) ∈ S) :
    w.extendFun f x.val ∈ S := by
  rw [w.extendFun_notMem]
  exact w.partition.finsum_smul_mem_convex (g := fun i _ ↦ f (w.sample i))
    (mem_univ x) h hS

/-- Each extension value belongs to the convex hull of the evaluations on
the finite set of sample points at that point. -/
theorem extendFun_mem_convexHull_sampleSet (f : C(A, E)) (x : X) :
    w.extendFun f x ∈ convexHull ℝ (f '' w.sampleSet x) := by
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    rw [w.extendFun_mem f a, w.sampleSet_mem a]
    exact subset_convexHull ℝ _ (mem_image_of_mem f (mem_singleton a))
  · let b : ↥(Aᶜ) := ⟨x, hx⟩
    apply w.extendFun_mem_of_sample (convex_convexHull ℝ _) f b
    intro i hi
    rw [w.sampleSet_notMem b]
    exact subset_convexHull ℝ _ (mem_image_of_mem f
      (mem_image_of_mem w.sample (subset_closure hi)))

/-- The same weights preserve a convex relation between two prescriptions.
The relation can be the graph of an affine map on a convex subset. -/
theorem extendFun_pair_mem {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {R : Set (E × F)} (hR : Convex ℝ R)
    (f : C(A, E)) (g : C(A, F)) (h : ∀ a, (f a, g a) ∈ R) (x : X) :
    (w.extendFun f x, w.extendFun g x) ∈ R := by
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    change (w.extendFun f a.val, w.extendFun g a.val) ∈ R
    simpa only [w.extendFun_mem] using h a
  · let y : ↥(Aᶜ) := ⟨x, hx⟩
    have hy := w.extendFun_mem_of_sample hR (f.prodMk g) y (fun i _ ↦ h (w.sample i))
    have heq : w.extendFun (f.prodMk g) y.val =
        (w.extendFun f y.val, w.extendFun g y.val) := by
      rw [w.extendFun_eq_sum_finsupport, w.extendFun_eq_sum_finsupport,
        w.extendFun_eq_sum_finsupport]
      apply Prod.ext
      · rw [Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum]
        rfl
    exact heq ▸ hy

/-- Arens, Theorem 2.5. An affine map on a convex subset is expressed by
convexity of its graph. Continuous data related by that map extend
consistently, even when the affine map is defined only on the subset. -/
theorem extendFun_commutes_affineOn {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {D : Set E} (m : D → F)
    (hm : Convex ℝ (range fun d : D ↦ (d.val, m d)))
    (f : C(A, D)) (g : C(A, F)) (h : ∀ a, m (f a) = g a) (x : X) :
    ∃ d : D, w.extendFun ((⟨Subtype.val, continuous_subtype_val⟩ : C(D, E)).comp f) x = d.val ∧
      w.extendFun g x = m d := by
  let f₀ := (⟨Subtype.val, continuous_subtype_val⟩ : C(D, E)).comp f
  obtain ⟨d, hd⟩ := w.extendFun_pair_mem hm f₀ g (fun a ↦ ⟨f a, Prod.ext rfl (h a)⟩) x
  exact ⟨d, (congrArg Prod.fst hd).symm, (congrArg Prod.snd hd).symm⟩

/-- Local range control near the closed subset. The convex hull uses only
source points within `(q+1) * dist a x` of `a` when `x` is off the subset. -/
theorem extendFun_mem_convexHull_ball (hq : 0 ≤ q) (f : C(A, E))
    (a : A) (x : ↥(Aᶜ)) :
    w.extendFun f x.val ∈ convexHull ℝ (f '' ball a ((q + 1) * dist a.val x.val)) := by
  apply w.extendFun_mem_of_sample (convex_convexHull ℝ _) f x
  intro i hi
  apply subset_convexHull ℝ _ (mem_image_of_mem f ?_)
  change dist (w.sample i).val a.val < _
  rw [dist_comm]
  exact (w.dist_sample_lt hq hi a).1

private theorem eventually_extendFun_mem (hq : 0 ≤ q) (f : C(A, E))
    (a : A) {V : Set E} (hVc : Convex ℝ V) (h : ∀ᶠ y in 𝓝 a, f y ∈ V) :
    ∀ᶠ y in 𝓝 a.val, w.extendFun f y ∈ V := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  have hq' : 0 < q + 1 := by linarith
  filter_upwards [ball_mem_nhds a.val (div_pos hr hq')] with y hy
  have hy' : (q + 1) * dist a.val y < r := by
    rw [mem_ball, dist_comm] at hy
    simpa only [mul_comm] using (lt_div_iff₀ hq').mp hy
  by_cases hyA : y ∈ A
  · let b : A := ⟨y, hyA⟩
    change w.extendFun f b.val ∈ V
    rw [w.extendFun_mem]
    apply hsub
    change dist y a.val < r
    rw [dist_comm]
    exact (le_mul_of_one_le_left dist_nonneg (by linarith)).trans_lt hy'
  · apply convexHull_min _ hVc (w.extendFun_mem_convexHull_ball hq f a ⟨y, hyA⟩)
    exact image_subset_iff.mpr fun b hb ↦ hsub (lt_trans hb hy')

/-- For every prescribed continuous function, the same weights give a
continuous extension into the ambient locally convex space. -/
theorem continuous_extendFun [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (hA : IsClosed A) (hq : 0 ≤ q) (f : C(A, E)) :
    Continuous (w.extendFun f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    change Tendsto (w.extendFun f) (𝓝 a.val) (𝓝 (w.extendFun f a.val))
    rw [w.extendFun_mem, (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f a)).tendsto_right_iff]
    rintro V ⟨hV, hVc⟩
    exact w.eventually_extendFun_mem hq f a hVc ((f.continuousAt (x := a)).preimage_mem_nhds hV)
  · apply ContinuousOn.continuousAt _ (hA.isOpen_compl.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont := w.partition.continuous_finsum_smul
      (g := fun i (_ : ↥(Aᶜ)) ↦ f (w.sample i))
      (fun _ _ _ ↦ continuousAt_const)
    exact hcont.congr (fun y ↦ (w.extendFun_notMem f y).symm)

/-- Arens, Theorem 2.4. The range of the extension belongs to the prescribed
convex subset, with no closedness or completeness assumption on that subset. -/
theorem exists_extension_to_convex [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (hA : IsClosed A) (hq : 0 ≤ q)
    {D : Set E} (hD : Convex ℝ D) (f : C(A, D)) :
    ∃ F : C(X, D), F.restrict A = f ∧
      ∀ x, (F x).val = w.extendFun ((⟨Subtype.val, continuous_subtype_val⟩ : C(D, E)).comp f) x := by
  let f₀ := (⟨Subtype.val, continuous_subtype_val⟩ : C(D, E)).comp f
  have hmem (x : X) : w.extendFun f₀ x ∈ D := by
    by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      change w.extendFun f₀ a.val ∈ D
      rw [w.extendFun_mem]
      exact (f a).property
    · exact w.extendFun_mem_of_sample hD f₀ ⟨x, hx⟩ (fun i _ ↦ (f (w.sample i)).property)
  let F : C(X, D) := ⟨fun x ↦ ⟨w.extendFun f₀ x, hmem x⟩,
    (w.continuous_extendFun hA hq f₀).subtype_mk hmem⟩
  exact ⟨F, ContinuousMap.ext fun a ↦ Subtype.ext (w.extendFun_mem f₀ a), fun _ ↦ rfl⟩

/-- The same finite barycenters give a linear extension on the entire
function space, as in Arens's Theorem 2.6. -/
noncomputable def extendLinearMap [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (hA : IsClosed A) (hq : 0 ≤ q) :
    C(A, E) →ₗ[ℝ] C(X, E) where
  toFun f := ⟨w.extendFun f, w.continuous_extendFun hA hq f⟩
  map_add' f g := ContinuousMap.ext fun x ↦ by
    change w.extendFun (f + g) x = w.extendFun f x + w.extendFun g x
    by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      change w.extendFun (f + g) a.val = w.extendFun f a.val + w.extendFun g a.val
      simp only [w.extendFun_mem, ContinuousMap.add_apply]
    · let y : ↥(Aᶜ) := ⟨x, hx⟩
      change w.extendFun (f + g) y.val = w.extendFun f y.val + w.extendFun g y.val
      simp only [w.extendFun_eq_sum_finsupport, ContinuousMap.add_apply, smul_add,
        Finset.sum_add_distrib]
  map_smul' r f := ContinuousMap.ext fun x ↦ by
    change w.extendFun (r • f) x = r • w.extendFun f x
    by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      change w.extendFun (r • f) a.val = r • w.extendFun f a.val
      simp only [w.extendFun_mem, ContinuousMap.smul_apply]
    · let y : ↥(Aᶜ) := ⟨x, hx⟩
      change w.extendFun (r • f) y.val = r • w.extendFun f y.val
      simp only [w.extendFun_eq_sum_finsupport, ContinuousMap.smul_apply, smul_comm _ r,
        Finset.smul_sum]

/-- Arens, addendum 2.7. If the data are constant near a point of the closed
subset, the same constant is obtained on an ambient neighborhood. -/
theorem eventuallyEq_extendFun_const (hq : 0 ≤ q) (f : C(A, E))
    (a : A) {v : E} (h : f =ᶠ[𝓝 a] fun _ ↦ v) :
    w.extendFun f =ᶠ[𝓝 a.val] fun _ ↦ v :=
  w.eventually_extendFun_mem hq f a (convex_singleton v) h

end MetricExtensionWeights

end MetricWeights

private theorem sum_equivFin_finset {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (z : ι → M) :
    (∑ i, z ((Fintype.equivFin s).symm i).val) = ∑ i ∈ s, z i :=
  (Equiv.sum_comp (Fintype.equivFin s).symm (fun i : s ↦ z i.val)).trans
    (Finset.sum_coe_sort s z)

/-- Michael, Lemma 7.2, pp. 803–804. Simultaneous linear extension uses one
finite convex combination of evaluations at each point. For a finite or
compact set of evaluation points, there is a corresponding finite or compact
set of source points controlling the convex hull of the image for every
input function. -/
theorem exists_continuousLinearMap_extension_convexWeights_with_support
    {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (∀ x : X, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (a : ι → A),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ f : C(A, E), T f x = ∑ i, w i • f (a i)) ∧
      (∀ K : Set X, K.Finite →
        ∃ S : Set A, S.Finite ∧ ∀ f : C(A, E), T f '' K ⊆ convexHull ℝ (f '' S)) ∧
      (∀ K : Set X, IsCompact K →
        ∃ S : Set A, IsCompact S ∧ ∀ f : C(A, E), T f '' K ⊆ convexHull ℝ (f '' S)) := by
  classical
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨weights⟩ := nonempty_metricExtensionWeights hA hne (q := 2) (by norm_num)
  have hq : (0 : ℝ) ≤ 2 := by norm_num
  have hex (x : X) : ∃ (n : ℕ) (w : Fin n → ℝ) (a : Fin n → A),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ f : C(A, E), weights.extendFun f x = ∑ i, w i • f (a i) := by
    by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      refine ⟨1, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ zero_le_one, by simp, fun f ↦ ?_⟩
      simpa only [Fin.sum_univ_one, one_smul] using weights.extendFun_mem f a
    · let y : ↥(Aᶜ) := ⟨x, hx⟩
      let s := weights.partition.finsupport y
      let e := (Fintype.equivFin s).symm
      refine ⟨_, fun i ↦ weights.partition (e i).val y, fun i ↦ weights.sample (e i).val,
        fun _ ↦ weights.partition.nonneg _ _, ?_, fun f ↦ ?_⟩
      · exact (sum_equivFin_finset s (fun i ↦ weights.partition i y)).trans
          (weights.partition.sum_finsupport (mem_univ y))
      · exact (weights.extendFun_eq_sum_finsupport f y).trans
          (sum_equivFin_finset s (fun i ↦ weights.partition i y • f (weights.sample i))).symm
  choose n w a hw₀ hw₁ hvector using hex
  let L : C(A, E) →ₗ[ℝ] C(X, E) := weights.extendLinearMap hA hq
  have hsupport {K : Set X} (f : C(A, E)) :
      L f '' K ⊆ convexHull ℝ (f '' (⋃ x ∈ K, weights.sampleSet x)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact convexHull_mono (image_mono fun _ hy ↦ mem_iUnion₂.mpr ⟨x, hx, hy⟩)
      (weights.extendFun_mem_convexHull_sampleSet f x)
  have hcont : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt, map_zero, ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hU₀
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact .of_forall fun f ↦ mapsTo_empty _ _
    let S := (⋃ x ∈ K, weights.sampleSet x)
    have hS : IsCompact S := weights.isCompact_image_sampleSet hA hq hK
    have hU₀' : (0 : E) ∈ U := hU₀ hx₀
    obtain ⟨W, ⟨hW, hWconv⟩, hWU⟩ :=
      (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (0 : E)).mem_iff.mp (hU.mem_nhds hU₀')
    have hevent : ∀ᶠ f : C(A, E) in 𝓝 0, MapsTo f S (interior W) :=
      ContinuousMap.eventually_mapsTo hS isOpen_interior fun _ _ ↦ mem_interior_iff_mem_nhds.mpr hW
    filter_upwards [hevent] with f hf
    intro x hx
    have himage : f '' S ⊆ W := by
      rintro _ ⟨a, ha, rfl⟩
      exact interior_subset (s := W) (hf ha)
    exact hWU (convexHull_min himage hWconv (hsupport f (mem_image_of_mem _ hx)))
  refine ⟨⟨L, hcont⟩, fun f ↦ ContinuousMap.ext fun x ↦ weights.extendFun_mem f x,
    fun x ↦ ⟨Fin (n x), inferInstance, w x, a x, hw₀ x, hw₁ x, hvector x⟩, ?_, ?_⟩
  · intro K hK
    exact ⟨_, hK.biUnion fun x _ ↦ weights.finite_sampleSet x, hsupport⟩
  · intro K hK
    exact ⟨_, weights.isCompact_image_sampleSet hA hq hK, hsupport⟩

/-- At each point the extension operator uses one finite convex combination
of evaluations, simultaneously for all prescribed functions. -/
theorem exists_continuousLinearMap_extension_convexWeights
    {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} (hA : IsClosed A) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (A.Nonempty → ∀ x : X, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (a : ι → A),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ f : C(A, E), T f x = ∑ i, w i • f (a i)) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ ↦ ContinuousMap.ext fun a ↦ a.property.elim,
      fun h ↦ (not_nonempty_empty h).elim⟩
  · obtain ⟨T, hT, hw, _⟩ := exists_continuousLinearMap_extension_convexWeights_with_support
      (E := E) hA hne
    exact ⟨T, hT, fun _ ↦ hw⟩

private theorem range_subset_convexHull_of_weights {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {A : Set X}
    {T : C(A, E) → C(X, E)}
    (hT : ∀ x : X, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (a : ι → A),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ f : C(A, E), T f x = ∑ i, w i • f (a i))
    (f : C(A, E)) : range (T f) ⊆ convexHull ℝ (range f) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨ι, hι, w, a, hw, hsum, heq⟩ := hT x
  exact mem_convexHull_of_exists_fintype w (fun i ↦ f (a i)) hw hsum
    (fun i ↦ mem_range_self (a i)) (heq f).symm

/-- Restriction to a closed subset of a metrizable space has a compact-open continuous
linear right inverse. For a nonempty subset its values belong to the ordinary convex
hull of the range of the function being extended. -/
theorem exists_continuousLinearMap_extension_convexHull
    {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} (hA : IsClosed A) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  obtain ⟨T, hT, hw⟩ := exists_continuousLinearMap_extension_convexWeights (E := E) hA
  exact ⟨T, hT, fun hn ↦ range_subset_convexHull_of_weights (hw hn)⟩

/-- Michael's simultaneous extension theorem. One linear extension preserves
the ordinary convex hull of each range and is an embedding for all three
topologies of Theorem 7.1. -/
theorem exists_linear_extension_convexHull_three_topologies
    {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (∀ f, range (T f) ⊆ convexHull ℝ (range f)) ∧
      IsEmbedding T ∧
      @IsEmbedding _ _ (ContinuousMap.pointwiseTopology A E) (ContinuousMap.pointwiseTopology X E) T ∧
      @IsEmbedding _ _ (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
        (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace T := by
  obtain ⟨T, hT, hw⟩ := exists_continuousLinearMap_extension_convexWeights (E := E) hA
  have hHull := range_subset_convexHull_of_weights (hw hne)
  have hleft : Function.LeftInverse (ContinuousMap.restrict A) T := hT
  refine ⟨T, hT, hHull, hleft.isEmbedding (ContinuousMap.continuous_restrict A) T.continuous, ?_, ?_⟩
  · let : TopologicalSpace C(A, E) := ContinuousMap.pointwiseTopology A E
    let : TopologicalSpace C(X, E) := ContinuousMap.pointwiseTopology X E
    apply hleft.isEmbedding
    · apply continuous_induced_rng.mpr
      exact continuous_pi fun a ↦ (continuous_apply a.val).comp continuous_induced_dom
    · apply continuous_induced_rng.mpr
      apply continuous_pi
      intro x
      obtain ⟨ι, hι, w, a, _, _, heq⟩ := hw hne x
      change @Continuous C(A, E) E (ContinuousMap.pointwiseTopology A E) _ (fun f ↦ T f x)
      simp only [heq]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.smul
        ((continuous_apply (a i)).comp continuous_induced_dom)
  · let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    let : UniformSpace C(A, E) := ContinuousMap.uniformConvergenceSpace A E
    let : UniformSpace C(X, E) := ContinuousMap.uniformConvergenceSpace X E
    have hV := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (0 : E)).comap
      (fun p : E × E ↦ p.1 - p.2)
    rw [← uniformity_eq_comap_nhds_zero_swapped] at hV
    have huni : @UniformContinuous _ _ (ContinuousMap.uniformConvergenceSpace A E)
        (ContinuousMap.uniformConvergenceSpace X E) T := by
      rw [UniformContinuous, ContinuousMap.uniformConvergenceSpace,
        ContinuousMap.uniformConvergenceSpace, uniformity_comap, uniformity_comap]
      rw [((UniformFun.hasBasis_uniformity_of_basis A E hV).comap _).tendsto_iff
        ((UniformFun.hasBasis_uniformity_of_basis X E hV).comap _)]
      intro V hV
      refine ⟨V, hV, fun p hp x ↦ ?_⟩
      change (T p.1 x - T p.2 x) ∈ V
      have hp' : ∀ a : A, (p.1 a - p.2 a) ∈ V := hp
      rw [← ContinuousMap.sub_apply, ← map_sub]
      have hsub : range (p.1 - p.2 : C(A, E)) ⊆ V := range_subset_iff.mpr hp'
      exact convexHull_min hsub hV.2 (hHull _ (mem_range_self x))
    let : TopologicalSpace C(A, E) := (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
    let : TopologicalSpace C(X, E) := (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace
    apply hleft.isEmbedding _ huni.continuous
    apply continuous_induced_rng.mpr
    exact (UniformFun.precomp_uniformContinuous (f := (Subtype.val : A → X))).continuous.comp
      continuous_induced_dom

/-- Precomposition preserves pointwise convergence. -/
private theorem continuous_precomp_pointwise {P Q E : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] (q : C(P, Q)) :
    @Continuous C(Q, E) C(P, E) (ContinuousMap.pointwiseTopology Q E)
      (ContinuousMap.pointwiseTopology P E) (fun f ↦ f.comp q) := by
  let : TopologicalSpace C(Q, E) := ContinuousMap.pointwiseTopology Q E
  let : TopologicalSpace C(P, E) := ContinuousMap.pointwiseTopology P E
  apply continuous_induced_rng.mpr
  exact continuous_pi fun p ↦ (continuous_apply (q p)).comp continuous_induced_dom

/-- Precomposition preserves uniform convergence on all continuous maps. -/
private theorem continuous_precomp_uniform {P Q E : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E]
    [AddCommGroup E] [IsTopologicalAddGroup E] (q : C(P, Q)) :
    @Continuous C(Q, E) C(P, E) (ContinuousMap.uniformConvergenceSpace Q E).toTopologicalSpace
      (ContinuousMap.uniformConvergenceSpace P E).toTopologicalSpace (fun f ↦ f.comp q) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : TopologicalSpace C(Q, E) := (ContinuousMap.uniformConvergenceSpace Q E).toTopologicalSpace
  let : TopologicalSpace C(P, E) := (ContinuousMap.uniformConvergenceSpace P E).toTopologicalSpace
  apply continuous_induced_rng.mpr
  exact (UniformFun.precomp_uniformContinuous (f := q)).continuous.comp continuous_induced_dom

/-- A closed metric factorization of the inclusion of `A` transfers
Michael's simultaneous extension theorem to the original ambient space. -/
theorem exists_linear_extension_convexHull_three_topologies_of_closedMetricFactor
    {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {A : Set X} (hne : A.Nonempty)
    {j : A → Z} (hj : IsClosedEmbedding j) {q : C(X, Z)} (hq : ∀ a : A, q a.val = j a) :
    ∃ T : C(A, E) →L[ℝ] C(X, E), (∀ f, (T f).restrict A = f) ∧
      (∀ f, range (T f) ⊆ convexHull ℝ (range f)) ∧
      IsEmbedding T ∧
      @IsEmbedding _ _ (ContinuousMap.pointwiseTopology A E) (ContinuousMap.pointwiseTopology X E) T ∧
      @IsEmbedding _ _ (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
        (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace T := by
  let e := hj.isEmbedding.toHomeomorph
  let inv : C(range j, A) := ⟨e.symm, e.symm.continuous⟩
  have hB : (range j).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨j ⟨a, ha⟩, mem_range_self _⟩
  obtain ⟨L, hL, hLrange, _, hp, hu⟩ :=
    exists_linear_extension_convexHull_three_topologies (E := E) hj.isClosed_range hB
  let T := (ContinuousMap.compCLM ℝ E q).comp (L.comp (ContinuousMap.compCLM ℝ E inv))
  have hT : Function.LeftInverse (ContinuousMap.restrict A) T := by
    intro f
    apply ContinuousMap.ext
    intro a
    change L (f.comp inv) (q a.val) = f a
    rw [hq a]
    exact (DFunLike.congr_fun (hL (f.comp inv)) (e a)).trans
      (congrArg f (e.symm_apply_apply a))
  have hHull (f : C(A, E)) : range (T f) ⊆ convexHull ℝ (range f) := by
    have hrange : range (f.comp inv) ⊆ range f := by
      rintro _ ⟨b, rfl⟩
      exact mem_range_self (e.symm b)
    rintro _ ⟨x, rfl⟩
    exact convexHull_mono hrange (hLrange _ (mem_range_self (q x)))
  refine ⟨T, hT, hHull, hT.isEmbedding (ContinuousMap.continuous_restrict A) T.continuous, ?_, ?_⟩
  · let : TopologicalSpace C(A, E) := ContinuousMap.pointwiseTopology A E
    let : TopologicalSpace C(X, E) := ContinuousMap.pointwiseTopology X E
    let : TopologicalSpace C(range j, E) := ContinuousMap.pointwiseTopology (range j) E
    let : TopologicalSpace C(Z, E) := ContinuousMap.pointwiseTopology Z E
    exact hT.isEmbedding (continuous_precomp_pointwise ⟨Subtype.val, continuous_subtype_val⟩)
      ((continuous_precomp_pointwise q).comp (hp.continuous.comp (continuous_precomp_pointwise inv)))
  · let : TopologicalSpace C(A, E) := (ContinuousMap.uniformConvergenceSpace A E).toTopologicalSpace
    let : TopologicalSpace C(X, E) := (ContinuousMap.uniformConvergenceSpace X E).toTopologicalSpace
    let : TopologicalSpace C(range j, E) :=
      (ContinuousMap.uniformConvergenceSpace (range j) E).toTopologicalSpace
    let : TopologicalSpace C(Z, E) := (ContinuousMap.uniformConvergenceSpace Z E).toTopologicalSpace
    exact hT.isEmbedding (continuous_precomp_uniform ⟨Subtype.val, continuous_subtype_val⟩)
      ((continuous_precomp_uniform q).comp (hu.continuous.comp (continuous_precomp_uniform inv)))

/-- A linear extension preserving ordinary convex hulls restricts to a linear
isometric extension on bounded continuous functions. -/
theorem exists_linearIsometry_bounded_extension_convexHull_of_linear_extension
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set X} (L : C(A, E) →ₗ[ℝ] C(X, E)) (hL : ∀ f, (L f).restrict A = f)
    (hLrange : A.Nonempty → ∀ f, range (L f) ⊆ convexHull ℝ (range f)) :
    ∃ T : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E), (∀ (f : A →ᵇ E) (a : A), T f a.val = f a) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  have hbound (f : A →ᵇ E) (x : X) : ‖L f.toContinuousMap x‖ ≤ ‖f‖ := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hf : f = 0 := BoundedContinuousFunction.ext fun a ↦ a.property.elim
      rw [hf]
      change ‖L 0 x‖ ≤ ‖(0 : (∅ : Set X) →ᵇ E)‖
      simp
    · have hsubset : range f ⊆ Metric.closedBall (0 : E) ‖f‖ := by
        rintro _ ⟨a, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using f.norm_coe_le_norm a
      have hx : L f.toContinuousMap x ∈ Metric.closedBall (0 : E) ‖f‖ :=
        convexHull_min hsubset (convex_closedBall _ _)
          (hLrange hne f.toContinuousMap (mem_range_self x))
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  let S (f : A →ᵇ E) : X →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup (L f.toContinuousMap)
      (L f.toContinuousMap).continuous ‖f‖ (hbound f)
  have hS (f : A →ᵇ E) (a : A) : S f a.val = f a :=
    DFunLike.congr_fun (hL f.toContinuousMap) a
  let T : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E) :=
    { toFun := S
      map_add' := fun f g ↦ by
        have h : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
        exact BoundedContinuousFunction.ext fun x ↦ by
          change L (f + g).toContinuousMap x = L f.toContinuousMap x + L g.toContinuousMap x
          rw [h, map_add, ContinuousMap.add_apply]
      map_smul' := fun r f ↦ by
        have h : (r • f).toContinuousMap = r • f.toContinuousMap := rfl
        exact BoundedContinuousFunction.ext fun x ↦ by
          change L (r • f).toContinuousMap x = r • L f.toContinuousMap x
          rw [h, map_smul, ContinuousMap.smul_apply]
      norm_map' := fun f ↦ le_antisymm
        ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (hbound f))
        ((BoundedContinuousFunction.norm_le (norm_nonneg (S f))).mpr fun a ↦
          hS f a ▸ (S f).norm_coe_le_norm a.val) }
  exact ⟨T, hS, fun hne f ↦ hLrange hne f.toContinuousMap⟩

/-- For bounded continuous functions, the linear extension from a closed subset
of a metrizable space is isometric in the supremum norm. -/
theorem exists_linearIsometry_bounded_extension_convexHull
    {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set X} (hA : IsClosed A) :
    ∃ T : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E), (∀ (f : A →ᵇ E) (a : A), T f a.val = f a) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  obtain ⟨L, hL, hLrange⟩ := exists_continuousLinearMap_extension_convexHull (E := E) hA
  exact exists_linearIsometry_bounded_extension_convexHull_of_linear_extension L.toLinearMap hL hLrange

end UWCommons.MichaelSelections
