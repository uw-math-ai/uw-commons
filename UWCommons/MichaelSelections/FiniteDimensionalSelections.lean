module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Michael
public import UWCommons.MichaelSelections.SelectionApplications
public import Mathlib.Analysis.Convex.Intrinsic
public import PaperLib.Topology.Separation.NormalMap

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import PaperLib.Analysis.LocallyConvex.Completion
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mixed and finite-dimensional convex values

This is the interior-selection case of the finite-dimensional selection
problem in Ernest Michael, *Continuous Selections. I*, Annals of Mathematics
**63** (1956), 361–382, <https://doi.org/10.2307/1969615>.

## Locally constant affine dimension

Let `X` be paracompact Hausdorff and let `F` be a lower hemicontinuous
correspondence into a real Fréchet space with nonempty convex fibers.
Suppose the affine spans of all fibers are finite-dimensional and their
dimensions vary locally constantly on `X`. Then the relative interiors
admit a continuous selection. Every relative-interior selection on a closed
subset extends to a relative-interior selection on `X`. For a closed zero
set, any continuous selection on it extends with values in the relative
interiors off it. This consequence of §3 uses local affine coordinates and
the prescribed-selection construction from Example 1.3*.

## Compact closures and finite-dimensional nonclosed values

Combining the compact and finite-dimensional selection results of §3 gives
the following extension. Suppose that the domain is perfectly normal and
every point-finite open cover has a locally finite open refinement. Let a
lower hemicontinuous correspondence into a real Fréchet space have nonempty
convex fibers with compact closure, each either closed or of finite-dimensional
affine span. Then a continuous selection exists and can be chosen in the
relative interior of every finite-dimensional fiber. Any continuous
selection prescribed on a closed subset extends with the same
relative-interior conclusion off that subset.

## Separable closures and finite-dimensional nonclosed values

For a perfectly normal domain on which every point-countable open cover
has a locally finite open refinement, let `F` be a lower hemicontinuous
correspondence into a real Fréchet space. Assume each value is nonempty,
convex, and separable, and is either closed or has finite-dimensional
affine span. Then `F` admits a continuous selection that takes values in
the relative interiors at all finite-dimensional fibers. A continuous
selection prescribed on a closed subset extends, with the relative-interior
conclusion off that subset. Conversely, the unprescribed selection property
for all real Banach targets implies perfect normality and locally finite
refinability of point-countable open covers. This combines the mixed-fiber
and cover selection arguments of §3 with Example 1.3*.

If a lower semicontinuous correspondence into a finite-dimensional real normed
space has convex values, the correspondence of their interiors has open graph.
A small ball in a convex value survives small perturbations of finitely many
well-chosen points. For nonempty interiors, this gives a continuous interior
selection on a normal countably paracompact domain. In the open-valued case,
the selection can extend a prescribed selection on a closed subset. Existence
for all such finite-dimensional open-valued correspondences characterizes
normality together with countable paracompactness.

For a perfectly normal domain and a separable real Banach target, every lower
hemicontinuous correspondence with nonempty convex values has a continuous
selection if each value is closed or has finite-dimensional affine span. In
the latter fibers one can select in the relative interior. In particular,
arbitrary nonempty convex values in a finite-dimensional target are allowed,
including fibers of different dimensions. The proofs of these assertions
also work in separable real Fréchet spaces. For the positive barycenter of
dense selections, the $n$-th summand is controlled in each of the first
$n+1$ seminorms, so the series converges uniformly in the Fréchet topology.

For a perfectly normal paracompact Hausdorff domain, the closed-or-finite-
dimensional selection conclusion holds in an arbitrary real Fréchet target.
Each finite-dimensional fiber is met in its relative interior. This form
uses a countable closed covering of each open affine-dimension stratum and
patches local simplex centroids over those closed sets. Hahn–Banach supplies
a continuous projection onto the span of a finite tuple, so affine
independence is open by the corresponding result in finite-dimensional
coordinates.

The dense-selection argument also covers fibers in infinite-dimensional affine
spans when the spans are closed and the relative interiors are nonempty. A
strictly positive barycenter of dense selections in the closures selects in
those relative interiors.

## Affine dimension strata with countable closed covers

The mixed-fiber conclusion of §3 holds on a paracompact Hausdorff domain
if, for each positive integer `n`, the set where the fiber admits an
affinely independent `(n + 1)`-tuple is a countable union of closed sets.
The target can be any real Fréchet space and each fiber can be either
closed or of finite affine dimension. The selection reaches the relative
interior of every finite-dimensional fiber. For the extension version,
it suffices that each of these sets minus the prescribed closed subset
is a countable union of closed sets in the whole domain. The extension
reaches the relative interiors off the prescribed subset.

For nonempty closed convex fibers of finite affine dimension, the stratum
condition is equivalent to the existence of a countable family of continuous
selections whose values span the affine hull of every fiber. Pulling Stone's
discrete refinements back along the partition-of-unity map gives closed
discrete pieces on which to prescribe whole tuples of selections.

The Fσ condition also suffices on normal countably paracompact domains.
In separable real Fréchet targets, countably many convex tuple neighborhoods
cover each layer of the affine independence locus. For arbitrary real
Fréchet targets with compact fiber closures, use locally finite refinements
of point-finite open covers. With separable fibers in an arbitrary real
Fréchet target, use locally finite refinements of point-countable open covers.
All three results retain closed-set prescriptions when the strata are Fσ
off the prescribed subset. For finite-dimensional real normed targets,
relative-interior selection for all nonempty convex fibers with Fσ strata
characterizes normality and countable paracompactness. Open real intervals
have constant affine dimension one and suffice for the converse.
For mixed fibers in a separable real Fréchet target, the Fσ condition
is equivalent to existence of a single countable family of selections
that witnesses every finite affine-dimension bound. Convex combinations
with a relative-interior selection carry independent tuples from the
fiber closures into the original fibers and preserve independence.
-/

public section

open Set Filter Topology TopologicalSpace
open PaperLib.TopologicalSpace (IsFσ isFσ_iff_eq_iUnion_nat)
open scoped UniformConvergence Uniformity

namespace UWCommons.MichaelSelections

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An approximating net for a closed ball still spans a smaller ball after
every vertex is perturbed by less than the net radius. -/
private theorem ball_subset_convexHull_of_net_perturbation {z : E} {r : ℝ} (hr : 0 < r)
    {t : Set E} (ht : t.Finite) (hnet : Metric.closedBall z r ⊆ ⋃ v ∈ t, Metric.ball v (r / 8))
    (w : t → E) (hw : ∀ i, dist (w i) i.val < r / 8) :
    Metric.ball z (r / 4) ⊆ convexHull ℝ (range w) := by
  classical
  let := ht.fintype
  intro y hy
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ (range w)) :=
    ((finite_range w).isCompact_convexHull ℝ).isClosed
  obtain ⟨L, c, hLw, hLy⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _) hclosed hnot
  have hL0 : 0 < ‖L‖ := by
    apply norm_pos_iff.mpr
    intro heq
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp
      (hnet (Metric.mem_closedBall_self hr.le))
    have h := hLw (w ⟨v, hv⟩) (subset_convexHull ℝ _ (mem_range_self _))
    rw [heq, zero_apply] at hLy
    rw [heq, zero_apply] at h
    exact hLy.not_gt h
  obtain ⟨u, hu, huL⟩ := L.exists_lt_apply_of_lt_opNorm
    (show (3 / 4 : ℝ) * ‖L‖ < ‖L‖ by linarith)
  have hdir : ∃ v : E, ‖v‖ < 1 ∧ (3 / 4 : ℝ) * ‖L‖ < L v := by
    rw [Real.norm_eq_abs] at huL
    by_cases h : 0 ≤ L u
    · exact ⟨u, hu, abs_of_nonneg h ▸ huL⟩
    · refine ⟨-u, by simpa using hu, ?_⟩
      rwa [map_neg, ← abs_of_neg (lt_of_not_ge h)]
  obtain ⟨u', hu', hu'L⟩ := hdir
  let a := z + r • u'
  have haz : a ∈ Metric.closedBall z r := by
    change dist (z + r • u') z ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu'.le
  obtain ⟨v, hv, hav⟩ := mem_iUnion₂.mp (hnet haz)
  let b := w ⟨v, hv⟩
  have hba : dist b a < r / 4 := by
    have h₁ := hw ⟨v, hv⟩
    have h₂ : dist v a < r / 8 := by rw [dist_comm]; exact hav
    exact (dist_triangle b v a).trans_lt (by linarith)
  have hAb : L a - L b ≤ ‖L‖ * (r / 4) := calc
    _ ≤ |L a - L b| := le_abs_self _
    _ = dist (L b) (L a) := by rw [dist_comm, Real.dist_eq]
    _ ≤ ‖L‖ * dist b a := L.dist_le_opNorm b a
    _ ≤ _ := mul_le_mul_of_nonneg_left hba.le hL0.le
  have hYz : L y - L z ≤ ‖L‖ * (r / 4) := calc
    _ ≤ dist (L y) (L z) := by rw [Real.dist_eq]; exact le_abs_self _
    _ ≤ ‖L‖ * dist y z := L.dist_le_opNorm y z
    _ ≤ _ := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le hL0.le
  have haL : L a = L z + r * L u' := by
    change L (z + r • u') = _
    rw [map_add, map_smul, smul_eq_mul]
  have hbL : L b < c := hLw b (subset_convexHull ℝ _ (mem_range_self _))
  have hd := mul_lt_mul_of_pos_left hu'L hr
  have hp := mul_pos hr hL0
  nlinarith only [hAb, hYz, haL, hbL, hLy, hd, hp]

/-- In finite dimensions the interiors of the convex values of a lower
hemicontinuous correspondence have open graph. -/
theorem hasOpenCGraph_interior_of_finiteDimensional [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hconv : ∀ x, Convex ℝ (F x)) :
    HasOpenCGraph (fun x ↦ interior (F x)) := by
  change IsOpen {p : X × E | p.2 ∈ interior (F p.1)}
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, z⟩ (hx : z ∈ interior (F x))
  obtain ⟨R, hR, hRF⟩ := Metric.isOpen_iff.mp isOpen_interior z hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hball : Metric.closedBall z r ⊆ F x := fun y hy ↦
    interior_subset (hRF (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt
      (half_lt_self hR))))
  obtain ⟨t, ht, htf, hnet⟩ := (isCompact_closedBall z r).finite_cover_balls
    (show 0 < r / 8 by positivity)
  let := htf.fintype
  have hmeet (i : t) : ∀ᶠ y in 𝓝 x, (F y ∩ Metric.ball (i : E) (r / 8)).Nonempty :=
    (lowerHemicontinuousAt_iff.mp (hF.lowerHemicontinuousAt x)) _ Metric.isOpen_ball
      ⟨i, hball (ht i.property), Metric.mem_ball_self (by positivity)⟩
  classical
  have hball' : ∀ᶠ y in 𝓝 x, Metric.ball z (r / 4) ⊆ interior (F y) := by
    filter_upwards [Filter.eventually_all.mpr hmeet] with y hy
    choose w hw using hy
    have hnet' := ball_subset_convexHull_of_net_perturbation hr htf hnet w
      (fun i ↦ (hw i).2)
    have hwF : convexHull ℝ (range w) ⊆ F y :=
      convexHull_min (range_subset_iff.mpr fun i ↦ (hw i).1) (hconv y)
    exact interior_maximal (hnet'.trans hwF) Metric.isOpen_ball
  have hsmall : Metric.ball z (r / 4) ∈ 𝓝 z := Metric.ball_mem_nhds _ (by positivity)
  refine mem_of_superset (prod_mem_nhds hball' hsmall) ?_
  exact fun _ hp ↦ hp.1 hp.2

/-- In finite dimensions, taking interiors of convex values gives open lower
sections whenever the original correspondence is lower hemicontinuous. -/
theorem hasOpenLowerSections_interior_of_finiteDimensional [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hconv : ∀ x, Convex ℝ (F x)) :
    HasOpenLowerSections (fun x ↦ interior (F x)) :=
  (hasOpenCGraph_interior_of_finiteDimensional hF hconv).hasOpenLowerSections

/-- A lower hemicontinuous convex correspondence into a finite-dimensional
real normed space has a continuous interior selection on a paracompact
Hausdorff domain if every fiber has nonempty interior. -/
theorem exists_interior_selection_of_finiteDimensional [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hconv : ∀ x, Convex ℝ (F x))
    (hne : ∀ x, (interior (F x)).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ interior (F x) := by
  have hopen := hasOpenLowerSections_interior_of_finiteDimensional hF hconv
  obtain ⟨f, hf, hmem⟩ := hopen.exists_continuous_selection hne (fun x ↦ (hconv x).interior)
  exact ⟨⟨f, hf⟩, hmem⟩

/-- For nonempty open convex values in a finite-dimensional target, lower
hemicontinuity implies that any continuous selection prescribed on a closed
subset extends over a normal countably paracompact domain. -/
theorem exists_selection_extend_openConvex_of_finiteDimensional {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type u} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hopen : ∀ x, IsOpen (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  have hgraph := hasOpenCGraph_interior_of_finiteDimensional hF hconv
  rw [show (fun x ↦ interior (F x)) = F from funext fun x ↦ (hopen x).interior_eq] at hgraph
  exact exists_selection_extend_openGraph_of_countablyParacompactSpace hgraph hne hconv hA hg

/-- Selection for nonempty open convex values in finite-dimensional real
normed spaces characterizes normality and countable paracompactness. Open
real intervals suffice for the converse by strict continuous insertion. -/
theorem countablyParacompactNormal_iff_hasFiniteDimensionalOpenConvexSelections
    (X : Type*) [TopologicalSpace X] :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, IsOpen (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hn, hp⟩ E _ _ _ F hF hne hconv hopen
    let g : C((∅ : Set X), E) := ContinuousMap.const _ 0
    obtain ⟨f, hf, _⟩ := exists_selection_extend_openConvex_of_finiteDimensional
      hF hne hconv hopen isClosed_empty (g := g) (fun x ↦ x.property.elim)
    exact ⟨f, hf⟩
  · intro select
    apply countablyParacompactNormal_iff_hasStrictRealInsertion.mpr
    intro a b ha hb hab
    let F (x : X) := Ioo (a x) (b x)
    have hF : HasOpenLowerSections F := by
      rw [hasOpenLowerSections_iff_isOpen]
      intro y
      exact (ha.isOpen_preimage y).inter (hb.isOpen_preimage y)
    exact select ℝ F hF.lowerHemicontinuous (fun x ↦ nonempty_Ioo.mpr (hab x))
      (fun _ ↦ convex_Ioo _ _) (fun _ ↦ isOpen_Ioo)

section Barycenters

private noncomputable def affineSpanCoordinates
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {s : Set V}
    [Nonempty (affineSpan ℝ s)] [FiniteDimensional ℝ (affineSpan ℝ s).direction]
    (p : affineSpan ℝ s) :
    (Fin (Module.finrank ℝ (affineSpan ℝ s).direction) → ℝ) ≃ᴬ[ℝ] affineSpan ℝ s := by
  let e := (Module.finBasis ℝ (affineSpan ℝ s).direction).equivFunL.symm
  exact e.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.vaddConst ℝ p)

/-- An affine span with finite-dimensional direction can be identified with its
direction space by translating a point of the set to the origin. -/
private theorem intrinsicInterior_nonempty_of_finiteDimensional_direction
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {s : Set V}
    [FiniteDimensional ℝ (affineSpan ℝ s).direction] (hc : Convex ℝ s) (hne : s.Nonempty) :
    (intrinsicInterior ℝ s).Nonempty := by
  let : Nonempty s := hne.coe_sort
  obtain ⟨p, hp⟩ := hne
  let p' : affineSpan ℝ s := ⟨p, subset_affineSpan _ _ hp⟩
  let : Nonempty (affineSpan ℝ s) := ⟨p'⟩
  let A := affineSpanCoordinates p'
  let S : Set (affineSpan ℝ s) := Subtype.val ⁻¹' s
  have hne' : (interior (A ⁻¹' S)).Nonempty := by
    have hcv : Convex ℝ (A ⁻¹' S) :=
      hc.affine_preimage ((affineSpan ℝ s).subtype.comp A.toAffineEquiv.toAffineMap)
    rw [hcv.interior_nonempty_iff_affineSpan_eq_top]
    change affineSpan ℝ (A.toAffineEquiv ⁻¹' S) = ⊤
    rw [← AffineSubspace.comap_span, affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
  rw [intrinsicInterior, image_nonempty]
  change (interior S).Nonempty
  have hne'' : (interior (A.toHomeomorph ⁻¹' S)).Nonempty := hne'
  rwa [← A.toHomeomorph.image_symm, ← A.toHomeomorph.symm.image_interior, image_nonempty] at hne''

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

omit [IsUniformAddGroup V] [T2Space V] in
/-- Normalized sums of nonnegative weights stay in a closed convex set.
The finite center masses are defined with positive total weight eventually. -/
private theorem normalized_tsum_mem {ι : Type*} {s : Set V} (hc : Convex ℝ s)
    (hs : IsClosed s) {v : ι → V} (hv : ∀ i, v i ∈ s) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hws : Summable w) (hvs : Summable (fun i ↦ w i • v i))
    (hpos : 0 < ∑' i, w i) :
    (∑' i, w i)⁻¹ • (∑' i, w i • v i) ∈ s := by
  apply hs.mem_of_tendsto ((hws.hasSum.inv₀ hpos.ne').smul hvs.hasSum)
  filter_upwards [hws.hasSum.eventually_const_lt hpos] with t ht
  exact hc.centerMass_mem (fun i _ ↦ hw i) ht (fun i _ ↦ hv i)

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- A dense sequence in the closure meets any nonempty relative interior
when the affine span is closed. -/
private theorem exists_mem_intrinsicInterior_of_dense {s : Set V} {v : ℕ → V}
    (hA : IsClosed (affineSpan ℝ s : Set V)) (hne : (intrinsicInterior ℝ s).Nonempty)
    (hv : closure (range v) = closure s) :
    ∃ n, v n ∈ intrinsicInterior ℝ s := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, rfl⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (Subtype.val ⁻¹' s : Set (affineSpan ℝ s))))
  have hqU : q.val ∈ U := by
    change q ∈ Subtype.val ⁻¹' U
    rwa [hU]
  have hqv : q.val ∈ closure (range v) := hv ▸ subset_closure (intrinsicInterior_subset hp)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (closure_inter_open_nonempty_iff hUo).mp ⟨q.val, hqv, hqU⟩
  have hvS : v n ∈ closure s := hv ▸ subset_closure (mem_range_self n)
  have hvA : v n ∈ affineSpan ℝ s := closure_minimal (subset_affineSpan ℝ s) hA hvS
  refine ⟨n, mem_intrinsicInterior.mpr ⟨⟨v n, hvA⟩, ?_, rfl⟩⟩
  rw [← hU]
  exact hn

private theorem weight_bound (a n : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    a / (1 + n) ≤ a ∧ (a / (1 + n)) * n ≤ a := by
  have hd : 0 < 1 + n := by positivity
  refine ⟨(div_le_iff₀ hd).2 ?_, ?_⟩
  · nlinarith only [mul_nonneg ha hn]
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).2 (by linarith [ha])

/-- A countable barycenter with strictly positive weights lies in the
relative interior when one term lies there and the others are in the closure.
Separate that term from the rest of the sum. -/
private theorem normalized_tsum_mem_intrinsicInterior [CompleteSpace V] {s : Set V}
    (hc : Convex ℝ s) (hA : IsClosed (affineSpan ℝ s : Set V))
    {v : ℕ → V} (hv : ∀ n, v n ∈ closure s) (hint : ∃ n, v n ∈ intrinsicInterior ℝ s)
    {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (hws : Summable w) (hvs : Summable (fun n ↦ w n • v n)) :
    (∑' n, w n)⁻¹ • (∑' n, w n • v n) ∈ intrinsicInterior ℝ s := by
  obtain ⟨n, hn⟩ := hint
  let J := {i : ℕ // i ∉ ({n} : Finset ℕ)}
  let W := ∑' i, w i
  let W' := ∑' i : J, w i.val
  let V' := ∑' i : J, w i.val • v i.val
  have hW : 0 < W := hws.tsum_pos (fun i ↦ (hw i).le) n (hw n)
  have hws' : Summable (fun i : J ↦ w i.val) := hws.subtype _
  have hvs' : Summable (fun i : J ↦ w i.val • v i.val) := hvs.subtype _
  let j : J := ⟨n + 1, by simp⟩
  have hW' : 0 < W' := hws'.tsum_pos (fun i ↦ (hw i.val).le) j (hw j.val)
  have hWs : w n + W' = W := by
    simpa only [Finset.sum_singleton] using hws.sum_add_tsum_subtype_compl {n}
  have hVs : w n • v n + V' = ∑' i, w i • v i := by
    simpa only [Finset.sum_singleton] using hvs.sum_add_tsum_subtype_compl {n}
  have htail : W'⁻¹ • V' ∈ closure s := by
    apply normalized_tsum_mem hc.closure isClosed_closure
      (v := fun i : J ↦ v i.val) (fun i ↦ hv i.val)
      (fun i ↦ (hw i.val).le) hws' hvs' hW'
  have htail' : W'⁻¹ • V' ∈ intrinsicClosure ℝ s := by
    rw [intrinsicClosure_eq_closure_inter_affineSpan]
    exact ⟨htail, closure_minimal (subset_affineSpan ℝ s) hA htail⟩
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hn htail'
  refine ⟨w n / W, W' / W, div_pos (hw n) hW, div_pos hW' hW, ?_, ?_⟩
  · rw [← add_div, hWs, div_self hW.ne']
  · rw [← hVs, smul_add, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    · rw [mul_comm]
    · rw [mul_comm W' W⁻¹, mul_assoc, mul_inv_cancel₀ hW'.ne', mul_one]

/-- Average a sequence of continuous selections of the pointwise closures.
At any point where a selection in the sequence reaches the relative interior
and the affine span is closed, the average reaches it as well. -/
private theorem exists_barycenter_selection {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology V] [LocallyConvexSpace ℝ V] [CompleteSpace V]
    {F : X → Set V} (hconv : ∀ x, Convex ℝ (F x))
    {g : ℕ → C(X, V)} (hg : ∀ n x, g n x ∈ closure (F x)) :
    ∃ f : C(X, V), (∀ x, f x ∈ closure (F x)) ∧
      ∀ x, IsClosed (affineSpan ℝ (F x) : Set V) →
        (∃ n, g n x ∈ intrinsicInterior ℝ (F x)) → f x ∈ intrinsicInterior ℝ (F x) := by
  obtain ⟨U, hU, _⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero V
  choose p hp hball using fun n ↦
    (PolynormableSpace.hasBasis_zero_ball ℝ V).mem_iff.mp (hU.mem n)
  let q (n : ℕ) : Seminorm ℝ V := (Finset.range (n + 1)).sup p
  have hq (n : ℕ) : Continuous (q n) :=
    Seminorm.continuous_finsetSup (fun i _ ↦ hp i)
  let a (n : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haSum : Summable a :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  have haTsum : ∑' n, a n = 1 / 2 := by
    simp only [a, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  let w (n : ℕ) (x : X) : ℝ := a n / (1 + q n (g n x))
  have hw (n : ℕ) (x : X) : 0 < w n x := div_pos (ha n) (by positivity)
  have hwc (n : ℕ) : Continuous (w n) :=
    continuous_const.div (continuous_const.add ((hq n).comp (g n).continuous))
      (fun _ ↦ by positivity)
  have hwle (n : ℕ) (x : X) : ‖w n x‖ ≤ a n := by
    rw [Real.norm_of_nonneg (hw n x).le]
    exact (weight_bound (a n) (q n (g n x)) (ha n).le (apply_nonneg _ _)).1
  have hterm (k n : ℕ) (x : X) (hkn : k ≤ n) : p k (w n x • g n x) ≤ a n := by
    have hle : p k ≤ q n := Finset.le_sup (f := p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    calc
      p k (w n x • g n x) ≤ q n (w n x • g n x) := hle _
      _ = w n x * q n (g n x) := by rw [map_smul_eq_mul, Real.norm_of_nonneg (hw n x).le]
      _ ≤ a n := (weight_bound (a n) (q n (g n x)) (ha n).le (apply_nonneg _ _)).2
  let z (n : ℕ) : X →ᵤ V := UniformFun.ofFun (fun x ↦ w n x • g n x)
  have hsumApply (t : Finset ℕ) (x : X) :
      UniformFun.toFun (∑ n ∈ t, z n) x = ∑ n ∈ t, w n x • g n x := by
    let eval : (X →ᵤ V) →+ V :=
      { toFun := fun f ↦ UniformFun.toFun f x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact map_sum eval z t
  have hz : Summable z := by
    apply summable_iff_cauchySeq_finset.mpr
    rw [cauchySeq_finset_iff_sum_vanishing]
    intro S hS
    obtain ⟨N, hN, hNS⟩ := UniformFun.hasBasis_nhds_zero.mem_iff.mp hS
    obtain ⟨k, hk⟩ := hU.mem_iff.mp hN
    refine ⟨Finset.range k, fun t ht ↦ hNS ?_⟩
    intro x
    apply hk
    apply hball k
    rw [Seminorm.mem_ball_zero]
    have htx (n : ℕ) (hn : n ∈ t) : k ≤ n := by
      by_contra! h
      exact (Finset.disjoint_left.mp ht hn) (Finset.mem_range.mpr h)
    calc
      p k (UniformFun.toFun (∑ n ∈ t, z n) x) = p k (∑ n ∈ t, w n x • g n x) :=
        congrArg (p k) (hsumApply t x)
      _ ≤ ∑ n ∈ t, p k (w n x • g n x) :=
        Finset.le_sum_of_subadditive (p k) (map_zero _).le (map_add_le_add _) _ _
      _ ≤ ∑ n ∈ t, a n :=
        Finset.sum_le_sum fun n hn ↦ hterm k n x (htx n hn)
      _ ≤ ∑' n, a n := haSum.sum_le_tsum _ (fun n _ ↦ (ha n).le)
      _ < 1 := by rw [haTsum]; norm_num
  have hsumUniform : TendstoUniformly (fun t : Finset ℕ ↦ fun x ↦ ∑ n ∈ t, w n x • g n x)
      (UniformFun.toFun (∑' n, z n)) atTop := by
    have h := UniformFun.tendsto_iff_tendstoUniformly.mp hz.hasSum
    have heq : UniformFun.toFun ∘ (fun t : Finset ℕ ↦ ∑ n ∈ t, z n) =
        (fun t x ↦ ∑ n ∈ t, w n x • g n x) :=
      funext fun t ↦ funext fun x ↦ hsumApply t x
    rwa [heq] at h
  have hws (x : X) : Summable (fun n ↦ w n x) :=
    (haSum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hwle n x)).of_norm
  have hvs (x : X) : HasSum (fun n ↦ w n x • g n x) (UniformFun.toFun (∑' n, z n) x) :=
    hsumUniform.tendsto_at x
  have htotal (x : X) : 0 < ∑' n, w n x := (hws x).tsum_pos (fun n ↦ (hw n x).le) 0 (hw 0 x)
  let W (x : X) := ∑' n, w n x
  let b (x : X) := UniformFun.toFun (∑' n, z n) x
  have hW : Continuous W := continuous_tsum hwc haSum hwle
  have hb : Continuous b :=
    hsumUniform.continuous (.of_forall fun t ↦
      continuous_finsetSum _ fun n _ ↦ (hwc n).smul (g n).continuous)
  let f : C(X, V) := ⟨fun x ↦ (W x)⁻¹ • b x, (hW.inv₀ fun x ↦ (htotal x).ne').smul hb⟩
  have hf (x : X) : f x = (∑' n, w n x)⁻¹ • (∑' n, w n x • g n x) := by
    change (W x)⁻¹ • b x = _
    rw [(hvs x).tsum_eq]
  refine ⟨f, fun x ↦ ?_, fun x hA hint ↦ ?_⟩
  · rw [hf x]
    exact normalized_tsum_mem (hconv x).closure isClosed_closure (fun n ↦ hg n x)
      (fun n ↦ (hw n x).le) (hws x) (hvs x).summable (htotal x)
  · rw [hf x]
    exact normalized_tsum_mem_intrinsicInterior (hconv x) hA (fun n ↦ hg n x) hint
      (fun n ↦ hw n x) (hws x) (hvs x).summable

end Barycenters

/-- Let a paracompact Hausdorff space be a countable union of closed discrete
subsets. A lower hemicontinuous correspondence into a real Fréchet space with
nonempty convex fibers admits a continuous selection if each fiber is closed
or has closed affine span and nonempty relative interior. The selection takes
values in every nonempty relative interior whose affine span is closed.

The closed-subset extension in Michael's Theorem 3.2″ lets us meet the
relative-interior requirement on one discrete set at a time. -/
theorem exists_selection_of_closedDiscrete_cover
    {X V : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨
      IsClosed (affineSpan ℝ (F x) : Set V) ∧ (intrinsicInterior ℝ (F x)).Nonempty) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, IsClosed (affineSpan ℝ (F x) : Set V) →
        (intrinsicInterior ℝ (F x)).Nonempty → f x ∈ intrinsicInterior ℝ (F x) := by
  classical
  have hpoint (x : X) : ∃ z ∈ F x,
      (intrinsicInterior ℝ (F x)).Nonempty → z ∈ intrinsicInterior ℝ (F x) := by
    by_cases hint : (intrinsicInterior ℝ (F x)).Nonempty
    · obtain ⟨z, hz⟩ := hint
      exact ⟨z, intrinsicInterior_subset hz, fun _ ↦ hz⟩
    · obtain ⟨z, hz⟩ := hne x
      exact ⟨z, hz, fun h ↦ (hint h).elim⟩
  choose z hz hzi using hpoint
  have hstep (n : ℕ) : ∃ g : C(X, V), (∀ x, g x ∈ closure (F x)) ∧
      ∀ x ∈ K n, (intrinsicInterior ℝ (F x)).Nonempty → g x ∈ intrinsicInterior ℝ (F x) := by
    let : DiscreteTopology (K n) := (hK n).2.to_subtype
    let s : C(K n, V) := ⟨fun x ↦ z x, continuous_of_discreteTopology⟩
    obtain ⟨g, hg, heq⟩ := exists_continuous_selection_extend_frechet hF.closure
      (fun x ↦ (hne x).mono subset_closure) (fun _ ↦ isClosed_closure)
      (fun x ↦ (hconv x).closure) (hK n).1 (g := s) (fun x ↦ subset_closure (hz x))
    refine ⟨g, hg, fun x hx hi ↦ ?_⟩
    have hgz : g x = z x := DFunLike.congr_fun heq ⟨x, hx⟩
    exact hgz ▸ hzi x hi
  choose g hg hgi using hstep
  obtain ⟨f, hf, hfi⟩ := exists_barycenter_selection hconv hg
  have hint (x : X) (hA : IsClosed (affineSpan ℝ (F x) : Set V))
      (hi : (intrinsicInterior ℝ (F x)).Nonempty) : f x ∈ intrinsicInterior ℝ (F x) := by
    obtain ⟨n, hn⟩ : ∃ n, x ∈ K n := mem_iUnion.mp (hcover ▸ mem_univ x)
    exact hfi x hA ⟨n, hgi n x hn hi⟩
  refine ⟨f, fun x ↦ ?_, hint⟩
  rcases hvalues x with hclosed | ⟨hA, hi⟩
  · exact hclosed.closure_eq ▸ hf x
  · exact intrinsicInterior_subset (hint x hA hi)

/-- On a paracompact Hausdorff space covered by countably many closed
discrete subsets, a selection on any closed set extends for the
closed-or-relative-interior class of convex values. Off the prescribed
set the extension lies in every nonempty relative interior with closed
affine span. This combines the preceding theorem with Example 1.3*. -/
theorem exists_selection_extend_of_closedDiscrete_cover
    {X V : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨
      IsClosed (affineSpan ℝ (F x) : Set V) ∧ (intrinsicInterior ℝ (F x)).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, IsClosed (affineSpan ℝ (F x) : Set V) →
        (intrinsicInterior ℝ (F x)).Nonempty → f x ∈ intrinsicInterior ℝ (F x) := by
  let G := prescribeOn F A g
  have hG (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧
      (IsClosed (G x) ∨
        IsClosed (affineSpan ℝ (G x) : Set V) ∧ (intrinsicInterior ℝ (G x)).Nonempty) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, convex_singleton _, Or.inl isClosed_singleton⟩
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hconv x, hvalues x⟩
  obtain ⟨f, hf, hfi⟩ := exists_selection_of_closedDiscrete_cover hK hcover
    (lowerHemicontinuous_prescribeOn hF hA g.continuous hg)
    (fun x ↦ (hG x).1) (fun x ↦ (hG x).2.1) (fun x ↦ (hG x).2.2)
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun x ↦ ?_, ?_⟩
  · simpa only [ContinuousMap.restrict_apply, prescribeOn_of_mem x.property, mem_singleton_iff]
      using hf x
  · intro x hx
    simpa only [prescribeOn_of_notMem hx] using hfi x

/-- On a perfectly normal domain a lower hemicontinuous correspondence with
nonempty convex values in a separable real Fréchet space admits a continuous
selection if every nonclosed fiber has closed affine span and nonempty relative
interior. The selection lies in each nonempty relative interior with closed
affine span, including for closed fibers. -/
theorem exists_selection_of_closed_or_intrinsicInterior
    {X V : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨
      IsClosed (affineSpan ℝ (F x) : Set V) ∧ (intrinsicInterior ℝ (F x)).Nonempty) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      (∀ x, IsClosed (affineSpan ℝ (F x) : Set V) →
        (intrinsicInterior ℝ (F x)).Nonempty → f x ∈ intrinsicInterior ℝ (F x)) := by
  obtain ⟨g, hg, hdense⟩ := exists_seq_dense_selections (hF.closure)
    (fun x ↦ (hne x).mono subset_closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hconv x).closure)
  obtain ⟨f, hf, hbary⟩ := exists_barycenter_selection hconv hg
  have hrel (x : X) (hA : IsClosed (affineSpan ℝ (F x) : Set V))
      (hint : (intrinsicInterior ℝ (F x)).Nonempty) :
      f x ∈ intrinsicInterior ℝ (F x) :=
    hbary x hA (exists_mem_intrinsicInterior_of_dense hA hint (hdense x))
  refine ⟨f, fun x ↦ ?_, hrel⟩
  rcases hvalues x with hclosed | ⟨hA, hint⟩
  · exact hclosed.closure_eq ▸ hf x
  · exact intrinsicInterior_subset (hrel x hA hint)

/-- A countable family of selections of the original convex values can be
fiberwise dense even when some fibers are nonclosed. Every member of the
family can lie in all the nonempty relative interiors with closed affine span. -/
theorem exists_seq_dense_selections_of_closed_or_intrinsicInterior
    {X V : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨
      IsClosed (affineSpan ℝ (F x) : Set V) ∧ (intrinsicInterior ℝ (F x)).Nonempty) :
    ∃ f : ℕ → C(X, V), (∀ n x, f n x ∈ F x) ∧
      (∀ x, closure (range fun n ↦ f n x) = closure (F x)) ∧
      ∀ n x, IsClosed (affineSpan ℝ (F x) : Set V) →
        (intrinsicInterior ℝ (F x)).Nonempty → f n x ∈ intrinsicInterior ℝ (F x) := by
  obtain ⟨s, hs, hsi⟩ := exists_selection_of_closed_or_intrinsicInterior hF hne hconv hvalues
  obtain ⟨g, hg, hdense⟩ := exists_seq_dense_selections hF.closure
    (fun x ↦ (hne x).mono subset_closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hconv x).closure)
  let a (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)
  have ha (k : ℕ) : 0 < a k := pow_pos (by norm_num) _
  have ha' (k : ℕ) : 0 < 1 - a k :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
  let blend (n k : ℕ) : C(X, V) := ⟨fun x ↦ a k • s x + (1 - a k) • g n x,
    (continuous_const.smul s.continuous).add (continuous_const.smul (g n).continuous)⟩
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let f (m : ℕ) := blend (e m).1 (e m).2
  have hfi (m : ℕ) (x : X) (hA : IsClosed (affineSpan ℝ (F x) : Set V))
      (hint : (intrinsicInterior ℝ (F x)).Nonempty) : f m x ∈ intrinsicInterior ℝ (F x) := by
    have hgcl : g (e m).1 x ∈ intrinsicClosure ℝ (F x) := by
      rw [intrinsicClosure_eq_closure_inter_affineSpan]
      exact ⟨hg _ x, closure_minimal (subset_affineSpan ℝ (F x)) hA (hg _ x)⟩
    apply (hconv x).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (hsi x hA hint) hgcl
    exact ⟨a (e m).2, 1 - a (e m).2, ha _, ha' _, by ring, rfl⟩
  have hf (m : ℕ) (x : X) : f m x ∈ F x := by
    rcases hvalues x with hcl | ⟨hA, hint⟩
    · exact (hconv x) (hs x) (hcl.closure_eq ▸ hg _ x) (ha _).le (ha' _).le (by ring)
    · exact intrinsicInterior_subset (hfi m x hA hint)
  refine ⟨f, hf, fun x ↦ ?_, hfi⟩
  apply subset_antisymm (closure_mono (range_subset_iff.mpr fun m ↦ hf m x))
  rw [← hdense x]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨n, rfl⟩
  have ha₀ : Tendsto a atTop (𝓝 0) := by
    simpa only [a, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)).mul_const (1 / 2 : ℝ)
  have hlim : Tendsto (fun k ↦ blend n k x) atTop (𝓝 (g n x)) := by
    simpa [blend] using (ha₀.smul tendsto_const_nhds).add
      ((tendsto_const_nhds.sub ha₀).smul tendsto_const_nhds :
        Tendsto (fun k ↦ (1 - a k) • g n x) atTop (𝓝 ((1 - 0 : ℝ) • g n x)))
  apply isClosed_closure.mem_of_tendsto hlim
  exact Eventually.of_forall fun k ↦ subset_closure
    ⟨e.symm (n, k), by simp [f]⟩

/-- On a perfectly normal domain a lower hemicontinuous convex-valued
correspondence into a separable Fréchet space admits a continuous selection
when each nonempty fiber is closed or finite-dimensional. The selection
can be taken in the relative interior of every finite-dimensional fiber. -/
theorem exists_selection_of_closed_or_finiteDimensional
    {X V : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      (∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) := by
  have hrel (x : X) (hfin : FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
      IsClosed (affineSpan ℝ (F x) : Set V) ∧ (intrinsicInterior ℝ (F x)).Nonempty :=
    ⟨(affineSpan ℝ (F x)).isClosed_direction_iff.mp
        (affineSpan ℝ (F x)).direction.isClosed_of_finiteDimensional,
      intrinsicInterior_nonempty_of_finiteDimensional_direction (hconv x) (hne x)⟩
  obtain ⟨f, hf, hint⟩ :=
    exists_selection_of_closed_or_intrinsicInterior hF hne hconv (fun x ↦ (hvalues x).imp_right (hrel x))
  exact ⟨f, hf, fun x hfin ↦ hint x (hrel x hfin).1 (hrel x hfin).2⟩

private theorem lowerHemicontinuous_finite_power {X V ι : Type*}
    [TopologicalSpace X] [TopologicalSpace V] [Finite ι] {F : X → Set V}
    (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun x ↦ (univ : Set ι).pi (fun _ ↦ F x)) := by
  classical
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨p, hp, hpU⟩
  obtain ⟨B, hB, hBU⟩ := isOpen_pi_iff'.mp hU p hpU
  have hnear (i : ι) : ∀ᶠ y in 𝓝 x, (F y ∩ B i).Nonempty :=
    (lowerHemicontinuousAt_iff.mp (lowerHemicontinuous_iff.mp hF x))
      (B i) (hB i).1 ⟨p i, hp i (mem_univ i), (hB i).2⟩
  filter_upwards [eventually_all.mpr hnear] with y hy
  choose q hq using hy
  exact ⟨q, fun i _ ↦ (hq i).1, hBU fun i _ ↦ (hq i).2⟩

section ArbitraryFrechetTarget

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The set of parameters at which the fiber contains `n + 1` affinely
independent points. This also describes dimension thresholds for fibers of
infinite affine dimension. -/
@[expose] def affineDimensionAtLeast {X : Type*} (F : X → Set V) (n : ℕ) : Set X :=
  {x | ∃ p : Fin (n + 1) → V, AffineIndependent ℝ p ∧ range p ⊆ F x}

omit [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
private theorem affineDimensionAtLeast_zero {X : Type*} {F : X → Set V}
    (hne : ∀ x, (F x).Nonempty) : affineDimensionAtLeast F 0 = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨z, hz⟩ := hne x
  let p : Fin 1 → V := fun _ ↦ z
  exact ⟨p, affineIndependent_of_subsingleton ℝ p, range_subset_iff.mpr fun _ ↦ hz⟩

/-- A finite-dimensional affine subspace of a Hausdorff locally convex
space admits a continuous affine retraction. -/
private theorem exists_affineRetraction [LocallyConvexSpace ℝ V] {S : AffineSubspace ℝ V}
    [Nonempty S] [FiniteDimensional ℝ S.direction] (p : S) :
    ∃ R : V →ᴬ[ℝ] S, ∀ x : S, R x.val = x := by
  obtain ⟨r, hr⟩ := Submodule.ClosedComplemented.of_finiteDimensional S.direction
  let R : V →ᴬ[ℝ] S := (ContinuousAffineEquiv.vaddConst ℝ p).toContinuousAffineMap.comp
    (r.toContinuousAffineMap.comp (ContinuousAffineMap.id ℝ V - ContinuousAffineMap.const ℝ V p.val))
  refine ⟨R, fun x ↦ ?_⟩
  change r (x.val - p.val) +ᵥ p = x
  have h : r (x.val - p.val) = x -ᵥ p := hr (x -ᵥ p)
  rw [h, vsub_vadd]

/-- In a Hausdorff locally convex space, a finite affinely independent
tuple remains independent under small perturbations. Project continuously
onto its affine span and test independence in finite-dimensional coordinates. -/
private theorem isOpen_affineIndependent_of_locallyConvex [LocallyConvexSpace ℝ V]
    {ι : Type*} [Finite ι] [Nonempty ι] :
    IsOpen {p : ι → V | AffineIndependent ℝ p} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let S := affineSpan ℝ (range p)
  let q (i : ι) : S := ⟨p i, subset_affineSpan ℝ _ (mem_range_self i)⟩
  let p₀ := q (Classical.choice ‹Nonempty ι›)
  let : Nonempty S := ⟨p₀⟩
  let : FiniteDimensional ℝ S.direction := by
    dsimp [S]
    rw [direction_affineSpan]
    infer_instance
  obtain ⟨R, hR⟩ := exists_affineRetraction p₀
  let A := (affineSpanCoordinates p₀).symm
  let L := A.toContinuousAffineMap.comp R
  have hq : AffineIndependent ℝ q := AffineIndependent.of_comp S.subtype hp
  have hLp : AffineIndependent ℝ (L ∘ p) := by
    have heq : L ∘ p = A ∘ q := funext fun i ↦ congrArg A (hR (q i))
    rw [heq]
    exact A.toAffineEquiv.affineIndependent_iff.mpr hq
  have hcont : Continuous (fun a : ι → V ↦ L ∘ a) :=
    continuous_pi fun i ↦ L.continuous.comp (continuous_apply i)
  refine mem_of_superset ((isOpen_setOfPred_affineIndependent.preimage hcont).mem_nhds hLp) ?_
  intro a ha
  exact AffineIndependent.of_comp L.toAffineMap ha

/-- Affine coordinates on the span identify a simplex in a Hausdorff
topological vector space with a full-dimensional simplex. -/
private theorem centroid_mem_intrinsicInterior_simplex
    {n : ℕ} {p : Fin (n + 1) → V} (hp : AffineIndependent ℝ p) :
    Finset.univ.centroid ℝ p ∈ intrinsicInterior ℝ (convexHull ℝ (range p)) := by
  let S := affineSpan ℝ (range p)
  let q (i : Fin (n + 1)) : S := ⟨p i, subset_affineSpan ℝ _ (mem_range_self i)⟩
  let : Nonempty (range p) := ⟨⟨p 0, mem_range_self 0⟩⟩
  let : Nonempty S := ⟨q 0⟩
  let : FiniteDimensional ℝ S.direction := by
    dsimp [S]
    rw [direction_affineSpan]
    infer_instance
  let A := (affineSpanCoordinates (q 0)).symm
  have hq : AffineIndependent ℝ q := AffineIndependent.of_comp S.subtype hp
  have hQ : AffineIndependent ℝ (A ∘ q) := A.toAffineEquiv.affineIndependent_iff.mpr hq
  have hqr : range q = Subtype.val ⁻¹' range p := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_range_self i
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  have htop : affineSpan ℝ (range q) = ⊤ := by
    rw [hqr]
    exact affineSpan_coe_preimage_eq_top _
  have htop' : affineSpan ℝ (range (A ∘ q)) = ⊤ := by
    rw [range_comp]
    exact A.toAffineEquiv.toAffineMap.span_eq_top_of_surjective A.surjective htop
  let B : AffineBasis (Fin (n + 1)) ℝ _ := ⟨A ∘ q, hQ, htop'⟩
  have hb : Finset.univ.centroid ℝ (A ∘ q) ∈ interior (convexHull ℝ (range (A ∘ q))) :=
    B.centroid_mem_interior_convexHull
  let M := S.subtype.comp A.symm.toAffineEquiv.toAffineMap
  have hComp : M ∘ (A ∘ q) = p := by
    funext i
    change (A.symm (A (q i))).val = p i
    rw [A.symm_apply_apply]
  have hHull : A.symm '' convexHull ℝ (range (A ∘ q)) =
      (Subtype.val : S → V) ⁻¹' convexHull ℝ (range p) := by
    apply Subtype.val_injective.image_injective
    rw [← image_comp, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.mpr (convexHull_min (subset_affineSpan ℝ _) S.convex)]
    change M '' convexHull ℝ (range (A ∘ q)) = _
    rw [M.image_convexHull, ← range_comp, hComp]
  rw [intrinsicInterior, affineSpan_convexHull]
  refine ⟨A.symm (Finset.univ.centroid ℝ (A ∘ q)), ?_, ?_⟩
  · rw [← hHull]
    change A.symm.toHomeomorph _ ∈
      interior (A.symm.toHomeomorph '' convexHull ℝ (range (A ∘ q)))
    rw [← A.symm.toHomeomorph.image_interior]
    exact mem_image_of_mem _ hb
  · change M (Finset.univ.centroid ℝ (A ∘ q)) = Finset.univ.centroid ℝ p
    simpa only [Finset.centroid_def, hComp] using
      (Finset.univ.map_affineCombination (A ∘ q) _
        (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty) M)

variable [LocallyConvexSpace ℝ V] in
/-- The open affine-dimension strata are the hitting sets of the open set
of independent tuples in the finite power of the target. -/
theorem isOpen_affineDimensionAtLeast {X : Type*} [TopologicalSpace X]
    {F : X → Set V} (hF : LowerHemicontinuous F) (n : ℕ) :
    IsOpen (affineDimensionAtLeast F n) := by
  convert (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
    (lowerHemicontinuous_finite_power (ι := Fin (n + 1)) hF))
    _ isOpen_affineIndependent_of_locallyConvex using 1
  ext x
  change (∃ p : Fin (n + 1) → V, AffineIndependent ℝ p ∧ range p ⊆ F x) ↔ _
  simp only [mem_ofPred_eq, inter_nonempty_iff_exists_left, Set.mem_pi, mem_univ, true_implies,
    range_subset_iff, and_comm]

omit [T2Space V] in
private theorem intrinsicInterior_closure_of_closed_affineSpan {s : Set V}
    (hc : Convex ℝ s) (hA : IsClosed (affineSpan ℝ s : Set V))
    (hint : (intrinsicInterior ℝ s).Nonempty) :
    intrinsicInterior ℝ (closure s) = intrinsicInterior ℝ s := by
  have hsA : s ⊆ affineSpan ℝ s := subset_affineSpan ℝ s
  have hspan : affineSpan ℝ (closure s) = affineSpan ℝ s :=
    le_antisymm (affineSpan_le_of_subset_coe (closure_minimal hsA hA))
      (affineSpan_mono ℝ subset_closure)
  rw [intrinsicInterior, intrinsicInterior, hspan]
  let A := affineSpan ℝ s
  let S : Set A := Subtype.val ⁻¹' s
  have hclosure : closure S = Subtype.val ⁻¹' closure s := by
    change closure (Subtype.val ⁻¹' s : Set A) = _
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.mpr hsA]
  obtain ⟨p, hp⟩ := hint
  obtain ⟨q, hq, _⟩ := mem_intrinsicInterior.mp hp
  let q' : A := q
  let : Nonempty A := ⟨q'⟩
  let e := ContinuousAffineEquiv.vaddConst ℝ q'
  have hc' : Convex ℝ (e ⁻¹' S) :=
    hc.affine_preimage (A.subtype.comp e.toAffineEquiv.toAffineMap)
  have hint' : (interior (e ⁻¹' S)).Nonempty := by
    change (interior (e.toHomeomorph ⁻¹' S)).Nonempty
    rw [← e.toHomeomorph.image_symm, ← e.toHomeomorph.symm.image_interior, image_nonempty]
    exact ⟨q, hq⟩
  have heq := hc'.interior_closure_eq_interior_of_nonempty_interior hint'
  change interior (closure (e.toHomeomorph ⁻¹' S)) = interior (e.toHomeomorph ⁻¹' S) at heq
  simp only [← e.toHomeomorph.preimage_closure, ← e.toHomeomorph.preimage_interior] at heq
  rw [← hclosure, show interior (closure S) = interior S from
    e.toHomeomorph.surjective.preimage_injective heq]

omit [T2Space V] in
private theorem convex_intrinsicInterior {s : Set V} (hc : Convex ℝ s) :
    Convex ℝ (intrinsicInterior ℝ s) :=
  convex_iff_openSegment_subset.mpr fun _ hx _ hy ↦
    hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy))

omit [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
private theorem exists_spanning_affineTuple {s : Set V} (hne : s.Nonempty)
    [FiniteDimensional ℝ (affineSpan ℝ s).direction] :
    ∃ p : Fin (Module.finrank ℝ (affineSpan ℝ s).direction + 1) → V,
      AffineIndependent ℝ p ∧ range p ⊆ s := by
  classical
  have : FiniteDimensional ℝ (vectorSpan ℝ s) := by
    rw [← direction_affineSpan]
    infer_instance
  obtain ⟨t, ht, hspan, hi, hcard⟩ := exists_affineIndependent_of_finiteDimensional ℝ V s
  have htfin : FiniteDimensional ℝ (vectorSpan ℝ (range (Subtype.val : t → V))) := by
    rwa [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan]
  let : Finite t := (finiteDimensional_iff_finite ℝ hi).mp htfin
  let := Fintype.ofFinite t
  have hbot : affineSpan ℝ s ≠ ⊥ := fun h ↦ hne.ne_empty ((affineSpan_eq_bot ℝ).mp h)
  rw [AffineSubspace.finDim_eq_finrank hbot, WithBot.succ_natCast] at hcard
  have hcard' : Fintype.card t = Module.finrank ℝ (affineSpan ℝ s).direction + 1 := by
    rw [Set.fintypeCard_eq_ncard]
    exact_mod_cast hcard
  let e := Fintype.equivFinOfCardEq hcard'
  refine ⟨Subtype.val ∘ e.symm, hi.comp_embedding e.symm.toEmbedding, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ht (e.symm i).property

omit [T2Space V] in
private theorem centroid_mem_closure {s : Set V} (hc : Convex ℝ s)
    {n : ℕ} {p : Fin (n + 1) → V} (hp : range p ⊆ closure s) :
    Finset.univ.centroid ℝ p ∈ closure s := by
  apply convexHull_min hp hc.closure
  rw [Finset.centroid_def]
  exact affineCombination_mem_convexHull (fun i _ ↦ by
    rw [Finset.centroidWeights_apply]
    positivity) (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)

private theorem centroid_mem_relativeInterior {s : Set V} (hc : Convex ℝ s) (hne : s.Nonempty)
    [FiniteDimensional ℝ (affineSpan ℝ s).direction]
    {n : ℕ} {p : Fin (n + 1) → V} (hn : n = Module.finrank ℝ (affineSpan ℝ s).direction)
    (hp : range p ⊆ closure s) (hi : AffineIndependent ℝ p) :
    Finset.univ.centroid ℝ p ∈ intrinsicInterior ℝ s := by
  have hA := (affineSpan ℝ s).isClosed_direction_iff.mp
    (affineSpan ℝ s).direction.isClosed_of_finiteDimensional
  have hsub := closure_minimal (subset_affineSpan ℝ s) hA
  have hspan : affineSpan ℝ (range p) = affineSpan ℝ s :=
    hi.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      (affineSpan_le_of_subset_coe (hp.trans hsub)) (by simp [hn])
  have hspan' : affineSpan ℝ (convexHull ℝ (range p)) = affineSpan ℝ (closure s) := by
    rw [affineSpan_convexHull, hspan]
    exact le_antisymm (affineSpan_mono ℝ subset_closure) (affineSpan_le_of_subset_coe hsub)
  rw [← intrinsicInterior_closure_of_closed_affineSpan hc hA
    (intrinsicInterior_nonempty_of_finiteDimensional_direction hc hne)]
  exact TauCeti.intrinsicInterior_mono_of_affineSpan_eq (convexHull_min hp hc.closure)
    hspan' (centroid_mem_intrinsicInterior_simplex hi)

section LocallyConstantDimension

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
private theorem mem_intrinsicInterior_of_affineImage {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {s : Set V}
    [FiniteDimensional ℝ (affineSpan ℝ s).direction] (L : V →ᴬ[ℝ] W)
    (hrank : Module.finrank ℝ (affineSpan ℝ s).direction = Module.finrank ℝ W)
    {z : V} (hz : z ∈ affineSpan ℝ s) (hint : L z ∈ interior (L '' s)) :
    z ∈ intrinsicInterior ℝ s := by
  let S := affineSpan ℝ s
  have hmap : S.map L.toAffineMap = ⊤ := by
    rw [AffineSubspace.map_span]
    exact affineSpan_eq_top_of_nonempty_interior ⟨L z, interior_mono (subset_convexHull ℝ _) hint⟩
  have hdir : S.direction.map L.toAffineMap.linear = ⊤ := by
    rw [← AffineSubspace.map_direction, hmap, AffineSubspace.direction_top]
  let M : S.direction →ₗ[ℝ] W := L.toAffineMap.linear.comp S.direction.subtype
  have hsurj : Function.Surjective M := by
    intro y
    obtain ⟨a, ha, hea⟩ := Submodule.mem_map.mp
      (show y ∈ S.direction.map L.toAffineMap.linear from hdir.symm ▸ Submodule.mem_top)
    exact ⟨⟨a, ha⟩, hea⟩
  have hinj : Function.Injective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  have hinjOn : Set.InjOn L (S : Set V) := by
    intro a ha b hb heq
    let d : S.direction := ⟨a -ᵥ b, AffineSubspace.vsub_mem_direction ha hb⟩
    have hd : M d = M 0 := by
      change L.toAffineMap.linear (a -ᵥ b) = M 0
      rw [AffineMap.linear_apply_vsub, map_zero]
      exact vsub_eq_zero_iff_eq.mpr heq
    exact vsub_eq_zero_iff_eq.mp (congrArg Subtype.val (hinj hd))
  let U : Set S := (fun q : S ↦ L q.val) ⁻¹' interior (L '' s)
  have hU : IsOpen U := isOpen_interior.preimage (L.continuous.comp continuous_subtype_val)
  have hsub : U ⊆ (Subtype.val : S → V) ⁻¹' s := by
    intro q hq
    obtain ⟨y, hy, hqy⟩ := interior_subset (show L q.val ∈ interior (L '' s) from hq)
    change q.val ∈ s
    exact (hinjOn (subset_affineSpan ℝ s hy) q.property hqy) ▸ hy
  exact mem_intrinsicInterior.mpr ⟨⟨z, hz⟩, interior_maximal hsub hU hint, rfl⟩

variable {X : Type*} [TopologicalSpace X] [LocallyConvexSpace ℝ V] {F : X → Set V}

/-- For convex lower hemicontinuous fibers of locally constant finite affine
dimension, the relative-interior graph is open in the graph of the affine
spans. Near a given point of the relative interior, project to fixed affine
coordinates at its base point and use openness of finite-dimensional interiors. -/
theorem eventually_mem_intrinsicInterior_of_locallyConstant_finrank
    (hF : LowerHemicontinuous F) (hconv : ∀ x, Convex ℝ (F x))
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hrank : ∀ x, ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F y)).direction =
      Module.finrank ℝ (affineSpan ℝ (F x)).direction)
    {x : X} {z : V} (hz : z ∈ intrinsicInterior ℝ (F x)) :
    ∀ᶠ p : X × V in 𝓝 (x, z), p.2 ∈ affineSpan ℝ (F p.1) →
      p.2 ∈ intrinsicInterior ℝ (F p.1) := by
  let S := affineSpan ℝ (F x)
  let : FiniteDimensional ℝ S.direction := hfin x
  obtain ⟨o, ho, rfl⟩ := mem_intrinsicInterior.mp hz
  let : Nonempty S := ⟨o⟩
  let A := (affineSpanCoordinates o).symm
  obtain ⟨R, hR⟩ := exists_affineRetraction o
  let L := A.toContinuousAffineMap.comp R
  let G (y : X) := L '' F y
  have hG : LowerHemicontinuous G := lowerHemicontinuous_image_of_continuous L.continuous hF
  have hGc (y : X) : Convex ℝ (G y) := (hconv y).affine_image L.toAffineMap
  have himage : A.toHomeomorph '' ((Subtype.val : S → V) ⁻¹' F x) = G x := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, hq, congrArg A (hR q)⟩
    · rintro ⟨v, hv, rfl⟩
      let q : S := ⟨v, subset_affineSpan ℝ _ hv⟩
      exact ⟨q, hv, (congrArg A (hR q)).symm⟩
  have hi : L o.val ∈ interior (G x) := by
    rw [← himage, ← A.toHomeomorph.image_interior]
    exact ⟨o, ho, (congrArg A (hR o)).symm⟩
  let J (p : X × V) := (p.1, L p.2)
  have hJ : Continuous J := continuous_fst.prodMk (L.continuous.comp continuous_snd)
  have hOpen := hasOpenCGraph_interior_of_finiteDimensional hG hGc
  have hnear := hJ.continuousAt (x := (x, o.val)) (hOpen.mem_nhds hi)
  filter_upwards [hnear, continuous_fst.continuousAt (x := (x, o.val)) (hrank x)]
    with p hp hd hspan
  let := hfin p.1
  apply mem_intrinsicInterior_of_affineImage L _ hspan hp
  rw [Module.finrank_pi, Fintype.card_fin]
  exact hd

variable [T2Space X] [ParacompactSpace X] [FirstCountableTopology V] [CompleteSpace V]

/-- A continuous relative-interior selection prescribed on a closed subset
extends to a continuous relative-interior selection when the affine dimensions
of the fibers are finite and locally constant. -/
theorem exists_relativeInterior_selection_extend_of_locallyConstant_finrank
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hrank : ∀ x, ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F y)).direction =
      Module.finrank ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A,
      g x ∈ intrinsicInterior ℝ (F x.val)) :
    ∃ f : C(X, V), (∀ x, f x ∈ intrinsicInterior ℝ (F x)) ∧ f.restrict A = g := by
  classical
  have hclosed (x : X) : IsClosed (affineSpan ℝ (F x) : Set V) := by
    let := hfin x
    exact (affineSpan ℝ (F x)).isClosed_direction_iff.mp
      (affineSpan ℝ (F x)).direction.isClosed_of_finiteDimensional
  have hnear (k : C(X, V)) (hk : ∀ y, k y ∈ closure (F y)) {x : X}
      (hx : k x ∈ intrinsicInterior ℝ (F x)) :
      ∀ᶠ y in 𝓝 x, k y ∈ intrinsicInterior ℝ (F y) := by
    have h := eventually_mem_intrinsicInterior_of_locallyConstant_finrank hF hconv hfin hrank hx
    have hmap := (continuous_id.prodMk k.continuous).continuousAt (x := x)
    filter_upwards [hmap h] with y hy
    exact hy (closure_minimal (subset_affineSpan ℝ _) (hclosed y) (hk y))
  obtain ⟨g₀, hg₀, hrestrict⟩ := exists_continuous_selection_extend_frechet hF.closure
    (fun x ↦ (hne x).mono subset_closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hconv x).closure)
    hA (g := g) (fun x ↦ subset_closure (intrinsicInterior_subset (hg x)))
  have hEq (x : A) : g₀ x.val = g x := DFunLike.congr_fun hrestrict x
  let G (x : X) := if x ∈ A then {g₀ x} else intrinsicInterior ℝ (F x)
  have hGc (x : X) : Convex ℝ (G x) := by
    by_cases hx : x ∈ A
    · simp [G, hx]
    · simpa [G, hx] using convex_intrinsicInterior (hconv x)
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local hGc (fun x ↦ by
    by_cases hx : x ∈ A
    · have h : g₀ x ∈ intrinsicInterior ℝ (F x) := (hEq ⟨x, hx⟩).symm ▸ hg ⟨x, hx⟩
      refine ⟨{y | g₀ y ∈ intrinsicInterior ℝ (F y)}, hnear g₀ hg₀ h, g₀,
        g₀.continuous.continuousOn, fun y hy ↦ ?_⟩
      by_cases hyA : y ∈ A
      · simp [G, hyA]
      · simpa [G, hyA] using hy
    · let := hfin x
      obtain ⟨z, hz⟩ := intrinsicInterior_nonempty_of_finiteDimensional_direction (hconv x) (hne x)
      obtain ⟨k, hk, hkx⟩ := exists_selection_at_value hF.closure
        (fun y ↦ (hne y).mono subset_closure) (fun _ ↦ isClosed_closure)
        (fun y ↦ (hconv y).closure) (subset_closure (intrinsicInterior_subset hz))
      have h := hnear k hk (hkx.symm ▸ hz)
      refine ⟨Aᶜ ∩ {y | k y ∈ intrinsicInterior ℝ (F y)},
        inter_mem (hA.isOpen_compl.mem_nhds hx) h, k, k.continuous.continuousOn, fun y hy ↦ ?_⟩
      simpa [G, show y ∉ A from hy.1] using hy.2)
  have hfEq (x : A) : f x.val = g₀ x.val := by simpa [G, x.property] using hf x.val
  refine ⟨f, fun x ↦ ?_, ContinuousMap.ext fun x ↦ (hfEq x).trans (hEq x)⟩
  by_cases hx : x ∈ A
  · rw [hfEq ⟨x, hx⟩, hEq ⟨x, hx⟩]
    exact hg ⟨x, hx⟩
  · simpa [G, hx] using hf x

/-- Nonempty convex fibers of locally constant finite affine dimension
admit a continuous relative-interior selection. -/
theorem exists_relativeInterior_selection_of_locallyConstant_finrank
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hrank : ∀ x, ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F y)).direction =
      Module.finrank ℝ (affineSpan ℝ (F x)).direction) :
    ∃ f : C(X, V), ∀ x, f x ∈ intrinsicInterior ℝ (F x) := by
  obtain ⟨f, hf, -⟩ := exists_relativeInterior_selection_extend_of_locallyConstant_finrank
    hF hne hconv hfin hrank isClosed_empty (g := ContinuousMap.const _ 0) (fun x ↦ x.property.elim)
  exact ⟨f, hf⟩

/-- A selection prescribed on a closed zero set may take any value in the
original fiber. It extends with values in the relative interiors off the
zero set when the affine dimensions are finite and locally constant. -/
theorem exists_selection_extend_of_zeroSet_of_locallyConstant_finrank
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hrank : ∀ x, ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F y)).direction =
      Module.finrank ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (t : C(X, ℝ)) (hA : A = t ⁻¹' {0}) {g : C(A, V)}
    (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, f x ∈ intrinsicInterior ℝ (F x) := by
  obtain ⟨s, hs⟩ := exists_relativeInterior_selection_of_locallyConstant_finrank hF hne hconv hfin hrank
  have hAc : IsClosed A := hA ▸ isClosed_singleton.preimage t.continuous
  obtain ⟨r, hr, hrg⟩ := exists_continuous_selection_extend_frechet hF.closure
    (fun x ↦ (hne x).mono subset_closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hconv x).closure)
    hAc (g := g) (fun x ↦ subset_closure (hg x))
  let a (x : X) := min (1 / 2 : ℝ) |t x|
  have ha : Continuous a := continuous_const.min t.continuous.abs
  let f : C(X, V) := ⟨fun x ↦ a x • s x + (1 - a x) • r x,
    (ha.smul s.continuous).add ((continuous_const.sub ha).smul r.continuous)⟩
  have hEq (x : A) : f x.val = g x := by
    have hz : t x.val = 0 := mem_singleton_iff.mp (hA ▸ x.property)
    have ha₀ : a x.val = 0 := by simp [a, hz]
    change a x.val • s x.val + (1 - a x.val) • r x.val = g x
    simpa [ha₀] using DFunLike.congr_fun hrg x
  have hint (x : X) (hx : x ∉ A) : f x ∈ intrinsicInterior ℝ (F x) := by
    have hx₀ : t x ≠ 0 := fun heq ↦ hx (hA.symm ▸ mem_singleton_iff.mpr heq)
    have ha₀ : 0 < a x := lt_min (by positivity) (abs_pos.mpr hx₀)
    have ha₁ : 0 < 1 - a x := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    let := hfin x
    have hclosed := (affineSpan ℝ (F x)).isClosed_direction_iff.mp
      (affineSpan ℝ (F x)).direction.isClosed_of_finiteDimensional
    have hri : r x ∈ intrinsicClosure ℝ (F x) := by
      rw [intrinsicClosure_eq_closure_inter_affineSpan]
      exact ⟨hr x, closure_minimal (subset_affineSpan ℝ _) hclosed (hr x)⟩
    apply (hconv x).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior (hs x) hri
    exact ⟨a x, 1 - a x, ha₀, ha₁, add_sub_cancel _ _, rfl⟩
  refine ⟨f, fun x ↦ ?_, ContinuousMap.ext hEq, hint⟩
  by_cases hx : x ∈ A
  · exact (hEq ⟨x, hx⟩).symm ▸ hg ⟨x, hx⟩
  · exact intrinsicInterior_subset (hint x hx)

end LocallyConstantDimension

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [CompleteSpace V] [FirstCountableTopology V] [LocallyConvexSpace ℝ V] {F : X → Set V}

/-- At each finite-dimensional fiber, some member of a sequence of closure
selections reaches its relative interior. The members are obtained by
patching local simplex centroids on a closed covering of each dimension stratum. -/
private theorem exists_seq_visiting_relativeInterior (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F n)) :
    ∃ f : ℕ → C(X, V), (∀ m x, f m x ∈ closure (F x)) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        ∃ m, f m x ∈ intrinsicInterior ℝ (F x) := by
  classical
  let S := {g : C(X, V) // ∀ x, g x ∈ closure (F x)}
  have hpoint (x : X) (z : V) (hz : z ∈ closure (F x)) : ∃ g : S, g.val x = z := by
    obtain ⟨g, hg, heq⟩ := exists_selection_at_value hF.closure
      (fun y ↦ (hne y).mono subset_closure) (fun _ ↦ isClosed_closure)
      (fun y ↦ (hconv y).closure) hz
    exact ⟨⟨g, hg⟩, heq⟩
  obtain ⟨g₀, hg₀c, hg₀⟩ := hF.closure.exists_continuous_selection
    (fun x ↦ (hne x).mono subset_closure) (fun x ↦ (hconv x).closure)
    (fun _ ↦ isClosed_closure)
  let U (n : ℕ) (p : Fin (n + 1) → S) : Set X :=
    {x | AffineIndependent ℝ (fun i ↦ (p i).val x)}
  have hU (n : ℕ) (p : Fin (n + 1) → S) : IsOpen (U n p) :=
    isOpen_affineIndependent_of_locallyConvex.preimage (continuous_pi fun i ↦ (p i).val.continuous)
  choose K hKc hK using fun n ↦ isFσ_iff_eq_iUnion_nat.mp (hstrata n)
  have hcover (n k : ℕ) (x : X) (hx : x ∈ K n k) : ∃ p, x ∈ U n p := by
    have hx' : x ∈ affineDimensionAtLeast F n := hK n ▸ mem_iUnion.mpr ⟨k, hx⟩
    obtain ⟨p, hi, hp⟩ := hx'
    choose q hq using fun i ↦ hpoint x (p i) (subset_closure (hp (mem_range_self i)))
    exact ⟨q, by simpa [U, hq] using hi⟩
  let D (n : ℕ) (x : X) : Prop :=
    FiniteDimensional ℝ (affineSpan ℝ (F x)).direction ∧
      n = Module.finrank ℝ (affineSpan ℝ (F x)).direction
  have hpiece (n k : ℕ) : ∃ g : C(X, V), (∀ x, g x ∈ closure (F x)) ∧
      ∀ x ∈ K n k, D n x → g x ∈ intrinsicInterior ℝ (F x) := by
    let G (x : X) : Set V :=
      if x ∈ K n k ∧ D n x then intrinsicInterior ℝ (F x) else closure (F x)
    have hGc (x : X) : Convex ℝ (G x) := by
      dsimp only [G]
      split
      · exact convex_intrinsicInterior (hconv x)
      · exact (hconv x).closure
    obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local hGc (fun x ↦ by
      by_cases hx : x ∈ K n k
      · obtain ⟨p, hp⟩ := hcover n k x hx
        let c (y : X) := Finset.univ.centroid ℝ (fun i ↦ (p i).val y)
        have hw : ∑ i : Fin (n + 1), Finset.univ.centroidWeights ℝ i = (1 : ℝ) :=
          Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty
        have hc : Continuous c := by
          unfold c
          simp only [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
          exact continuous_finsetSum _ fun i _ ↦ continuous_const.smul (p i).val.continuous
        refine ⟨U n p, (hU n p).mem_nhds hp, c, hc.continuousOn, fun y hy ↦ ?_⟩
        have hpy : range (fun i ↦ (p i).val y) ⊆ closure (F y) :=
          range_subset_iff.mpr fun i ↦ (p i).property y
        dsimp only [G]
        split
        · rename_i h
          have := h.2.1
          exact centroid_mem_relativeInterior (hconv y) (hne y) h.2.2 hpy hy
        · exact centroid_mem_closure (hconv y) hpy
      · refine ⟨(K n k)ᶜ, (hKc n k).isOpen_compl.mem_nhds hx, g₀,
          hg₀c.continuousOn, fun y hy ↦ ?_⟩
        have hnot : ¬ (y ∈ K n k ∧ D n y) := fun h ↦ hy h.1
        simpa [G, hnot] using hg₀ y)
    refine ⟨g, fun x ↦ ?_, fun x hx hd ↦ ?_⟩
    · by_cases h : x ∈ K n k ∧ D n x
      · exact subset_closure (intrinsicInterior_subset (by simpa [G, h] using hg x))
      · simpa [G, h] using hg x
    · simpa [G, hx, hd] using hg x
  choose g hg hgi using hpiece
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun m ↦ g (e m).1 (e m).2, fun m ↦ hg (e m).1 (e m).2, fun x hfin ↦ ?_⟩
  let n := Module.finrank ℝ (affineSpan ℝ (F x)).direction
  obtain ⟨p, hi, hp⟩ := exists_spanning_affineTuple (hne x)
  have hxU : x ∈ affineDimensionAtLeast F n := ⟨p, hi, hp⟩
  have hxK : x ∈ ⋃ k, K n k := hK n ▸ hxU
  obtain ⟨k, hk⟩ := mem_iUnion.mp hxK
  refine ⟨e.symm (n, k), ?_⟩
  simpa only [e.apply_symm_apply] using hgi n k x hk ⟨hfin, rfl⟩

omit [T2Space X] [ParacompactSpace X] in
private theorem exists_selection_of_seq_visiting_relativeInterior
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    (∃ g : ℕ → C(X, V), (∀ m x, g m x ∈ closure (F x)) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        ∃ m, g m x ∈ intrinsicInterior ℝ (F x)) →
      ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
        ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
          f x ∈ intrinsicInterior ℝ (F x) := by
  rintro ⟨g, hg, hgi⟩
  obtain ⟨f, hf, hfi⟩ := exists_barycenter_selection hconv hg
  have hint (x : X) (hfin : FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
      f x ∈ intrinsicInterior ℝ (F x) :=
    hfi x ((affineSpan ℝ (F x)).isClosed_direction_iff.mp
      (affineSpan ℝ (F x)).direction.isClosed_of_finiteDimensional) (hgi x hfin)
  refine ⟨f, fun x ↦ ?_, hint⟩
  rcases hvalues x with hclosed | hfin
  · exact hclosed.closure_eq ▸ hf x
  · exact intrinsicInterior_subset (hint x hfin)

/-- The closed-or-finite-dimensional selection conclusion on paracompact
Hausdorff domains when each positive affine-dimension stratum is a countable
union of closed sets. The selection reaches each finite-dimensional relative
interior. -/
theorem exists_selection_of_closed_or_finiteDimensional_of_affineDimensionAtLeast_isFsigma
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1))) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  apply exists_selection_of_seq_visiting_relativeInterior hconv hvalues
  apply exists_seq_visiting_relativeInterior hF hne hconv
  intro n
  cases n with
  | zero =>
    rw [affineDimensionAtLeast_zero hne]
    exact IsFσ.univ
  | succ n => exact hstrata n

omit [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [CompleteSpace V]
  [FirstCountableTopology V] [LocallyConvexSpace ℝ V] in
/-- Prescribing singletons removes the prescribed set from every positive
affine-dimension stratum. -/
theorem affineDimensionAtLeast_prescribeOn_succ {A : Set X} {g : A → V} (n : ℕ) :
    affineDimensionAtLeast (prescribeOn F A g) (n + 1) = affineDimensionAtLeast F (n + 1) \ A := by
  ext x
  by_cases hx : x ∈ A
  · refine ⟨?_, fun h ↦ (h.2 hx).elim⟩
    rintro ⟨p, hi, hp⟩
    rw [prescribeOn_of_mem hx] at hp
    have heq (i : Fin (n + 1 + 1)) : p i = g ⟨x, hx⟩ := hp (mem_range_self i)
    exact (Fin.zero_ne_one (hi.injective ((heq 0).trans (heq 1).symm))).elim
  · change (∃ p : Fin (n + 1 + 1) → V, AffineIndependent ℝ p ∧
      range p ⊆ prescribeOn F A g x) ↔ _
    rw [prescribeOn_of_notMem hx]
    exact ⟨fun h ↦ ⟨h, hx⟩, And.left⟩

/-- A continuous selection on a closed subset extends when each positive
affine-dimension stratum outside that subset is a countable union of closed
sets in the domain. The extension takes relative-interior values at all
finite-dimensional fibers outside the prescribed subset. -/
theorem exists_selection_extend_of_closed_or_finiteDimensional_of_affineDimensionAtLeast_isFsigma
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  let G := prescribeOn F A g
  have hG (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧
      (IsClosed (G x) ∨ FiniteDimensional ℝ (affineSpan ℝ (G x)).direction) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, convex_singleton _, Or.inl isClosed_singleton⟩
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hconv x, hvalues x⟩
  obtain ⟨f, hf, hrel⟩ :=
    exists_selection_of_closed_or_finiteDimensional_of_affineDimensionAtLeast_isFsigma (F := G)
      (lowerHemicontinuous_prescribeOn hF hA g.continuous hg)
      (fun x ↦ (hG x).1) (fun x ↦ (hG x).2.1) (fun x ↦ (hG x).2.2)
      (fun n ↦ by
        change IsFσ (affineDimensionAtLeast (prescribeOn F A g) (n + 1))
        rw [affineDimensionAtLeast_prescribeOn_succ]
        exact hstrata n)
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun x ↦ ?_, ?_⟩
  · simpa only [G, prescribeOn_of_mem x.property, mem_singleton_iff, ContinuousMap.restrict_apply]
      using hf x.val
  · intro x hx hfin
    have heq : G x = F x := prescribeOn_of_notMem hx
    rw [← heq]
    exact hrel x (heq.symm ▸ hfin)

omit [T2Space X] [ParacompactSpace X] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
  [ContinuousSMul ℝ V] [CompleteSpace V] [FirstCountableTopology V] [LocallyConvexSpace ℝ V] in
private theorem exists_continuousMap_eqOn_discrete_closed_family {ι Y : Type*}
    [TopologicalSpace Y] {D : ι → Set X} (hD : IsDiscreteFamily D)
    (hDc : ∀ i, IsClosed (D i)) (g : ι → C(X, Y)) [Nonempty Y] :
    ∃ f : C((⋃ i, D i : Set X), Y), ∀ i (x : (⋃ j, D j : Set X)), x.val ∈ D i → f x = g i x := by
  classical
  let A := ⋃ i, D i
  let f (x : X) := if hx : x ∈ A then g (mem_iUnion.mp hx).choose x else Classical.arbitrary Y
  have hf (i : ι) (x : X) (hx : x ∈ D i) : f x = g i x := by
    have hxa : x ∈ A := mem_iUnion_of_mem i hx
    rw [show f x = g (mem_iUnion.mp hxa).choose x from dite_eq_left hxa]
    have hlabel : (mem_iUnion.mp hxa).choose = i := by
      by_contra hne
      exact (disjoint_left.mp (hD.pairwise_disjoint hne)) (mem_iUnion.mp hxa).choose_spec hx
    rw [hlabel]
  exact ⟨⟨fun x ↦ f x, continuousOn_iff_continuous_domRestrict.mp
    (hD.locallyFinite.continuousOn_iUnion hDc (fun i ↦
      (g i).continuous.continuousOn.congr (fun x hx ↦ hf i x hx)))⟩,
    fun i x hx ↦ hf i x hx⟩

omit [T2Space X] [ParacompactSpace X] [CompleteSpace V] in
/-- Witnessing each finite affine-dimension bound by a countable family of
continuous selections forces the strata to be Fσ. -/
theorem affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections
    (g : ℕ → C(X, V)) (hg : ∀ j x, g j x ∈ F x)
    (hw : ∀ n x, x ∈ affineDimensionAtLeast F n →
      ∃ p : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ g (p i) x))
    (n : ℕ) : IsFσ (affineDimensionAtLeast F n) := by
  let B : Set (Fin (n + 1) → V) := {p | AffineIndependent ℝ p}
  let : (𝓤 (Fin (n + 1) → V)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace (Fin (n + 1) → V) := pseudoMetrizableSpacePseudoMetric _
  have hBo : IsOpen B := isOpen_affineIndependent_of_locallyConvex
  have hB : IsFσ B := PaperLib.TopologicalSpace.isFσ_iff_isGδ_compl.mpr hBo.isClosed_compl.isGδ
  have heq : affineDimensionAtLeast F n =
      ⋃ p : Fin (n + 1) → ℕ, (fun x i ↦ g (p i) x) ⁻¹' B := by
    ext x
    refine ⟨fun hx ↦ mem_iUnion.mpr (hw n x hx), ?_⟩
    intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact ⟨fun i ↦ g (p i) x, hp, range_subset_iff.mpr fun i ↦ hg (p i) x⟩
  rw [heq]
  exact IsFσ.iUnion fun p ↦ hB.preimage (continuous_pi fun i ↦ (g (p i)).continuous)

/-- The affine-dimension strata of a lower hemicontinuous closed convex
correspondence are countable unions of closed sets exactly when a single
sequence of continuous selections witnesses every finite dimension bound.
This formulation also applies to infinite-dimensional fibers. -/
theorem affineDimensionAtLeast_isFsigma_iff_exists_seq_affineIndependent_selections
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∀ n, IsFσ (affineDimensionAtLeast F n)) ↔
      ∃ g : ℕ → C(X, V), (∀ j x, g j x ∈ F x) ∧
        ∀ n x, x ∈ affineDimensionAtLeast F n →
          ∃ p : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ g (p i) x) := by
  classical
  constructor
  · intro hstrata
    let S := {g : C(X, V) // ∀ x, g x ∈ F x}
    let I (n : ℕ) := Fin (n + 1) → S
    let U (n : ℕ) (p : I n) : Set X := {x | AffineIndependent ℝ (fun i ↦ (p i).val x)}
    have hU (n : ℕ) (p : I n) : IsOpen (U n p) :=
      isOpen_affineIndependent_of_locallyConvex.preimage (continuous_pi fun i ↦ (p i).val.continuous)
    have hcover (n : ℕ) : affineDimensionAtLeast F n ⊆ ⋃ p, U n p := by
      rintro x ⟨p, hp, hpF⟩
      have hpoint (i : Fin (n + 1)) : ∃ g : S, g.val x = p i := by
        obtain ⟨g, hg, heq⟩ := exists_selection_at_value hF hne hclosed hconv (hpF (mem_range_self i))
        exact ⟨⟨g, hg⟩, heq⟩
      choose q hq using hpoint
      exact mem_iUnion.mpr ⟨q, by simpa [U, hq] using hp⟩
    choose K hKc hK using fun n ↦ isFσ_iff_eq_iUnion_nat.mp (hstrata n)
    choose D hDc hDU hDd hDK using fun n k ↦
      exists_sigmaDiscrete_closed_refinement (hKc n k) (U n) (hU n)
        (fun x hx ↦ hcover n (hK n ▸ mem_iUnion_of_mem k hx))
    have hpiece (n k m : ℕ) (i : Fin (n + 1)) :
        ∃ g : S, ∀ p x, x ∈ D n k m p → g.val x = (p i).val x := by
      let A := ⋃ p, D n k m p
      have hA : IsClosed A := (hDd n k m).isClosed_iUnion (hDc n k m)
      obtain ⟨a, ha⟩ := exists_continuousMap_eqOn_discrete_closed_family
        (hDd n k m) (hDc n k m) (fun p ↦ (p i).val)
      have haF (x : A) : a x ∈ F x := by
        obtain ⟨p, hp⟩ := mem_iUnion.mp x.property
        rw [ha p x hp]
        exact (p i).property x
      obtain ⟨g, hg, heq⟩ := exists_continuous_selection_extend_frechet hF hne hclosed hconv hA haF
      refine ⟨⟨g, hg⟩, fun p x hx ↦ ?_⟩
      let x' : A := ⟨x, mem_iUnion_of_mem p hx⟩
      exact (DFunLike.congr_fun heq x').trans (ha p x' hx)
    choose g hg using hpiece
    obtain ⟨enumerate, henum⟩ := exists_surjective_nat (Σ n : ℕ, ℕ × ℕ × Fin (n + 1))
    let f (j : ℕ) : S := g (enumerate j).1 (enumerate j).2.1 (enumerate j).2.2.1 (enumerate j).2.2.2
    refine ⟨fun j ↦ (f j).val, fun j ↦ (f j).property, fun n x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hK n ▸ hx)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hDK n k hk)
    obtain ⟨p, hp⟩ := mem_iUnion.mp hm
    choose j hj using fun i : Fin (n + 1) ↦ henum ⟨n, k, m, i⟩
    have hfx (i : Fin (n + 1)) : (f (j i)).val x = (p i).val x := by
      dsimp only [f]
      rw [hj i]
      exact hg n k m i p x hp
    have hi : AffineIndependent ℝ (fun i ↦ (p i).val x) := hDU n k m p hp
    exact ⟨j, by simpa only [hfx] using hi⟩
  · rintro ⟨g, hg, hw⟩ n
    exact affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections g hg hw n

/-- The closed-or-finite-dimensional selection conclusion on a perfectly
normal paracompact Hausdorff domain for an arbitrary real Fréchet target.
The selection lies in the relative interior of every finite-dimensional fiber. -/
theorem exists_selection_of_closed_or_finiteDimensional_of_paracompactSpace
    [PerfectlyNormalSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) :=
  exists_selection_of_closed_or_finiteDimensional_of_affineDimensionAtLeast_isFsigma
    hF hne hconv hvalues fun n ↦ by
      obtain ⟨K, hKc, hK⟩ := exists_closed_nat_cover_of_isOpen (isOpen_affineDimensionAtLeast hF (n + 1))
      exact isFσ_iff_eq_iUnion_nat.mpr ⟨K, hKc, hK.symm⟩

end ArbitraryFrechetTarget

section AffineDimension

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
  [UniformSpace V] [IsUniformAddGroup V] [T2Space V] [ContinuousSMul ℝ V]
  [LocallyConvexSpace ℝ V] {F : X → Set V}

omit [TopologicalSpace X] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
/-- On a nonempty finite-dimensional fiber, the independent-tuple test is
equivalent to the integer affine dimension bound. -/
theorem mem_affineDimensionAtLeast_iff_le_finrank {x : X} {n : ℕ} (hne : (F x).Nonempty)
    [FiniteDimensional ℝ (affineSpan ℝ (F x)).direction] :
    x ∈ affineDimensionAtLeast F n ↔ n ≤ Module.finrank ℝ (affineSpan ℝ (F x)).direction := by
  constructor
  · rintro ⟨p, hi, hp⟩
    have hspan : vectorSpan ℝ (range p) ≤ (affineSpan ℝ (F x)).direction := by
      rw [direction_affineSpan]
      exact vectorSpan_mono ℝ hp
    rw [← hi.finrank_vectorSpan (Fintype.card_fin (n + 1))]
    exact Submodule.finrank_mono hspan
  · intro h
    obtain ⟨p, hi, hp⟩ := exists_spanning_affineTuple hne
    let e := Fin.castLEEmb (Nat.succ_le_succ h)
    exact ⟨p ∘ e, hi.comp_embedding e, (range_comp_subset_range _ _).trans hp⟩

/-- For closed convex fibers of finite affine dimension, countable closed
covers of the dimension strata are exactly the condition for a sequence of
continuous selections to span every fiber affinely. -/
theorem affineDimensionAtLeast_isFsigma_iff_exists_seq_affineSpanning_selections
    [T2Space X] [ParacompactSpace X] [FirstCountableTopology V] [CompleteSpace V]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    (∀ n, IsFσ (affineDimensionAtLeast F (n + 1))) ↔
      ∃ g : ℕ → C(X, V), (∀ j x, g j x ∈ F x) ∧
        ∀ x, affineSpan ℝ (range fun j ↦ g j x) = affineSpan ℝ (F x) := by
  classical
  have htest := affineDimensionAtLeast_isFsigma_iff_exists_seq_affineIndependent_selections
    hF hne hclosed hconv
  constructor
  · intro hstrata
    have hstrata' (n : ℕ) : IsFσ (affineDimensionAtLeast F n) := by
      cases n with
      | zero =>
        rw [affineDimensionAtLeast_zero hne]
        exact IsFσ.univ
      | succ n => exact hstrata n
    obtain ⟨g, hg, htuple⟩ := htest.mp hstrata'
    refine ⟨g, hg, fun x ↦ ?_⟩
    let := hfin x
    let n := Module.finrank ℝ (affineSpan ℝ (F x)).direction
    have hx : x ∈ affineDimensionAtLeast F n :=
      (mem_affineDimensionAtLeast_iff_le_finrank (hne x)).mpr le_rfl
    obtain ⟨p, hp⟩ := htuple n x hx
    have hsub : range (fun i ↦ g (p i) x) ⊆ range (fun j ↦ g j x) :=
      range_subset_iff.mpr fun i ↦ mem_range_self (p i)
    have hle := affineSpan_mono ℝ (range_subset_iff.mpr fun j ↦ hg j x)
    have heq := hp.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      ((affineSpan_mono ℝ hsub).trans hle) (Fintype.card_fin (n + 1))
    exact le_antisymm hle (heq ▸ affineSpan_mono ℝ hsub)
  · rintro ⟨g, hg, hspan⟩ n
    apply htest.mpr _ (n + 1)
    refine ⟨g, hg, fun m x hx ↦ ?_⟩
    let G (y : X) := range fun i ↦ g i y
    let := hfin x
    let : FiniteDimensional ℝ (affineSpan ℝ (G x)).direction := hspan x ▸ hfin x
    have hm := (mem_affineDimensionAtLeast_iff_le_finrank (hne x)).mp hx
    have hG : x ∈ affineDimensionAtLeast G m :=
      (mem_affineDimensionAtLeast_iff_le_finrank (range_nonempty _)).mpr (hspan x ▸ hm)
    obtain ⟨p, hp, hpG⟩ := hG
    choose j hj using fun i ↦ hpG (mem_range_self i)
    exact ⟨j, by simpa only [hj] using hp⟩

/-- For nonempty fibers of finite affine dimension, lower hemicontinuity
prevents a decrease in affine dimension near any given base point. -/
theorem eventually_finrank_affineSpan_ge (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty)
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) (x : X) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F x)).direction ≤
      Module.finrank ℝ (affineSpan ℝ (F y)).direction := by
  let := hfin x
  let n := Module.finrank ℝ (affineSpan ℝ (F x)).direction
  have hx : x ∈ affineDimensionAtLeast F n :=
    (mem_affineDimensionAtLeast_iff_le_finrank (hne x)).mpr le_rfl
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ affineDimensionAtLeast F n :=
    (isOpen_affineDimensionAtLeast hF n).mem_nhds hx
  exact hnear.mono fun y hy ↦
    haveI := hfin y
    (mem_affineDimensionAtLeast_iff_le_finrank (hne y)).mp hy

/-- The affine dimension of a lower hemicontinuous correspondence with
nonempty finite-dimensional fibers is lower semicontinuous. -/
theorem lowerSemicontinuous_finrank_affineSpan (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty)
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    LowerSemicontinuous (fun x ↦ Module.finrank ℝ (affineSpan ℝ (F x)).direction) := by
  intro x n hn
  exact (eventually_finrank_affineSpan_ge hF hne hfin x).mono fun _ hy ↦ hn.trans_le hy

/-- Upper semicontinuity of the finite affine dimension is equivalent to
the local constancy condition in the relative-interior selection theorem. -/
theorem upperSemicontinuous_finrank_affineSpan_iff (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty)
    (hfin : ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    UpperSemicontinuous (fun x ↦ Module.finrank ℝ (affineSpan ℝ (F x)).direction) ↔
      ∀ x, ∀ᶠ y in 𝓝 x, Module.finrank ℝ (affineSpan ℝ (F y)).direction =
        Module.finrank ℝ (affineSpan ℝ (F x)).direction := by
  constructor
  · intro h x
    let n := Module.finrank ℝ (affineSpan ℝ (F x)).direction
    filter_upwards [h x (n + 1) (Nat.lt_succ_self n), eventually_finrank_affineSpan_ge hF hne hfin x]
      with y hy hxy
    exact le_antisymm (Nat.lt_succ_iff.mp hy) hxy
  · intro h x n hn
    filter_upwards [h x] with y hy
    change Module.finrank ℝ (affineSpan ℝ (F y)).direction < n
    rw [hy]
    exact hn

end AffineDimension

section SeparableClosures

/-- Cover a closed part of an open set by a locally finite family. Each
member lies in an open convex set whose closure still lies in the open set. -/
private theorem locallyFinite_convex_neighborhoods {P : Type v}
    [AddCommGroup P] [Module ℝ P] [UniformSpace P] [IsUniformAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P] [FirstCountableTopology P]
    {D L : Set P} (hD : IsOpen D) (hL : IsClosed L) (hLD : L ⊆ D) :
    ∃ (J : Type v) (W B : J → Set P), (∀ j, IsOpen (W j)) ∧ LocallyFinite W ∧
      L ⊆ ⋃ j, W j ∧ ∀ j, W j ⊆ B j ∧ IsOpen (B j) ∧ Convex ℝ (B j) ∧ closure (B j) ⊆ D := by
  let : (𝓤 P).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace P := pseudoMetrizableSpacePseudoMetric P
  have hB (p : D) : ∃ B : Set P, p.val ∈ B ∧ IsOpen B ∧ Convex ℝ B ∧ closure B ⊆ D := by
    obtain ⟨O, ⟨hpO, hO⟩, hOD⟩ := (closed_nhds_basis p.val).mem_iff.mp (hD.mem_nhds p.property)
    obtain ⟨C, ⟨hC, hCc⟩, hCO⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) p.val).mem_iff.mp hpO
    exact ⟨interior C, mem_interior_iff_mem_nhds.mpr hC, isOpen_interior, hCc.interior,
      (closure_minimal (interior_subset.trans hCO) hO).trans hOD⟩
  choose B hpB hBo hBc hBD using hB
  let O : Option D → Set P := fun j ↦ j.elim Lᶜ B
  have hOo : ∀ j, IsOpen (O j) := fun j ↦ by cases j <;> simp [O, hL.isOpen_compl, hBo]
  have hOc : ⋃ j, O j = univ := iUnion_eq_univ_iff.mpr fun p ↦ by
    by_cases hp : p ∈ L
    · exact ⟨some ⟨p, hLD hp⟩, hpB ⟨p, hLD hp⟩⟩
    · exact ⟨none, hp⟩
  obtain ⟨R, hRo, hRc, hRf, hRO⟩ := precise_refinement O hOo hOc
  refine ⟨D, fun j ↦ R (some j), B, fun j ↦ hRo _, hRf.comp_injective (Option.some_injective D),
    ?_, fun j ↦ ⟨hRO _, hBo j, hBc j, hBD j⟩⟩
  intro p hp
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hRc p
  cases j with
  | none => exact (hRO none hj hp).elim
  | some j => exact mem_iUnion_of_mem j hj

variable {X : Type u} {V : Type v} [TopologicalSpace X]
  [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
  {F : X → Set V}

/-- Obtain a countable family of continuous tuples in the fiber closures
that witnesses one dimension bound. A locally finite family of convex
neighborhoods of independent tuples gives point-finite or point-countable
hitting covers. Refine each layer into discrete closed pieces so that the
tuples can be prescribed together without losing affine independence. -/
private theorem exists_seq_independentTuples_of_coverRefinements [NormalSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (closure (F x))))
    (n : ℕ)
    (hcover : ∀ (U : ℕ → Set X), (∀ m, IsOpen (U m)) →
      affineDimensionAtLeast F n ⊆ ⋃ m, U m →
      ∃ K : ℕ → ℕ → Set X, (∀ m k, IsClosed (K m k)) ∧
        (∀ m k, K m k ⊆ U m) ∧ affineDimensionAtLeast F n ⊆ ⋃ m, ⋃ k, K m k) :
    ∃ q : ℕ → C(X, Fin (n + 1) → V), (∀ m x i, q m x i ∈ closure (F x)) ∧
      ∀ x ∈ affineDimensionAtLeast F n, ∃ m, AffineIndependent ℝ (q m x) := by
  classical
  let P := Fin (n + 1) → V
  let Q (x : X) : Set P := univ.pi fun _ ↦ closure (F x)
  let D : Set P := {p | AffineIndependent ℝ p}
  have hQo : LowerHemicontinuous Q := lowerHemicontinuous_finite_power hF.closure
  have hQc (x : X) : IsClosed (Q x) := isClosed_set_pi fun _ _ ↦ isClosed_closure
  have hQconv (x : X) : Convex ℝ (Q x) := convex_pi fun _ _ ↦ (hconv x).closure
  have hQne (x : X) : (Q x).Nonempty :=
    (hne x).elim fun z hz ↦ ⟨fun _ ↦ z, fun _ _ ↦ subset_closure hz⟩
  have hQcompact (hcompact : ∀ x, IsCompact (closure (F x))) (x : X) : IsCompact (Q x) :=
    isCompact_univ_pi fun _ ↦ hcompact x
  have hQsep (hsep : ∀ x, IsSeparable (closure (F x))) (x : X) : IsSeparable (Q x) :=
    IsSeparable.univ_pi fun _ ↦ hsep x
  have hDo : IsOpen D := isOpen_affineIndependent_of_locallyConvex
  let : (𝓤 P).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace P := pseudoMetrizableSpacePseudoMetric P
  obtain ⟨L, hLc, hLD⟩ := exists_closed_nat_cover_of_isOpen hDo
  choose J W B hWo hWf hLW hB using fun m ↦
    locallyFinite_convex_neighborhoods hDo (hLc m)
      (fun p hp ↦ hLD ▸ mem_iUnion_of_mem m hp)
  let U (m : ℕ) (j : J m) : Set X := {x | (Q x ∩ W m j).Nonempty}
  have hU (m : ℕ) (j : J m) : IsOpen (U m j) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hQo _ (hWo m j)
  have hcovered : affineDimensionAtLeast F n ⊆ ⋃ m, ⋃ j, U m j := by
    rintro x ⟨p, hp, hpF⟩
    have hpQ : p ∈ Q x := fun i _ ↦ subset_closure (hpF (mem_range_self i))
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hLD.symm ▸ (show p ∈ D from hp))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hLW m hm)
    exact mem_iUnion_of_mem m (mem_iUnion_of_mem j ⟨p, hpQ, hj⟩)
  obtain ⟨K, hKc, hKU, hKcover⟩ :=
    hcover (fun m ↦ ⋃ j, U m j) (fun m ↦ isOpen_iUnion (hU m)) hcovered
  have hstep (m k : ℕ) :
      ∃ q : ℕ → C(X, P), (∀ l x, q l x ∈ Q x) ∧
        ∀ x ∈ K m k, ∃ l, AffineIndependent ℝ (q l x) := by
    let O : Option (J m) → Set X := fun j ↦ j.elim (K m k)ᶜ (U m)
    have hOo : ∀ j, IsOpen (O j) := fun j ↦ by cases j <;> simp [O, (hKc m k).isOpen_compl, hU m]
    have hOc : ⋃ j, O j = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
      by_cases hx : x ∈ K m k
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hKU m k hx)
        exact ⟨some j, hj⟩
      · exact ⟨none, hx⟩
    have hOsub (x : X) : {j | x ∈ O j} ⊆ insert none (Option.some '' {j | x ∈ U m j}) := by
      intro j hj
      cases j with
      | none => exact mem_insert _ _
      | some j => exact mem_insert_of_mem _ (mem_image_of_mem _ hj)
    have hR : ∃ R : Option (J m) → Set X, (∀ j, IsOpen (R j)) ∧ (⋃ j, R j) = univ ∧
        LocallyFinite R ∧ ∀ j, R j ⊆ O j := by
      rcases hrefine with ⟨hX, hcompact⟩ | ⟨hX, hsep⟩
      · apply hX _ O hOo hOc
        intro x
        have hUf : {j | x ∈ U m j}.Finite :=
          ((hWf m).finite_nonempty_inter_compact (hQcompact hcompact x)).subset fun j hj ↦
            show (W m j ∩ Q x).Nonempty from inter_comm (Q x) (W m j) ▸ hj
        exact ((hUf.image Option.some).insert none).subset (hOsub x)
      · apply hX _ O hOo hOc
        intro x
        have hUs : {j | x ∈ U m j}.Countable :=
          countable_hit_of_isSeparable (hWf m) (hWo m) (hQsep hsep x)
        exact ((hUs.image Option.some).insert none).mono (hOsub x)
    obtain ⟨R, hRo, hRc, hRf, hRO⟩ := hR
    obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ R
      hRo hRf (ge_of_eq hRc)
    obtain ⟨S, hSc, hSR, hSd, hScover⟩ :=
      exists_sigmaDiscrete_closed_cover_of_partitionOfUnity p (U := fun j ↦ tsupport (p j))
        (fun _ ↦ subset_rfl)
    have hExtend {A : Set X} (hA : IsClosed A) {a : C(A, P)} (ha : ∀ x : A, a x ∈ Q x) :
        ∃ q : C(X, P), (∀ x, q x ∈ Q x) ∧ q.restrict A = a := by
      rcases hrefine with ⟨hX, hcompact⟩ | ⟨hX, hsep⟩
      · exact exists_selection_extend_compact_of_pointFiniteCoverRefinements
          hX hQo hQne hQconv (hQcompact hcompact) hA ha
      · exact exists_selection_extend_of_value_property
          (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S ∧ IsClosed S ∧ IsSeparable S)
          (fun _ z ↦ ⟨singleton_nonempty z, convex_singleton z, isClosed_singleton,
            (countable_singleton z).isSeparable⟩)
          (fun G hG h ↦ exists_selection_of_pointCountableCoverRefinements hX hG
            (fun x ↦ (h x).1) (fun x ↦ (h x).2.1)
            (fun x ↦ (h x).2.2.1) (fun x ↦ (h x).2.2.2))
          hQo (fun x ↦ ⟨hQne x, hQconv x, hQc x, hQsep hsep x⟩) hA ha
    have hlocal (j : Option (J m)) :
        ∃ q : C(X, P), (∀ x, q x ∈ Q x) ∧
          ∀ l x, x ∈ S l j → x ∈ K m k → AffineIndependent ℝ (q x) := by
      cases j with
      | none =>
        let a : C((∅ : Set X), P) := ContinuousMap.const _ 0
        obtain ⟨q, hq, _⟩ := hExtend isClosed_empty (a := a) (fun x ↦ x.property.elim)
        exact ⟨q, hq, fun l x hx hKx ↦ (hRO none (hp none (hSR l none hx)) hKx).elim⟩
      | some j =>
        have hmeet (x : X) (hx : x ∈ tsupport (p (some j))) : (Q x ∩ B m j).Nonempty :=
          ((hRO (some j) (hp (some j) hx)) : (Q x ∩ W m j).Nonempty).mono
            (inter_subset_inter_right _ (hB m j).1)
        have hq : ∃ q : C(X, P), (∀ x, q x ∈ Q x) ∧
            ∀ x ∈ tsupport (p (some j)), q x ∈ closure (B m j) := by
          rcases hrefine with ⟨hX, hcompact⟩ | ⟨hX, hsep⟩
          · exact exists_selection_mem_closure_on_closed_of_isCompact hX hQo hQne
              (hQcompact hcompact) hQconv
              (isClosed_tsupport (p (some j))) (.const (hB m j).2.1) (fun _ ↦ (hB m j).2.2.1) hmeet
          · exact exists_selection_mem_closure_on_closed_of_separableFibers hX hQo hQne
              hQc hQconv (hQsep hsep)
              (isClosed_tsupport (p (some j))) (.const (hB m j).2.1) (fun _ ↦ (hB m j).2.2.1) hmeet
        obtain ⟨q, hq, hqB⟩ := hq
        -- Refine into the supports so that the local tuple constraint applies.
        refine ⟨q, hq, fun l x hx _ ↦ ?_⟩
        exact (hB m j).2.2.2 (hqB x (hSR l (some j) hx))
    choose q hq hqi using hlocal
    have hLayer (l : ℕ) : ∃ q' : C(X, P), (∀ x, q' x ∈ Q x) ∧
        ∀ x ∈ K m k, x ∈ ⋃ j, S l j → AffineIndependent ℝ (q' x) := by
      obtain ⟨a, ha⟩ := exists_continuousMap_eqOn_discrete_closed_family
        (hSd l) (hSc l) q
      obtain ⟨q', hq', heq⟩ := hExtend ((hSd l).isClosed_iUnion (hSc l)) (a := a) (fun x ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
        rw [ha j x hj]
        exact hq j x)
      refine ⟨q', hq', fun x hx hxS ↦ ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxS
      have he : q' x = q j x :=
        (DFunLike.congr_fun heq ⟨x, hxS⟩).trans (ha j ⟨x, hxS⟩ hj)
      rw [he]
      exact hqi j l x hj hx
    choose f hf hfi using hLayer
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    obtain ⟨l, hl⟩ := iUnion_eq_univ_iff.mp hScover x
    exact ⟨l, hfi l x hx hl⟩
  choose q hq hqi using hstep
  obtain ⟨enumerate, hEnum⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun j ↦ q (enumerate j).1 (enumerate j).2.1 (enumerate j).2.2,
    fun j x i ↦ hq _ _ _ x i (mem_univ i), fun x hx ↦ ?_⟩
  obtain ⟨m, k, hk⟩ := mem_iUnion₂.mp (hKcover hx)
  obtain ⟨l, hl⟩ := hqi m k x hk
  obtain ⟨j, hj⟩ := hEnum (m, k, l)
  exact ⟨j, by simpa only [hj] using hl⟩

omit [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V] in
/-- Take centroids of the independent tuples in the fiber closures. A full
dimensional tuple in a finite-dimensional fiber has its centroid in the
relative interior of the original fiber. -/
private theorem exists_seq_visiting_relativeInterior_of_independentTuples
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hTuple : ∀ n, ∃ q : ℕ → C(X, Fin (n + 1) → V),
      (∀ m x i, q m x i ∈ closure (F x)) ∧
      ∀ x ∈ affineDimensionAtLeast F n, ∃ m, AffineIndependent ℝ (q m x)) :
    ∃ f : ℕ → C(X, V), (∀ m x, f m x ∈ closure (F x)) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        ∃ m, f m x ∈ intrinsicInterior ℝ (F x) := by
  choose q hq hqIndependent using hTuple
  let a (n m : ℕ) : C(X, V) := ⟨fun x ↦ Finset.univ.centroid ℝ (q n m x), by
    have hw := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ
      (Finset.univ_nonempty (α := Fin (n + 1)))
    simp only [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.smul
      ((continuous_apply i).comp (q n m).continuous)⟩
  let e := Nat.pairEquiv.symm
  refine ⟨fun j ↦ a (e j).1 (e j).2, fun j x ↦
    centroid_mem_closure (hconv x) (range_subset_iff.mpr (hq (e j).1 (e j).2 x)), ?_⟩
  intro x hfin
  let := hfin
  let n := Module.finrank ℝ (affineSpan ℝ (F x)).direction
  have hx : x ∈ affineDimensionAtLeast F n :=
    (mem_affineDimensionAtLeast_iff_le_finrank (hne x)).mpr le_rfl
  obtain ⟨m, hm⟩ := hqIndependent n x hx
  exact ⟨e.symm (n, m), by
    simpa only [e.apply_symm_apply, a, ContinuousMap.coe_mk] using
      centroid_mem_relativeInterior (hconv x) (hne x) rfl (range_subset_iff.mpr (hq n m x)) hm⟩

private theorem exists_seq_visiting_relativeInterior_of_coverRefinements [NormalSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (closure (F x))))
    (hcover : ∀ n (U : ℕ → Set X), (∀ m, IsOpen (U m)) →
      affineDimensionAtLeast F n ⊆ ⋃ m, U m →
      ∃ K : ℕ → ℕ → Set X, (∀ m k, IsClosed (K m k)) ∧
        (∀ m k, K m k ⊆ U m) ∧ affineDimensionAtLeast F n ⊆ ⋃ m, ⋃ k, K m k) :
    ∃ f : ℕ → C(X, V), (∀ m x, f m x ∈ closure (F x)) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        ∃ m, f m x ∈ intrinsicInterior ℝ (F x) :=
  exists_seq_visiting_relativeInterior_of_independentTuples hne hconv fun n ↦
    exists_seq_independentTuples_of_coverRefinements hF hne hconv hrefine n (hcover n)

/-- On a perfectly normal space each member of a countable open cover
can be covered in turn by countably many closed sets. -/
private theorem countable_closed_refinement_of_perfectlyNormal [PerfectlyNormalSpace X]
    {S : Set X} (U : ℕ → Set X) (hU : ∀ m, IsOpen (U m)) (hS : S ⊆ ⋃ m, U m) :
    ∃ K : ℕ → ℕ → Set X, (∀ m k, IsClosed (K m k)) ∧ (∀ m k, K m k ⊆ U m) ∧
      S ⊆ ⋃ m, ⋃ k, K m k := by
  choose K hKc hK using fun m ↦ exists_closed_nat_cover_of_isOpen (hU m)
  refine ⟨K, hKc, fun m k x hx ↦ hK m ▸ mem_iUnion_of_mem k hx, ?_⟩
  simpa only [hK] using hS

/-- Even without perfect normality, a countable open cover of an Fσ
set admits a countable closed refinement in a normal countably
paracompact space. Shrink the cover separately over each closed piece. -/
private theorem countable_closed_refinement_of_isFsigma [NormalSpace X] [CountablyParacompactSpace X]
    {ι : Type*} [Countable ι] {S : Set X} (hS : IsFσ S)
    (U : ι → Set X) (hU : ∀ m, IsOpen (U m)) (hcover : S ⊆ ⋃ m, U m) :
    ∃ K : ι → ℕ → Set X, (∀ m k, IsClosed (K m k)) ∧ (∀ m k, K m k ⊆ U m) ∧
      S ⊆ ⋃ m, ⋃ k, K m k := by
  obtain ⟨A, hAc, hA⟩ := isFσ_iff_eq_iUnion_nat.mp hS
  have hrefine (k : ℕ) : ∃ B : ι → Set X, (∀ m, IsClosed (B m)) ∧
      (∀ m, B m ⊆ U m) ∧ A k ⊆ ⋃ m, B m := by
    obtain ⟨R, hRo, hRc, hRf, hRU⟩ := CountablyParacompactSpace.precise_refinement_set
      (hAc k) U hU (fun x hx ↦ hcover (hA ▸ mem_iUnion_of_mem k hx))
    obtain ⟨T, hTc, hT, hTR⟩ := exists_subset_iUnion_closed_subset (hAc k) hRo
      (fun x _ ↦ hRf.point_finite x) hRc
    exact ⟨T, hT, fun m ↦ (hTR m).trans (hRU m), hTc⟩
  choose B hBc hBU hBA using hrefine
  refine ⟨fun m k ↦ B k m, fun m k ↦ hBc k m, fun m k ↦ hBU k m, ?_⟩
  rw [hA]
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hBA k hk)
  exact mem_iUnion₂.mpr ⟨m, k, hm⟩

/-- For mixed compact-closure fibers, locally finite refinements of
point-finite covers suffice in the finite-dimensional selection theorem
on a perfectly normal domain, for any real Fréchet target. -/
theorem exists_selection_of_compactClosures_of_closed_or_finiteDimensional
    [PerfectlyNormalSpace X]
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcompact : ∀ x, IsCompact (closure (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) :=
  exists_selection_of_seq_visiting_relativeInterior hconv hvalues
    (exists_seq_visiting_relativeInterior_of_coverRefinements hF hne hconv
      (Or.inl ⟨hX, hcompact⟩) fun _ ↦ countable_closed_refinement_of_perfectlyNormal)

/-- The mixed closed or finite-dimensional convex selection theorem with
separable fibers in arbitrary real Fréchet targets. The source need only be
perfectly normal and admit locally finite refinements of point-countable
open covers. -/
theorem exists_selection_of_separableFibers_of_closed_or_finiteDimensional
    [PerfectlyNormalSpace X]
    (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hsep : ∀ x, IsSeparable (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) :=
  exists_selection_of_seq_visiting_relativeInterior hconv hvalues
    (exists_seq_visiting_relativeInterior_of_coverRefinements hF hne hconv
      (Or.inr ⟨hX, fun x ↦ (hsep x).closure⟩)
      fun _ ↦ countable_closed_refinement_of_perfectlyNormal)

/-- The mixed selection conclusion of §3 on a normal countably paracompact
domain when the positive affine-dimension strata are Fσ. Compact closures
need locally finite refinements of point-finite covers. Separable closures
need locally finite refinements of point-countable covers. -/
theorem exists_relativeInterior_selection_of_fsigma_strata_of_coverRefinements
    [NormalSpace X] [CountablyParacompactSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1))) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  have hstrata' : ∀ n, IsFσ (affineDimensionAtLeast F n) := by
    intro n
    cases n with
    | zero => simpa only [affineDimensionAtLeast_zero hne] using (IsFσ.univ : IsFσ (univ : Set X))
    | succ n => exact hstrata n
  exact exists_selection_of_seq_visiting_relativeInterior hconv hvalues
    (exists_seq_visiting_relativeInterior_of_coverRefinements hF hne hconv
      (hrefine.imp id fun ⟨hX, hsep⟩ ↦ ⟨hX, fun x ↦ (hsep x).closure⟩)
      fun n ↦ countable_closed_refinement_of_isFsigma (hstrata' n))

/-- In a separable target a countable family of globally continuous tuples
can witness a fixed finite dimension bound at every point of its Fσ stratum. -/
private theorem exists_seq_independentTuples_of_fsigma_stratum
    [NormalSpace X] [CountablyParacompactSpace X] [SeparableSpace V]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (n : ℕ) (hstratum : IsFσ (affineDimensionAtLeast F n)) :
    ∃ q : ℕ → C(X, Fin (n + 1) → V), (∀ m x i, q m x i ∈ closure (F x)) ∧
      ∀ x ∈ affineDimensionAtLeast F n, ∃ m, AffineIndependent ℝ (q m x) := by
  classical
  let P := Fin (n + 1) → V
  let Q (x : X) : Set P := univ.pi fun _ ↦ closure (F x)
  let D : Set P := {p | AffineIndependent ℝ p}
  have hQ : LowerHemicontinuous Q := lowerHemicontinuous_finite_power hF.closure
  have hQne (x : X) : (Q x).Nonempty :=
    (hne x).elim fun z hz ↦ ⟨fun _ ↦ z, fun _ _ ↦ subset_closure hz⟩
  have hDc : IsOpen D := isOpen_affineIndependent_of_locallyConvex
  obtain ⟨B, hBo, hBc, hBasis⟩ := exists_seq_open_convex_basis (E := P)
  let W (m : ℕ × ℕ) : Set P := if closure (B m) ⊆ D then B m else ∅
  have hWo (m : ℕ × ℕ) : IsOpen (W m) := by
    by_cases h : closure (B m) ⊆ D <;> simp [W, h, hBo]
  have hWc (m : ℕ × ℕ) : Convex ℝ (W m) := by
    by_cases h : closure (B m) ⊆ D <;> simp [W, h, hBc, convex_empty]
  have hWD (m : ℕ × ℕ) : closure (W m) ⊆ D := by
    by_cases h : closure (B m) ⊆ D <;> simp [W, h]
  let U (m : ℕ × ℕ) : Set X := {x | (Q x ∩ W m).Nonempty}
  have hU (m : ℕ × ℕ) : IsOpen (U m) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hQ _ (hWo m)
  have hcover : affineDimensionAtLeast F n ⊆ ⋃ m, U m := by
    rintro x ⟨p, hp, hpF⟩
    obtain ⟨m, hm, hc⟩ := hBasis D hDc p hp
    exact mem_iUnion_of_mem m ⟨p, (fun i _ ↦ subset_closure (hpF (mem_range_self i))),
      show p ∈ W m by simpa only [W, ite_eq_left hc] using hm⟩
  obtain ⟨K, hKc, hKU, hcoverK⟩ := countable_closed_refinement_of_isFsigma hstratum U hU hcover
  choose g hg hgW using fun m k ↦
    exists_selection_mem_closure_on_closed_of_countablyParacompactSpace hQ hQne
      (fun _ ↦ isClosed_set_pi fun _ _ ↦ isClosed_closure)
      (fun x ↦ convex_pi fun _ _ ↦ (hconv x).closure)
      (hKc m k) (.const (hWo m)) (fun _ ↦ hWc m) (fun x hx ↦ hKU m k hx)
  obtain ⟨enumerate, hEnum⟩ := exists_surjective_nat ((ℕ × ℕ) × ℕ)
  refine ⟨fun j ↦ g (enumerate j).1 (enumerate j).2, fun j x i ↦ hg _ _ x i (mem_univ i), ?_⟩
  intro x hx
  obtain ⟨m, k, hk⟩ := mem_iUnion₂.mp (hcoverK hx)
  obtain ⟨j, hj⟩ := hEnum (m, k)
  exact ⟨j, by simpa only [hj, D, Set.mem_ofPred_eq] using hWD m (hgW m k x hk)⟩

/-- On normal countably paracompact domains, the finite-dimensional
selection result with Fσ dimension strata holds in any separable real
Fréchet target. Only countable open covers enter the tuple construction. -/
theorem exists_relativeInterior_selection_of_fsigma_strata_of_separableSpace
    [NormalSpace X] [CountablyParacompactSpace X] [SeparableSpace V]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1))) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧
      ∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  have hstrata' : ∀ n, IsFσ (affineDimensionAtLeast F n) := by
    intro n
    cases n with
    | zero => simpa only [affineDimensionAtLeast_zero hne] using (IsFσ.univ : IsFσ (univ : Set X))
    | succ n => exact hstrata n
  exact exists_selection_of_seq_visiting_relativeInterior hconv hvalues
    (exists_seq_visiting_relativeInterior_of_independentTuples hne hconv fun n ↦
      exists_seq_independentTuples_of_fsigma_stratum hF hne hconv n (hstrata' n))

/-- Moving all vertices half-way toward one relative-interior selection
puts each vertex in the original fiber and preserves affine independence. -/
private theorem exists_seq_affineIndependent_mixedSelections_of_independentTuples
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    (hTuple : ∀ n, ∃ q : ℕ → C(X, Fin (n + 1) → V),
      (∀ m x i, q m x i ∈ closure (F x)) ∧
      ∀ x ∈ affineDimensionAtLeast F n, ∃ m, AffineIndependent ℝ (q m x)) :
    ∃ g : ℕ → C(X, V), (∀ j x, g j x ∈ F x) ∧
      (∀ j x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        g j x ∈ intrinsicInterior ℝ (F x)) ∧
      ∀ n x, x ∈ affineDimensionAtLeast F n →
        ∃ p : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ g (p i) x) := by
  obtain ⟨f, hf, hfi⟩ := exists_selection_of_seq_visiting_relativeInterior hconv hvalues
    (exists_seq_visiting_relativeInterior_of_independentTuples hne hconv hTuple)
  choose q hq hw using hTuple
  have hmidInterior (x : X) (z : V) (hz : z ∈ closure (F x))
      (hfin : FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
      (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • f x ∈ intrinsicInterior ℝ (F x) := by
    let := hfin
    have hspan : IsClosed (↑(affineSpan ℝ (F x)) : Set V) :=
      (affineSpan ℝ (F x)).isClosed_direction_iff.mp
        (affineSpan ℝ (F x)).direction.isClosed_of_finiteDimensional
    have hz' : z ∈ intrinsicClosure ℝ (F x) := by
      rw [intrinsicClosure_eq_closure_inter_affineSpan]
      exact ⟨hz, closure_minimal (subset_affineSpan ℝ _) hspan hz⟩
    exact (hconv x).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (hfi x hfin) hz' ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, add_comm _ _⟩
  have hmid (x : X) (z : V) (hz : z ∈ closure (F x)) :
      (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • f x ∈ F x := by
    rcases hvalues x with hc | hfin
    · exact hconv x (hc.closure_eq ▸ hz) (hf x) (by norm_num) (by norm_num) (by norm_num)
    · exact intrinsicInterior_subset (hmidInterior x z hz hfin)
  let g (n m : ℕ) (i : Fin (n + 1)) : C(X, V) :=
    ⟨fun x ↦ (1 / 2 : ℝ) • q n m x i + (1 / 2 : ℝ) • f x,
      (continuous_const.smul ((continuous_apply i).comp (q n m).continuous)).add
        (continuous_const.smul f.continuous)⟩
  obtain ⟨enumerate, hEnum⟩ := exists_surjective_nat (Σ n : ℕ, ℕ × Fin (n + 1))
  refine ⟨fun j ↦ g (enumerate j).1 (enumerate j).2.1 (enumerate j).2.2,
    fun j x ↦ hmid x _ (hq (enumerate j).1 (enumerate j).2.1 x (enumerate j).2.2),
    fun j x hfin ↦ hmidInterior x _ (hq (enumerate j).1 (enumerate j).2.1 x (enumerate j).2.2) hfin, ?_⟩
  intro n x hx
  obtain ⟨m, hm⟩ := hw n x hx
  choose index hIndex using fun i : Fin (n + 1) ↦ hEnum ⟨n, m, i⟩
  let T : V →ᵃ[ℝ] V := (1 / 2 : ℝ) • AffineMap.id ℝ V +
    AffineMap.const ℝ V ((1 / 2 : ℝ) • f x)
  have hT : Function.Injective T := fun y z hyz ↦ by
    change (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • f x = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • f x at hyz
    exact smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_right_cancel hyz)
  have heq (i : Fin (n + 1)) :
      g (enumerate (index i)).1 (enumerate (index i)).2.1 (enumerate (index i)).2.2 x =
        T (q n m x i) := by
    rw [hIndex]
    rfl
  refine ⟨index, ?_⟩
  simp only [heq]
  change AffineIndependent ℝ (T ∘ q n m x)
  exact hm.map' T hT

/-- For mixed closed or finite-dimensional convex fibers in a separable
Fréchet target, a countable family of selections witnesses every finite
affine-dimension bound exactly when the strata are Fσ. -/
theorem affineDimensionAtLeast_isFsigma_iff_exists_seq_affineIndependent_mixedSelections
    [NormalSpace X] [CountablyParacompactSpace X] [SeparableSpace V]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    (∀ n, IsFσ (affineDimensionAtLeast F n)) ↔
      ∃ g : ℕ → C(X, V), (∀ j x, g j x ∈ F x) ∧
        ∀ n x, x ∈ affineDimensionAtLeast F n →
          ∃ p : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ g (p i) x) := by
  constructor
  · intro hstrata
    obtain ⟨g, hg, _, hw⟩ :=
      exists_seq_affineIndependent_mixedSelections_of_independentTuples hne hconv hvalues fun n ↦
        exists_seq_independentTuples_of_fsigma_stratum hF hne hconv n (hstrata n)
    exact ⟨g, hg, hw⟩
  · rintro ⟨g, hg, hw⟩
    exact affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections g hg hw

/-- The Fσ condition characterizes the existence of countably many
selections witnessing every finite affine-dimension bound, even for
nonseparable Fréchet targets. The domain is normal and countably paracompact.
With locally finite refinements of point-finite covers, all fiber closures
are required to be compact. With locally finite refinements of point-countable
covers, all fibers are required to be separable. Each fiber is nonempty,
convex, and either closed or finite-dimensional. The witnesses can all be
chosen in the relative interiors of the finite-dimensional fibers. -/
theorem affineDimensionAtLeast_isFsigma_iff_exists_seq_relativeInteriorSelections_of_coverRefinements
    [NormalSpace X] [CountablyParacompactSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
    (∀ n, IsFσ (affineDimensionAtLeast F n)) ↔
      ∃ g : ℕ → C(X, V), (∀ j x, g j x ∈ F x) ∧
        (∀ j x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
          g j x ∈ intrinsicInterior ℝ (F x)) ∧
        ∀ n x, x ∈ affineDimensionAtLeast F n →
          ∃ p : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ g (p i) x) := by
  constructor
  · intro hstrata
    exact exists_seq_affineIndependent_mixedSelections_of_independentTuples hne hconv hvalues fun n ↦
      exists_seq_independentTuples_of_coverRefinements hF hne hconv
        (hrefine.imp id fun ⟨hX, hsep⟩ ↦ ⟨hX, fun x ↦ (hsep x).closure⟩)
        n (countable_closed_refinement_of_isFsigma (hstrata n))
  · rintro ⟨g, hg, _, hw⟩
    exact affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections g hg hw

/-- Relative form of the countable affine-dimension test. On a normal
countably paracompact domain, under the compact-closure or separable-fiber
cover hypotheses, every positive stratum off a closed set is Fσ if and only
if one countable family extending the same prescription witnesses every
positive dimension bound off that set. All selections can lie in the
relative interiors of the finite-dimensional fibers off the closed set. -/
theorem affineDimensionAtLeast_sdiff_isFsigma_iff_exists_seq_relativeInteriorExtensions
    [NormalSpace X] [CountablyParacompactSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x) :
    (∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) ↔
      ∃ f : ℕ → C(X, V), (∀ j x, f j x ∈ F x) ∧ (∀ j, (f j).restrict A = g) ∧
        (∀ j x, x ∉ A → FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
          f j x ∈ intrinsicInterior ℝ (F x)) ∧
        ∀ n x, x ∈ affineDimensionAtLeast F (n + 1) \ A →
          ∃ p : Fin (n + 1 + 1) → ℕ, AffineIndependent ℝ (fun i ↦ f (p i) x) := by
  let G := prescribeOn F A g
  have hG (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧
      (IsClosed (G x) ∨ FiniteDimensional ℝ (affineSpan ℝ (G x)).direction) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, convex_singleton _, Or.inl isClosed_singleton⟩
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hconv x, hvalues x⟩
  have hStratum (n : ℕ) : affineDimensionAtLeast G (n + 1) = affineDimensionAtLeast F (n + 1) \ A :=
    affineDimensionAtLeast_prescribeOn_succ n
  constructor
  · intro hstrata
    have hRefineG : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (G x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (G x)) := by
      rcases hrefine with ⟨hX, hcompact⟩ | ⟨hX, hsep⟩
      · exact Or.inl ⟨hX, fun x ↦
          ((hcompact x).of_isClosed_subset isClosed_closure
            (closure_mono (prescribeOn_subset hg x)))⟩
      · refine Or.inr ⟨hX, fun x ↦ ?_⟩
        by_cases hx : x ∈ A
        · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
          exact (countable_singleton _).isSeparable
        · simpa only [G, prescribeOn_of_notMem hx] using hsep x
    have hAllStrata : ∀ n, IsFσ (affineDimensionAtLeast G n)
      | 0 => by
        rw [affineDimensionAtLeast_zero (fun x ↦ (hG x).1)]
        exact IsFσ.univ
      | n + 1 => hStratum n ▸ hstrata n
    obtain ⟨f, hf, hi, hw⟩ :=
      (affineDimensionAtLeast_isFsigma_iff_exists_seq_relativeInteriorSelections_of_coverRefinements
        (lowerHemicontinuous_prescribeOn hF hA g.continuous hg) (fun x ↦ (hG x).1)
        (fun x ↦ (hG x).2.1) hRefineG (fun x ↦ (hG x).2.2)).mp hAllStrata
    refine ⟨f, fun j x ↦ prescribeOn_subset hg x (hf j x), fun j ↦ ContinuousMap.ext fun a ↦ ?_,
      fun j x hx hfin ↦ ?_, fun n x hx ↦ hw (n + 1) x ((hStratum n).symm ▸ hx)⟩
    · simpa only [G, ContinuousMap.restrict_apply, prescribeOn_of_mem a.property, mem_singleton_iff]
        using hf j a.val
    · have hGx : G x = F x := prescribeOn_of_notMem hx
      have hGfin : FiniteDimensional ℝ (affineSpan ℝ (G x)).direction := hGx.symm ▸ hfin
      have hint : f j x ∈ intrinsicInterior ℝ (G x) := hi j x hGfin
      exact hGx ▸ hint
  · rintro ⟨f, hf, hfg, _, hw⟩ n
    have hfG (j : ℕ) (x : X) : f j x ∈ G x := by
      by_cases hx : x ∈ A
      · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
        exact mem_singleton_iff.mpr (DFunLike.congr_fun (hfg j) ⟨x, hx⟩)
      · simpa only [G, prescribeOn_of_notMem hx] using hf j x
    rw [← hStratum n]
    apply affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections f hfG
    intro d x hx
    cases d with
    | zero =>
      change ∃ p : Fin 1 → ℕ, AffineIndependent ℝ (fun i ↦ f (p i) x)
      exact ⟨fun _ ↦ 0, affineIndependent_of_subsingleton ℝ _⟩
    | succ d => exact hw d x (hStratum d ▸ hx)

end SeparableClosures

/-- For finite-dimensional real targets, allowing arbitrary convex fibers
whose positive affine-dimension strata are Fσ gives an exact selection
characterization of normality and countable paracompactness. -/
theorem countablyParacompactNormal_iff_hasFiniteDimensionalFsigmaStrataSelections
    (X : Type*) [TopologicalSpace X] :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (F : X → Set W), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ n, IsFσ (affineDimensionAtLeast F (n + 1))) →
        ∃ f : C(X, W), ∀ x, f x ∈ intrinsicInterior ℝ (F x) := by
  constructor
  · rintro ⟨hN, hP⟩ W _ _ _ F hF hne hconv hstrata
    obtain ⟨f, _, hf⟩ := exists_relativeInterior_selection_of_fsigma_strata_of_separableSpace
      hF hne hconv (fun _ ↦ Or.inr inferInstance) hstrata
    exact ⟨f, fun x ↦ hf x inferInstance⟩
  · intro hselect
    refine (countablyParacompactNormal_iff_hasFiniteDimensionalOpenConvexSelections X).mpr ?_
    intro W _ _ _ F hF hne hconv hopen
    have hdim (x : X) : Module.finrank ℝ (affineSpan ℝ (F x)).direction = Module.finrank ℝ W := by
      rw [(hopen x).affineSpan_eq_top (hne x), AffineSubspace.direction_top, finrank_top]
    have hstrata (n : ℕ) : IsFσ (affineDimensionAtLeast F (n + 1)) := by
      have heq : affineDimensionAtLeast F (n + 1) = {x | n + 1 ≤ Module.finrank ℝ W} := by
        ext x
        rw [mem_affineDimensionAtLeast_iff_le_finrank (hne x), hdim]
        rfl
      rw [heq]
      by_cases h : n + 1 ≤ Module.finrank ℝ W
      · simpa only [h, ofPred_true] using (IsFσ.univ : IsFσ (univ : Set X))
      · simpa only [h, ofPred_false] using (IsFσ.empty : IsFσ (∅ : Set X))
    obtain ⟨f, hf⟩ := hselect W F hF hne hconv hstrata
    exact ⟨f, fun x ↦ intrinsicInterior_subset (hf x)⟩

/-- Michael's finite-dimensional selection theorem with no closure or
full-dimensionality hypotheses on the nonempty convex values. -/
theorem exists_relativeInterior_selection_of_finiteDimensional [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ intrinsicInterior ℝ (F x) := by
  obtain ⟨f, _, hf⟩ := exists_selection_of_closed_or_finiteDimensional hF hne hconv
    (fun _ ↦ Or.inr inferInstance)
  exact ⟨f, fun x ↦ hf x inferInstance⟩

private theorem exists_selection_extend_of_closed_or_finiteDimensional_of_select
    {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [T1Space V]
    [AddCommGroup V] [Module ℝ V] {P : Set V → Prop}
    (hP : ∀ z, P {z})
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hPvalues : ∀ x, P (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x)
    (select : let G := prescribeOn F A g
      LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) → (∀ x, P (G x)) →
      (∀ x, IsClosed (G x) ∨ FiniteDimensional ℝ (affineSpan ℝ (G x)).direction) →
      ∃ f : C(X, V), (∀ x, f x ∈ G x) ∧
        ∀ x, FiniteDimensional ℝ (affineSpan ℝ (G x)).direction →
          f x ∈ intrinsicInterior ℝ (G x)) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) := by
  let G := prescribeOn F A g
  have hG (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧ P (G x) ∧
      (IsClosed (G x) ∨ FiniteDimensional ℝ (affineSpan ℝ (G x)).direction) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, convex_singleton _, hP _, Or.inl isClosed_singleton⟩
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hconv x, hPvalues x, hvalues x⟩
  obtain ⟨f, hf, hrel⟩ := select
    (lowerHemicontinuous_prescribeOn hF hA g.continuous hg)
    (fun x ↦ (hG x).1) (fun x ↦ (hG x).2.1) (fun x ↦ (hG x).2.2.1) (fun x ↦ (hG x).2.2.2)
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun x ↦ ?_, ?_⟩
  · simpa only [G, prescribeOn_of_mem x.property, mem_singleton_iff,
      ContinuousMap.restrict_apply] using hf x.val
  · intro x hx hfin
    have heq : G x = F x := prescribeOn_of_notMem hx
    rw [← heq]
    exact hrel x (show FiniteDimensional ℝ (affineSpan ℝ (G x)).direction from heq.symm ▸ hfin)

/-- A prescribed continuous selection on a closed set extends for the
closed-or-finite-dimensional class of convex fibers. Off the prescribed
set, the extension can take values in each finite-dimensional relative interior. -/
theorem exists_selection_extend_of_closed_or_finiteDimensional
    {X V : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) :=
  exists_selection_extend_of_closed_or_finiteDimensional_of_select
    (P := fun _ ↦ True) (fun _ ↦ trivial)
    hF hne hconv (fun _ ↦ trivial) hvalues hA hg
    (fun hG hne' hconv' _ ↦ exists_selection_of_closed_or_finiteDimensional hG hne' hconv')

/-- Closed-set prescription for closed or finite-dimensional fibers in arbitrary
real Fréchet targets, on perfectly normal paracompact Hausdorff domains. -/
theorem exists_selection_extend_of_closed_or_finiteDimensional_of_paracompactSpace
    {X V : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) :=
  exists_selection_extend_of_closed_or_finiteDimensional_of_select
    (P := fun _ ↦ True) (fun _ ↦ trivial)
    hF hne hconv (fun _ ↦ trivial) hvalues hA hg
    (fun hG hne' hconv' _ ↦
      exists_selection_of_closed_or_finiteDimensional_of_paracompactSpace hG hne' hconv')

/-- The compact-closure mixed selection theorem retains a prescription on
an arbitrary closed subset, with relative-interior selection elsewhere. -/
theorem exists_selection_extend_of_compactClosures_of_closed_or_finiteDimensional
    {X : Type u} {V : Type v} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcompact : ∀ x, IsCompact (closure (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) :=
  exists_selection_extend_of_closed_or_finiteDimensional_of_select
    (P := fun S ↦ IsCompact (closure S)) (fun _ ↦ isCompact_singleton.closure)
    hF hne hconv hcompact hvalues hA hg
    (exists_selection_of_compactClosures_of_closed_or_finiteDimensional hX)

/-- A closed-set prescription extends for mixed closed or finite-dimensional
convex separable fibers on a perfectly normal domain with locally finite
refinements of point-countable open covers. Finite-dimensional fibers off
the prescribed subset are met in their relative interiors. -/
theorem exists_selection_extend_of_separableFibers_of_closed_or_finiteDimensional
    {X : Type u} {V : Type v} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
    (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X)
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hsep : ∀ x, IsSeparable (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) :=
  exists_selection_extend_of_closed_or_finiteDimensional_of_select
    (P := IsSeparable) (fun z ↦ (countable_singleton z).isSeparable)
    hF hne hconv hsep hvalues hA hg
    (exists_selection_of_separableFibers_of_closed_or_finiteDimensional hX)

/-- A closed-set prescription in the mixed selection result requires the Fσ
condition only on the parts of the positive strata outside the prescribed
set. The extension reaches finite-dimensional relative interiors there. -/
theorem exists_relativeInterior_selection_extend_of_fsigma_strata_of_coverRefinements
    {X : Type u} {V : Type v} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (F x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (F x)))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) := by
  have hstrata' (n : ℕ) : IsFσ (affineDimensionAtLeast (prescribeOn F A g) (n + 1)) := by
    rw [affineDimensionAtLeast_prescribeOn_succ]
    exact hstrata n
  rcases hrefine with ⟨hX, hcompact⟩ | ⟨hX, hsep⟩
  · exact exists_selection_extend_of_closed_or_finiteDimensional_of_select
      (P := fun S ↦ IsCompact (closure S)) (fun _ ↦ isCompact_singleton.closure)
      hF hne hconv hcompact hvalues hA hg fun hG hne' hconv' hcompact' hvalues' ↦
        exists_relativeInterior_selection_of_fsigma_strata_of_coverRefinements
          hG hne' hconv' (Or.inl ⟨hX, hcompact'⟩) hvalues' hstrata'
  · exact exists_selection_extend_of_closed_or_finiteDimensional_of_select
      (P := IsSeparable) (fun z ↦ (countable_singleton z).isSeparable)
      hF hne hconv hsep hvalues hA hg fun hG hne' hconv' hsep' hvalues' ↦
        exists_relativeInterior_selection_of_fsigma_strata_of_coverRefinements
          hG hne' hconv' (Or.inr ⟨hX, hsep'⟩) hvalues' hstrata'

/-- The mixed selection theorem for a separable real Fréchet target extends
a prescription on a closed subset if the positive affine-dimension strata
off that subset are Fσ in the domain. -/
theorem exists_relativeInterior_selection_extend_of_fsigma_strata_of_separableSpace
    {X V : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [CompleteSpace V] [SeparableSpace V]
    {F : X → Set V} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, V)} (hg : ∀ x : A, g x ∈ F x)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      (∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x)) := by
  refine exists_selection_extend_of_closed_or_finiteDimensional_of_select
    (P := fun _ ↦ True) (fun _ ↦ trivial) hF hne hconv (fun _ ↦ trivial) hvalues hA hg
    fun hG hne' hconv' _ hvalues' ↦
      exists_relativeInterior_selection_of_fsigma_strata_of_separableSpace hG hne' hconv' hvalues' ?_
  intro n
  rw [affineDimensionAtLeast_prescribeOn_succ]
  exact hstrata n

section IncompleteTarget

open UniformSpace

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- A linear topological embedding preserves relative interiors. The restriction
to the affine span is a homeomorphism onto the affine span of the image. -/
private theorem intrinsicInterior_image_linearEmbedding (e : V →ₗ[ℝ] W)
    (he : IsEmbedding e) (S : Set V) :
    intrinsicInterior ℝ (e '' S) = e '' intrinsicInterior ℝ S := by
  let A := affineSpan ℝ S
  let B := affineSpan ℝ (e '' S)
  have hB : (B : Set W) = e '' (A : Set V) := by
    change (affineSpan ℝ (e.toAffineMap '' S) : Set W) = _
    rw [← AffineSubspace.map_span, AffineSubspace.coe_map]
    rfl
  let j : A → B := fun x ↦ ⟨e x, by
    change e x ∈ (B : Set W)
    rw [hB]
    exact mem_image_of_mem e x.property⟩
  have hj : IsEmbedding j := (IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : B → W)).of_comp_iff.mp
    (he.comp (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : A → V)))
  have hjs : Function.Surjective j := by
    intro y
    have hy : y.val ∈ (B : Set W) := y.property
    rw [hB] at hy
    obtain ⟨x, hx, hexy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hexy⟩
  let H := (Equiv.ofBijective j ⟨hj.injective, hjs⟩).toHomeomorphOfIsInducing hj.isInducing
  have hcomp : (Subtype.val : B → W) ∘ H = e ∘ (Subtype.val : A → V) := rfl
  have hpre : (e ∘ (Subtype.val : A → V)) ⁻¹' (e '' S) =
      (Subtype.val : A → V) ⁻¹' S := by
    rw [preimage_comp, he.injective.preimage_image]
  change (Subtype.val : B → W) '' interior ((Subtype.val : B → W) ⁻¹' (e '' S)) =
    e '' ((Subtype.val : A → V) '' interior ((Subtype.val : A → V) ⁻¹' S))
  rw [← image_interior_preimage_comp H H.isHomeomorph, hcomp, hpre, Set.image_comp]

omit [TopologicalSpace V] [TopologicalSpace W] in
/-- Injective linear maps preserve every affine-dimension stratum, including
those of fibers with infinite-dimensional affine span. -/
private theorem affineDimensionAtLeast_image_linearMap {X : Type*} (F : X → Set V)
    (e : V →ₗ[ℝ] W) (he : Function.Injective e) (n : ℕ) :
    affineDimensionAtLeast (fun x ↦ e '' F x) n = affineDimensionAtLeast F n := by
  ext x
  constructor
  · rintro ⟨q, hq, hqF⟩
    choose p hp hpq using fun i ↦ hqF (mem_range_self i)
    have hcomp : e.toAffineMap ∘ p = q := funext hpq
    exact ⟨p, AffineIndependent.of_comp e.toAffineMap (hcomp.symm ▸ hq),
      range_subset_iff.mpr hp⟩
  · rintro ⟨p, hp, hpF⟩
    exact ⟨e ∘ p, hp.map' e.toAffineMap he,
      range_subset_iff.mpr fun i ↦ mem_image_of_mem e (hpF (mem_range_self i))⟩

omit [TopologicalSpace V] [TopologicalSpace W] in
private theorem finiteDimensional_affineSpan_image (e : V →ₗ[ℝ] W) (S : Set V)
    [FiniteDimensional ℝ (affineSpan ℝ S).direction] :
    FiniteDimensional ℝ (affineSpan ℝ (e '' S)).direction := by
  change FiniteDimensional ℝ (affineSpan ℝ (e.toAffineMap '' S)).direction
  rw [← AffineSubspace.map_span]
  infer_instance

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
private theorem exists_selection_of_image_selection {X : Type*} [TopologicalSpace X]
    {e : V → W} (he : IsEmbedding e) {F : X → Set V} {g : C(X, W)}
    (hg : ∀ x, g x ∈ e '' F x) :
    ∃ f : C(X, V), (∀ x, f x ∈ F x) ∧ e ∘ f = g := by
  choose f hf hefg using hg
  have hcomp : e ∘ f = g := funext hefg
  exact ⟨⟨f, he.continuous_iff.mpr (hcomp.symm ▸ g.continuous)⟩, hf, hcomp⟩


/-- Let the domain be normal and countably paracompact, and the target a
first-countable Hausdorff locally convex real space. The nonempty convex
fibers of a lower hemicontinuous correspondence are either complete or
finite-dimensional. Assume that either all fibers are totally bounded and
point-finite open covers of the domain admit locally finite refinements,
or all fibers are separable and point-countable open covers admit such
refinements. Fix a continuous selection on a closed subset. The positive
affine-dimension strata off that subset are Fσ in the domain if and only if
a single countable family of selections extending the prescription witnesses
every positive dimension bound off the subset. Each family member takes
values in the relative interiors of the finite-dimensional fibers away
from the prescribed subset.

This extends the mixed-fiber theorem from Michael's §3 and the closed-set
prescription of Example 1.3* to a target that may be incomplete and
nonseparable. Total boundedness suffices because the closure of the image
in the completion is compact. -/
theorem affineDimensionAtLeast_sdiff_isFsigma_iff_exists_seq_relativeInteriorExtensions_of_completeFibers
    {X : Type u} {E : Type v} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, TotallyBounded (F x)) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (F x)))
    (hvalues : ∀ x, IsComplete (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    (∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) ↔
      ∃ f : ℕ → C(X, E), (∀ j x, f j x ∈ F x) ∧ (∀ j, (f j).restrict A = g) ∧
        (∀ j x, x ∉ A → FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
          f j x ∈ intrinsicInterior ℝ (F x)) ∧
        ∀ n x, x ∈ affineDimensionAtLeast F (n + 1) \ A →
          ∃ p : Fin (n + 1 + 1) → ℕ, AffineIndependent ℝ (fun i ↦ f (p i) x) := by
  constructor
  · intro hstrata
    let : UniformContinuousConstSMul ℝ E :=
      ⟨fun a ↦ uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom E a)
        (continuous_const_smul a).continuousAt⟩
    obtain ⟨p, _, hp⟩ := WithSeminorms.exists_monotone_nat ℝ E
    let hC := IsFrechetSpace.completion hp
    let : FirstCountableTopology (Completion E) := hC.firstCountableTopology
    let : LocallyConvexSpace ℝ (Completion E) := hC.locallyConvexSpace
    let : ContinuousSMul ℝ (Completion E) := hp.completion.continuousSMul
    let e : E →L[ℝ] Completion E := Completion.toComplL
    have he : IsUniformEmbedding e := Completion.isUniformEmbedding_coe E
    let H (x : X) : Set (Completion E) := e '' F x
    let gC : C(A, Completion E) := ⟨e ∘ g, e.continuous.comp g.continuous⟩
    have hHrefine : (HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X ∧
        ∀ x, IsCompact (closure (H x))) ∨
      (HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ∧
        ∀ x, IsSeparable (H x)) :=
      hrefine.imp
        (fun ⟨hX, hb⟩ ↦ ⟨hX, fun x ↦ ((hb x).image he.isUniformInducing.uniformContinuous).closure.isCompact_of_isClosed
          isClosed_closure⟩)
        (fun ⟨hX, hs⟩ ↦ ⟨hX, fun x ↦ (hs x).image e.continuous⟩)
    have hHVal (x : X) : IsClosed (H x) ∨ FiniteDimensional ℝ (affineSpan ℝ (H x)).direction :=
      (hvalues x).imp (fun hc ↦ (he.isComplete_iff.mpr hc).isClosed) (fun hfin ↦ by
        let := hfin
        exact finiteDimensional_affineSpan_image e.toLinearMap (F x))
    have hstratum (n : ℕ) : affineDimensionAtLeast H n = affineDimensionAtLeast F n :=
      affineDimensionAtLeast_image_linearMap F e.toLinearMap he.injective n
    obtain ⟨fC, hfC, hfgC, hiC, hwC⟩ :=
      (affineDimensionAtLeast_sdiff_isFsigma_iff_exists_seq_relativeInteriorExtensions
        (F := H) (lowerHemicontinuous_image_of_continuous e.continuous hF)
        (fun x ↦ (hne x).image e) (fun x ↦ (hconv x).linear_image e.toLinearMap) hHrefine hHVal
        hA (g := gC) (fun x ↦ mem_image_of_mem e (hg x))).mp
        (fun n ↦ hstratum (n + 1) ▸ hstrata n)
    choose f hf hcomp using fun j ↦ exists_selection_of_image_selection he.isEmbedding (hfC j)
    have happly (j : ℕ) (x : X) : e (f j x) = fC j x := congrFun (hcomp j) x
    refine ⟨f, hf, fun j ↦ ContinuousMap.ext fun a ↦ he.injective ?_, ?_, ?_⟩
    · exact (happly j a).trans (DFunLike.congr_fun (hfgC j) a)
    · intro j x hx hfin
      let := hfin
      have hint := hiC j x hx (finiteDimensional_affineSpan_image e.toLinearMap (F x))
      rwa [show intrinsicInterior ℝ (H x) = e '' intrinsicInterior ℝ (F x) from
        intrinsicInterior_image_linearEmbedding e.toLinearMap he.isEmbedding (F x),
        ← happly j x, he.injective.mem_set_image] at hint
    · intro n x hx
      obtain ⟨q, hq⟩ := hwC n x (hstratum (n + 1) ▸ hx)
      have heq : e.toLinearMap.toAffineMap ∘ (fun i ↦ f (q i) x) =
          (fun i ↦ fC (q i) x) := funext fun i ↦ happly (q i) x
      exact ⟨q, AffineIndependent.of_comp e.toLinearMap.toAffineMap (heq.symm ▸ hq)⟩
  · rintro ⟨f, hf, hfg, _, hw⟩
    let G := prescribeOn F A g
    have hG (j : ℕ) (x : X) : f j x ∈ G x := by
      by_cases hx : x ∈ A
      · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
        exact mem_singleton_iff.mpr (DFunLike.congr_fun (hfg j) ⟨x, hx⟩)
      · simpa only [G, prescribeOn_of_notMem hx] using hf j x
    have hWitness (n : ℕ) (x : X) (hx : x ∈ affineDimensionAtLeast G n) :
        ∃ q : Fin (n + 1) → ℕ, AffineIndependent ℝ (fun i ↦ f (q i) x) := by
      cases n with
      | zero =>
        change ∃ q : Fin 1 → ℕ, AffineIndependent ℝ (fun i ↦ f (q i) x)
        have h0 : AffineIndependent ℝ (fun _ : Fin 1 ↦ f 0 x) :=
          affineIndependent_of_subsingleton (V := E) (P := E) ℝ (fun _ : Fin 1 ↦ f 0 x)
        exact ⟨fun _ ↦ 0, h0⟩
      | succ n => exact hw n x ((affineDimensionAtLeast_prescribeOn_succ (F := F) (g := g) n) ▸ hx)
    intro n
    rw [← affineDimensionAtLeast_prescribeOn_succ (F := F) (g := g) n]
    exact affineDimensionAtLeast_isFsigma_of_seq_affineIndependent_selections f hG hWitness (n + 1)

variable {X E : Type*} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
  [SeparableSpace E]

/-- The mixed convex selection theorem with Fσ dimension strata has a
completion-invariant form. Let the domain be normal and countably
paracompact, and the target be a separable first-countable Hausdorff locally
convex real space. Suppose each nonempty convex value is either complete
or finite-dimensional. If every positive dimension stratum off the closed
prescribed set is Fσ in the domain, every continuous selection on that set
extends. In each finite-dimensional fiber off that set the extension takes
a value in the relative interior. This combines Michael's §3 with the
prescribed-selection construction of Example 1.3*. -/
theorem exists_selection_extend_of_complete_or_finiteDimensional_of_fsigma_strata
    [NormalSpace X] [CountablyParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsComplete (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x)
    (hstrata : ∀ n, IsFσ (affineDimensionAtLeast F (n + 1) \ A)) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  let : UniformContinuousConstSMul ℝ E :=
    ⟨fun a ↦ uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom E a)
      (continuous_const_smul a).continuousAt⟩
  obtain ⟨p, _, hp⟩ := WithSeminorms.exists_monotone_nat ℝ E
  let hC := IsFrechetSpace.completion hp
  let : FirstCountableTopology (Completion E) := hC.firstCountableTopology
  let : LocallyConvexSpace ℝ (Completion E) := hC.locallyConvexSpace
  let : ContinuousSMul ℝ (Completion E) := hp.completion.continuousSMul
  let e : E →L[ℝ] Completion E := Completion.toComplL
  have he : IsUniformEmbedding e := Completion.isUniformEmbedding_coe E
  let H (x : X) : Set (Completion E) := e '' F x
  let gC : C(A, Completion E) := ⟨e ∘ g, e.continuous.comp g.continuous⟩
  obtain ⟨fC, hfC, hfgC, hfi⟩ :=
    exists_relativeInterior_selection_extend_of_fsigma_strata_of_separableSpace (F := H)
      (lowerHemicontinuous_image_of_continuous e.continuous hF)
      (fun x ↦ (hne x).image e) (fun x ↦ (hconv x).linear_image e.toLinearMap) (fun x ↦ by
        rcases hvalues x with hc | hfin
        · exact Or.inl (he.isComplete_iff.mpr hc).isClosed
        · let := hfin
          exact Or.inr (finiteDimensional_affineSpan_image e.toLinearMap (F x)))
      hA (g := gC) (fun x ↦ mem_image_of_mem e (hg x)) (fun n ↦ by
        rw [show affineDimensionAtLeast H (n + 1) = affineDimensionAtLeast F (n + 1) from
          affineDimensionAtLeast_image_linearMap F e.toLinearMap he.injective (n + 1)]
        exact hstrata n)
  obtain ⟨f, hf, hcomp⟩ := exists_selection_of_image_selection he.isEmbedding hfC
  have happly (x : X) : e (f x) = fC x := congrFun hcomp x
  refine ⟨f, hf, ContinuousMap.ext fun a ↦ he.injective ?_, ?_⟩
  · exact (happly a).trans (DFunLike.congr_fun hfgC a)
  · intro x hx hfin
    let := hfin
    have hint := hfi x hx (finiteDimensional_affineSpan_image e.toLinearMap (F x))
    rwa [show intrinsicInterior ℝ (H x) = e '' intrinsicInterior ℝ (F x) from
      intrinsicInterior_image_linearEmbedding e.toLinearMap he.isEmbedding (F x),
      ← happly x, he.injective.mem_set_image] at hint

variable [PerfectlyNormalSpace X]

/-- The prescribed-selection form of the mixed convex selection theorem in
Michael's §3, for a possibly incomplete target. Let the domain be perfectly
normal and the target be a separable first-countable Hausdorff locally convex
real space. Suppose every value is nonempty and convex and either complete
or has complete affine span and nonempty relative interior. Then every
continuous selection on a closed subset extends. Off that subset the
extension lies in the relative interior wherever the affine span is complete
and the relative interior is nonempty. -/
theorem exists_selection_extend_of_complete_or_completeAffineSpan
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsComplete (F x) ∨
      IsComplete (affineSpan ℝ (F x) : Set E) ∧ (intrinsicInterior ℝ (F x)).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, IsComplete (affineSpan ℝ (F x) : Set E) →
        (intrinsicInterior ℝ (F x)).Nonempty → f x ∈ intrinsicInterior ℝ (F x) := by
  let : UniformContinuousConstSMul ℝ E :=
    ⟨fun a ↦ uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom E a)
      (continuous_const_smul a).continuousAt⟩
  obtain ⟨p, _, hp⟩ := WithSeminorms.exists_monotone_nat ℝ E
  let hC := IsFrechetSpace.completion hp
  let : FirstCountableTopology (Completion E) := hC.firstCountableTopology
  let : LocallyConvexSpace ℝ (Completion E) := hC.locallyConvexSpace
  let : ContinuousSMul ℝ (Completion E) := hp.completion.continuousSMul
  let e : E →L[ℝ] Completion E := Completion.toComplL
  have he : IsUniformEmbedding e := Completion.isUniformEmbedding_coe E
  let G := prescribeOn F A g
  let H (x : X) : Set (Completion E) := e '' G x
  have hG (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧ (IsComplete (G x) ∨
      IsComplete (affineSpan ℝ (G x) : Set E) ∧ (intrinsicInterior ℝ (G x)).Nonempty) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, convex_singleton _, Or.inl isCompact_singleton.isComplete⟩
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hconv x, hvalues x⟩
  have hInt (x : X) : intrinsicInterior ℝ (H x) = e '' intrinsicInterior ℝ (G x) :=
    intrinsicInterior_image_linearEmbedding e.toLinearMap he.isEmbedding _
  have hSpan (x : X) (hx : IsComplete (affineSpan ℝ (G x) : Set E)) :
      IsClosed (affineSpan ℝ (H x) : Set (Completion E)) := by
    change IsClosed (affineSpan ℝ (e.toLinearMap.toAffineMap '' G x) : Set (Completion E))
    rw [← AffineSubspace.map_span, AffineSubspace.coe_map]
    exact (he.isComplete_iff.mpr hx).isClosed
  obtain ⟨fC, hfC, hfInt⟩ := exists_selection_of_closed_or_intrinsicInterior
    (F := H) (lowerHemicontinuous_image_of_continuous e.continuous
      (lowerHemicontinuous_prescribeOn hF hA g.continuous hg))
    (fun x ↦ (hG x).1.image e) (fun x ↦ (hG x).2.1.linear_image e.toLinearMap) (fun x ↦ by
      rcases (hG x).2.2 with hc | ⟨hspan, hint⟩
      · exact Or.inl (he.isComplete_iff.mpr hc).isClosed
      · exact Or.inr ⟨hSpan x hspan, hInt x ▸ hint.image e⟩)
  obtain ⟨f, hf, hcomp⟩ := exists_selection_of_image_selection he.isEmbedding hfC
  have happly (x : X) : e (f x) = fC x := congrFun hcomp x
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun a ↦ ?_, ?_⟩
  · simpa only [G, ContinuousMap.restrict_apply,
      prescribeOn_of_mem a.property, mem_singleton_iff] using hf a.val
  · intro x hx hspan hint
    have hGx : G x = F x := prescribeOn_of_notMem hx
    have hmem := hfInt x (hSpan x (hGx.symm ▸ hspan))
      (hInt x ▸ (hGx.symm ▸ hint).image e)
    rw [hInt x, ← happly x, he.injective.mem_set_image] at hmem
    simpa only [hGx] using hmem

omit [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [TopologicalSpace.SeparableSpace E] in
/-- A nonempty finite-dimensional affine subspace of a Hausdorff real
topological vector space is complete in the additive uniformity. -/
private theorem isComplete_affineSubspace_of_finiteDimensional
    {S : AffineSubspace ℝ E} (hS : (S : Set E).Nonempty)
    [FiniteDimensional ℝ S.direction] : IsComplete (S : Set E) := by
  obtain ⟨z, hz⟩ := hS
  let tr : E ≃ᵤ E :=
    { toEquiv := Equiv.addLeft z
      uniformContinuous_toFun := uniformContinuous_const.add uniformContinuous_id
      uniformContinuous_invFun := uniformContinuous_const.add uniformContinuous_id }
  have htrans : tr '' (S.direction : Set E) = (S : Set E) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      change z + v ∈ S
      rw [add_comm z v]
      exact S.vadd_mem_of_mem_direction hv hz
    · intro hy
      refine ⟨y - z, S.vsub_mem_direction hy hz, ?_⟩
      change z + (y - z) = y
      rw [add_comm z, sub_add_cancel]
  rw [← htrans]
  exact tr.isUniformEmbedding.isComplete_iff.mpr S.direction.isComplete_of_finiteDimensional

/-- In the separable form of Michael's mixed selection theorem, the target can
be incomplete when each fiber is either complete or finite-dimensional.
Closed-set prescription and relative-interior selection off the prescribed
set still hold. -/
theorem exists_selection_extend_of_complete_or_finiteDimensional
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalues : ∀ x, IsComplete (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g ∧
      ∀ x ∉ A, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction →
        f x ∈ intrinsicInterior ℝ (F x) := by
  have hrel (x : X) (hfin : FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) :
      IsComplete (affineSpan ℝ (F x) : Set E) ∧ (intrinsicInterior ℝ (F x)).Nonempty :=
    ⟨isComplete_affineSubspace_of_finiteDimensional ((hne x).mono (subset_affineSpan ℝ _)),
      intrinsicInterior_nonempty_of_finiteDimensional_direction (hconv x) (hne x)⟩
  obtain ⟨f, hf, hfg, hint⟩ := exists_selection_extend_of_complete_or_completeAffineSpan
    hF hne hconv (fun x ↦ (hvalues x).imp_right (hrel x)) hA hg
  exact ⟨f, hf, hfg, fun x hx hfin ↦ hint x hx (hrel x hfin).1 (hrel x hfin).2⟩

end IncompleteTarget

end UWCommons.MichaelSelections
