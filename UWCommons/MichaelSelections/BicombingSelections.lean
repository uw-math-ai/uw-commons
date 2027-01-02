module

public import PaperLib.Geometry.Metric.ConicalBicombing.Barycenter
public import UWCommons.MichaelSelections.ParaconvexSelections

import PaperLib.MeasureTheory.OptimalTransport.LipschitzFree

/-!
# Continuous selections in spaces with a conical geodesic bicombing

Michael, *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376, Theorems
3.1 and 3.2, p. 376, <https://doi.org/10.7146/math.scand.a-10583>, gives
the following transfer principle. Let a complete metric target have a
hereditary class of subsets and an extensive hull preserving containment
in open balls. If every lower semicontinuous correspondence into this
class has a continuous selection in the pointwise closed hulls on each
closed subspace of a paracompact domain, every lower semicontinuous
correspondence with nonempty closed values of uniformly bounded
paraconvexity `α < 1` in that class has an exact continuous selection.
Theorem 3.2 applies this to admissible sets of a convex structure.

Here the hull consists of the points forced by closure under a fixed
conical geodesic bicombing. In a complete metric target with such a
bicombing, every nonempty lower hemicontinuous correspondence from a
paracompact Hausdorff domain admits a continuous selection in its
pointwise closed bicombing hull. Consequently, nonempty closed fibers
that are uniformly `α`-paraconvex for the bicombing hull, `α < 1`,
admit continuous selections, with extension of any selection
prescribed on a closed subset. This includes complete CAT(0) spaces.

For the closed-hull selection, embed finite probability measures in the
Arens–Eells Banach space. Michael's closed-convex-hull selection
(*Continuous Selections. I*, footnote 7,
<https://doi.org/10.2307/1969615>) applied to pointed Dirac measures
selects continuously in the closure of the probabilities on each fiber.
Basso's barycenter, already formalized in PaperLib, extends by continuity
to this completion and sends each selected element into the appropriate
closed bicombing hull.
-/

public section

open Filter Metric OptimalTransport Set Topology
open scoped NNReal

namespace UWCommons.MichaelSelections

section ProbabilityHull

variable {Y : Type*} [MetricSpace Y]

private noncomputable def embedProbability (o : Y) (μ : FiniteProbMeasure Y) :
    ArensEellsSpace Y :=
  (UniformSpace.Completion.toComplₗᵢ : ZeroMassSignedMeasure Y →ₗᵢ[ℝ] ArensEellsSpace Y) (μ.toZeroMass o)

private theorem isometry_embedProbability (o : Y) : Isometry (embedProbability o) :=
  (UniformSpace.Completion.toComplₗᵢ : ZeroMassSignedMeasure Y →ₗᵢ[ℝ] ArensEellsSpace Y).isometry.comp (FiniteProbMeasure.isometry_toZeroMass o)

private theorem embedProbability_dirac (o y : Y) :
    embedProbability o (FiniteProbMeasure.dirac y) = ArensEellsSpace.molecule o y := by
  rw [ArensEellsSpace.molecule_def]
  rfl

private theorem convex_image_embedProbability (o : Y) (S : Set Y) :
    Convex ℝ (embedProbability o '' {μ : FiniteProbMeasure Y | (μ.support : Set Y) ⊆ S}) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  let η := μ.convexComb ν hb hb1
  refine ⟨η, ?_, ?_⟩
  · intro y hy
    by_contra hyS
    have hμy := not_ne_iff.mp ((μ.mem_support_iff y).not.mp (fun h ↦ hyS (hμ h)))
    have hνy := not_ne_iff.mp ((ν.mem_support_iff y).not.mp (fun h ↦ hyS (hν h)))
    have hηy := (η.mem_support_iff y).mp hy
    apply hηy
    simp [η, hμy, hνy]
  · unfold embedProbability
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext y
    simp only [η, FiniteProbMeasure.toZeroMass_def, ZeroMassSignedMeasure.ofSub_toFun,
      ZeroMassSignedMeasure.add_toFun, ZeroMassSignedMeasure.smul_toFun,
      FiniteProbMeasure.convexComb_toFun, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]
    ring

private theorem closedConvexHull_molecule_subset (o : Y) (S : Set Y) :
    closure (convexHull ℝ (ArensEellsSpace.molecule o '' S)) ⊆
      closure (embedProbability o '' {μ : FiniteProbMeasure Y | (μ.support : Set Y) ⊆ S}) := by
  apply closure_mono (convexHull_min ?_ (convex_image_embedProbability o S))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨FiniteProbMeasure.dirac y, by simpa, embedProbability_dirac o y⟩

/-- The Lipschitz barycenter extends to the closure of the embedded finite measures,
and carries limits of measures supported in a set into its closed bicombing hull. -/
private theorem exists_continuous_barycenter_extension [CompleteSpace Y]
    (o : Y) (σ : ConicalBicombing Y) :
    ∃ β : C(closure (range (embedProbability o)), Y),
      ∀ (S : Set Y) (p : closure (range (embedProbability o))),
        p.1 ∈ closure (convexHull ℝ (ArensEellsSpace.molecule o '' S)) →
          β p ∈ σ.closedConvexHull S := by
  let D := closure (range (embedProbability o))
  let j (μ : FiniteProbMeasure Y) : D := ⟨embedProbability o μ, subset_closure (mem_range_self μ)⟩
  have hj : Isometry j := fun μ ν ↦ isometry_embedProbability o μ ν
  have hd : DenseRange j := by
    intro p
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    rw [mem_preimage, ← range_comp]
    exact p.2
  let e := hj.isUniformInducing.isDenseInducing hd
  let β := e.extend σ.conicalBarycenter
  have huc := σ.lipschitzWith_one_conicalBarycenter.uniformContinuous
  have hc : Continuous β :=
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd huc).continuous
  have hβ (μ : FiniteProbMeasure Y) : β (j μ) = σ.conicalBarycenter μ :=
    uniformly_extend_of_ind hj.isUniformInducing hd huc μ
  refine ⟨⟨β, hc⟩, ?_⟩
  intro S p hp
  let A := {μ : FiniteProbMeasure Y | (μ.support : Set Y) ⊆ S}
  have hclose : p ∈ closure (j '' A) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, image_image]
    exact closedConvexHull_molecule_subset o S hp
  exact closure_minimal (s := j '' A) (t := β ⁻¹' σ.closedConvexHull S)
    (by
      rintro _ ⟨μ, hμ, rfl⟩
      rw [mem_preimage, hβ]
      exact σ.closedConvexHull_mono hμ (σ.conicalBarycenter_mem_closedConvexHull μ))
    ((σ.isClosed_closedConvexHull S).preimage hc) hclose

end ProbabilityHull

section ClosedHullSelection

variable {X Y : Type*} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
  [MetricSpace Y] [CompleteSpace Y] {F : X → Set Y}

/-- Continuous selection in the closed bicombing hull of each nonempty lower
hemicontinuous fiber, without a convexity assumption on the fibers themselves. -/
theorem exists_selection_in_closed_bicombing_hull (σ : ConicalBicombing Y)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) :
    ∃ f : C(X, Y), ∀ x, f x ∈ σ.closedConvexHull (F x) := by
  classical
  by_cases hX : Nonempty X
  · let o := (hne hX.some).some
    let m := ArensEellsSpace.molecule o
    have hm : Isometry m := by
      simpa only [Function.comp_def, embedProbability_dirac] using
        (isometry_embedProbability o).comp FiniteProbMeasure.isometry_dirac
    have hG : LowerHemicontinuous (fun x ↦ m '' F x) := by
      rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
      intro U hU
      convert lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF (m ⁻¹' U)
        (hU.preimage hm.continuous) using 1
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hU⟩
        exact ⟨y, hy, hU⟩
      · rintro ⟨y, hy, hU⟩
        exact ⟨m y, ⟨y, hy, rfl⟩, hU⟩
    obtain ⟨g, hgmem⟩ := exists_selection_in_closedConvexHull hG (fun x ↦ (hne x).image m)
    obtain ⟨β, hβ⟩ := exists_continuous_barycenter_extension o σ
    have hgD (x) : g x ∈ closure (range (embedProbability o)) :=
      closure_mono (image_subset_range _ _) (closedConvexHull_molecule_subset o (F x) (hgmem x))
    let g' : C(X, closure (range (embedProbability o))) :=
      ⟨fun x ↦ ⟨g x, hgD x⟩, g.continuous.subtype_mk _⟩
    exact ⟨β.comp g', fun x ↦ hβ (F x) (g' x) (hgmem x)⟩
  · let : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim⟩

end ClosedHullSelection

section BallPreservation

variable {Y : Type*} [MetricSpace Y]

/-- The (unclosed) hull generated by a conical bicombing. -/
@[expose] def bicombingConvexHull (σ : ConicalBicombing Y) (S : Set Y) : Set Y :=
  ⋂₀ {T | σ.IsConvex T ∧ S ⊆ T}

theorem subset_bicombingConvexHull (σ : ConicalBicombing Y) (S : Set Y) :
    S ⊆ bicombingConvexHull σ S := subset_sInter fun _ hT ↦ hT.2

theorem bicombingConvexHull_min (σ : ConicalBicombing Y) {S T : Set Y}
    (hST : S ⊆ T) (hT : σ.IsConvex T) : bicombingConvexHull σ S ⊆ T :=
  sInter_subset_of_mem ⟨hT, hST⟩

theorem isConvex_bicombingConvexHull (σ : ConicalBicombing Y) (S : Set Y) :
    σ.IsConvex (bicombingConvexHull σ S) :=
  σ.isConvex_sInter fun _ hT ↦ hT.1

/-- The affine bicombing of a real normed space induces the ordinary convex hull. -/
theorem bicombingConvexHull_ofNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : bicombingConvexHull (ConicalBicombing.ofNormedSpace E) S = convexHull ℝ S := by
  refine (bicombingConvexHull_min _ (subset_convexHull ℝ S) ?_).antisymm
    (convexHull_min (subset_bicombingConvexHull _ _) ?_)
  · exact ConicalBicombing.convex_iff_isConvex_ofNormedSpace.mp (convex_convexHull ℝ S)
  · exact ConicalBicombing.convex_iff_isConvex_ofNormedSpace.mpr (isConvex_bicombingConvexHull _ _)

private theorem bicombing_isConvex_closure (σ : ConicalBicombing Y) {S : Set Y}
    (hS : σ.IsConvex S) : σ.IsConvex (closure S) := by
  intro x hx y hy t ht
  let q (p : Y × Y) := σ p.1 p.2 t
  have hq : LipschitzWith 1 q := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    dsimp [q]
    simp only [one_mul]
    calc
      _ ≤ (1 - t) * dist a.1 b.1 + t * dist a.2 b.2 := σ.dist_conical ht
      _ ≤ (1 - t) * dist a b + t * dist a b := by
        gcongr
        · exact (sub_nonneg.mpr ht.2)
        · rw [Prod.dist_eq]
          exact le_max_left ..
        · exact ht.1
        · rw [Prod.dist_eq]
          exact le_max_right ..
      _ = _ := by ring
  have hxy : (x, y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  have hsub : q '' (S ×ˢ S) ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact hS hp.1 hp.2 ht
  exact closure_mono hsub
    (image_closure_subset_closure_image hq.continuous ⟨(x, y), hxy, rfl⟩)

theorem closure_bicombingConvexHull (σ : ConicalBicombing Y) (S : Set Y) :
    closure (bicombingConvexHull σ S) = σ.closedConvexHull S := by
  refine (closure_minimal (bicombingConvexHull_min σ (σ.subset_closedConvexHull S)
    (σ.isConvex_closedConvexHull S)) (σ.isClosed_closedConvexHull S)).antisymm ?_
  exact σ.closedConvexHull_min ((subset_bicombingConvexHull σ S).trans subset_closure)
    isClosed_closure (bicombing_isConvex_closure σ (isConvex_bicombingConvexHull σ S))

/-- The unclosed bicombing hull preserves inclusion in open balls, as
required by the hypothesis in Theorem 3.2 of *Paraconvex Sets*. -/
theorem bicombingConvexHull_subset_ball (σ : ConicalBicombing Y) {S : Set Y} {p : Y} {r : ℝ}
    (hS : S ⊆ ball p r) : bicombingConvexHull σ S ⊆ ball p r := by
  apply bicombingConvexHull_min σ hS
  intro x hx y hy t ht
  let d := max (dist x p) (dist y p)
  have hd : d < r := max_lt (mem_ball.mp hx) (mem_ball.mp hy)
  have hz := σ.isConvex_closedBall p d (mem_closedBall.mpr (le_max_left ..))
    (mem_closedBall.mpr (le_max_right ..)) ht
  exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hd)

private theorem bicombingConvexHull_singleton (σ : ConicalBicombing Y) (y : Y) :
    bicombingConvexHull σ {y} = {y} :=
  (bicombingConvexHull_min σ Subset.rfl (σ.isConvex_singleton y)).antisymm
    (subset_bicombingConvexHull σ {y})

/-- For closed subsets of a metric space with a conical bicombing,
zero-paraconvexity for the bicombing hull is precisely bicombing convexity. -/
theorem isParaconvexWith_zero_iff_isConvex_bicombing (σ : ConicalBicombing Y)
    {S : Set Y} (hS : IsClosed S) :
    IsParaconvexWith (bicombingConvexHull σ) 0 S ↔ σ.IsConvex S := by
  constructor
  · intro h x hx y hy t ht
    let r := dist y x + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hx' : x ∈ S ∩ ball x r := ⟨hx, mem_ball_self hr⟩
    have hy' : y ∈ S ∩ ball x r := ⟨hy, mem_ball.mpr (lt_add_one _)⟩
    have hz := isConvex_bicombingConvexHull σ (S ∩ ball x r)
      (subset_bicombingConvexHull σ _ hx') (subset_bicombingConvexHull σ _ hy') ht
    have hd := h x r ⟨x, hx'⟩ _ hz
    rw [zero_mul] at hd
    exact (hS.mem_iff_infDist_zero ⟨x, hx⟩).mpr (hd.antisymm infDist_nonneg)
  · intro h c r _ z hz
    rw [infDist_zero_of_mem (bicombingConvexHull_min σ inter_subset_left h hz), zero_mul]

end BallPreservation

section Selection

variable {X Y : Type*} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
  [MetricSpace Y] [CompleteSpace Y] {F : X → Set Y} {α : ℝ}

/-- Theorem 3.2 of Michael's *Paraconvex Sets* in the conical bicombing
setting. Nonempty closed uniformly paraconvex fibers have an exact continuous selection. -/
theorem exists_selection_of_bicombing_paraconvex (σ : ConicalBicombing Y)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsClosed (F x))
    (hp : ∀ x, IsParaconvexWith (bicombingConvexHull σ) α (F x)) (hα : α < 1) :
    ∃ f : C(X, Y), ∀ x, f x ∈ F x := by
  refine exists_selection_of_paraconvexWith (𝒟 := univ)
    (by intros; exact mem_univ _)
    (by intro S _ c r _ hsub; exact bicombingConvexHull_subset_ball σ hsub)
    ?_ hF (fun _ ↦ mem_univ _) hne hc hp hα
  intro G hG _ hGn
  simpa only [closure_bicombingConvexHull] using exists_selection_in_closed_bicombing_hull σ hG hGn

/-- Closed-subset prescription for bicombing-paraconvex values. -/
theorem exists_selection_extend_of_bicombing_paraconvex (σ : ConicalBicombing Y)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsClosed (F x))
    (hp : ∀ x, IsParaconvexWith (bicombingConvexHull σ) α (F x)) (hα : α < 1)
    {A : Set X} (hA : IsClosed A) (g : C(A, Y)) (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, Y), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  classical
  have hp' : ∀ x, IsParaconvexWith (bicombingConvexHull σ) (max α 0) (prescribeOn F A g x) := by
    intro x c r h y hy
    have hr := nonempty_ball.mp (h.mono inter_subset_right)
    by_cases hx : x ∈ A
    · rw [prescribeOn_of_mem hx] at h hy ⊢
      obtain ⟨z, hz, ht⟩ := h
      have heq : {g ⟨x, hx⟩} ∩ ball c r = {g ⟨x, hx⟩} :=
        inter_eq_left.mpr (Set.singleton_subset_iff.mpr ((mem_singleton_iff.mp hz) ▸ ht))
      rw [heq, bicombingConvexHull_singleton] at hy
      rw [infDist_zero_of_mem hy]
      exact mul_nonneg (le_max_right _ _) hr.le
    · rw [prescribeOn_of_notMem hx] at h hy ⊢
      exact (hp x c r h y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr.le)
  have hc' (x) : IsClosed (prescribeOn F A g x) := by
    by_cases hx : x ∈ A
    · rw [prescribeOn_of_mem hx]; exact isClosed_singleton
    · rw [prescribeOn_of_notMem hx]; exact hc x
  have hn' (x) : (prescribeOn F A g x).Nonempty := by
    by_cases hx : x ∈ A
    · rw [prescribeOn_of_mem hx]; exact singleton_nonempty _
    · rw [prescribeOn_of_notMem hx]; exact hne x
  obtain ⟨f, hf⟩ := exists_selection_of_bicombing_paraconvex σ
    (lowerHemicontinuous_prescribeOn hF hA g.continuous hg) hn' hc' hp' (max_lt hα zero_lt_one)
  exact ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), by
    ext x
    simpa [prescribeOn_of_mem x.2] using hf x⟩

/-- The bicombing counterpart of Corollary 2.2 of *Paraconvex Sets*.
A map to a nonempty closed paraconvex subset extends from every closed
subset of a paracompact Hausdorff space. -/
theorem exists_extension_to_closed_bicombing_paraconvex (σ : ConicalBicombing Y)
    {S : Set Y} (hne : S.Nonempty) (hc : IsClosed S)
    (hp : IsParaconvexWith (bicombingConvexHull σ) α S) (hα : α < 1)
    {A : Set X} (hA : IsClosed A) (g : C(A, S)) :
    ∃ f : C(X, S), f.restrict A = g := by
  let g' : C(A, Y) := ⟨fun a ↦ (g a).1, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨f, hfS, hf⟩ := exists_selection_extend_of_bicombing_paraconvex
    (F := fun _ ↦ S) σ LowerHemicontinuous.const (fun _ ↦ hne) (fun _ ↦ hc)
    (fun _ ↦ hp) hα hA g' (fun a ↦ (g a).2)
  refine ⟨⟨fun x ↦ ⟨f x, hfS x⟩, f.continuous.subtype_mk _⟩, ?_⟩
  ext a
  exact ContinuousMap.congr_fun hf a

end Selection

end UWCommons.MichaelSelections
