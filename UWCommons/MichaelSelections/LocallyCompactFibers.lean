module

public import UWCommons.MichaelSelections.SelectionApplications
public import UWCommons.MichaelSelections.BingPerfectExample
public import UWCommons.MichaelSelections.OrdinalTails

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.TietzeExtension

/-!
# Continuous selection with closed locally compact convex fibers

This extends the selection characterizations in §3 of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>.

For a topological space X, the following are equivalent.

* X is normal and countably paracompact, and every point-finite open cover
  admits a locally finite open refinement.
* Every lower hemicontinuous correspondence from X to a real normed space
  with nonempty closed locally compact convex values admits a continuous
  selection. Every prescribed continuous selection on a closed subset
  extends to such a selection.

If the target is a real Banach space and the whole target is allowed as
an additional value, the corresponding domain condition is collectionwise
normality and countable paracompactness. The converse tests the compact
convex correspondences (or the compact-or-whole correspondences) in §3
and the real closed intervals.

A homothety around a point in a locally compact convex set sends every
bounded slice of the set into a compact neighborhood of that point.
A continuous radius strictly above the distance to the fiber
then reduces selection to compact convex fibers, or to compact convex
fibers and moving balls. Countable paracompactness supplies the radius.
Given a feasible continuous radius in advance, it can be zero on the
set where its center already lies in the fiber. In the compact case the
bounded slices can be embedded into the completion of the target.
-/

public section

open Set Topology TopologicalSpace Metric AffineMap UniformSpace

namespace UWCommons.MichaelSelections

universe u v

section ConvexSets

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Bounded closed slices of a closed locally compact convex set are compact,
even in an incomplete real normed space. -/
theorem isCompact_inter_closedBall_of_locallyCompactSpace
    (hclosed : IsClosed K) (hconv : Convex ℝ K) [LocallyCompactSpace K] (c : E) (r : ℝ) :
    IsCompact (K ∩ closedBall c r) := by
  rcases K.eq_empty_or_nonempty with hK | ⟨a, ha⟩
  · simp [hK]
  obtain ⟨δ, hδ, hcompact⟩ := exists_isCompact_closedBall (⟨a, ha⟩ : K)
  have hsmall : IsCompact (K ∩ closedBall a δ) := by
    rw [inter_comm]
    exact Subtype.image_closedBall (⟨a, ha⟩ : K) δ ▸ hcompact.image continuous_subtype_val
  let R := max r 0 + dist c a
  have hR : 0 ≤ R := add_nonneg (le_max_right _ _) dist_nonneg
  let t := δ / (R + δ)
  have hden : 0 < R + δ := add_pos_of_nonneg_of_pos hR hδ
  have ht : 0 < t := div_pos hδ hden
  have ht₁ : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have htR : t * R ≤ δ := by
    calc
      t * R ≤ t * (R + δ) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = δ := div_mul_cancel₀ δ hden.ne'
  refine (hsmall.image (homothety_continuous a t⁻¹)).of_isClosed_subset
    (hclosed.inter isClosed_closedBall) ?_
  rintro y ⟨hy, hyr⟩
  have hyd : dist y a ≤ R :=
    (dist_triangle y c a).trans (add_le_add (le_trans (mem_closedBall.mp hyr) (le_max_left r 0)) le_rfl)
  refine ⟨homothety a t y, ⟨?_, ?_⟩, ?_⟩
  · rw [homothety_eq_lineMap]
    exact hconv.lineMap_mem ha hy ⟨ht.le, ht₁⟩
  · rw [mem_closedBall, dist_homothety_center, Real.norm_of_nonneg ht.le, dist_comm a y]
    exact (mul_le_mul_of_nonneg_left hyd ht.le).trans htR
  · rw [← homothety_mul_apply, inv_mul_cancel₀ ht.ne', homothety_one, AffineMap.id_apply]

/-- Local compactness of a closed convex subset of a real normed space is
equivalent to compactness of each of its closed-ball intersections. -/
theorem locallyCompactSpace_iff_isCompact_inter_closedBall
    (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    LocallyCompactSpace K ↔ ∀ c : E, ∀ r : ℝ, IsCompact (K ∩ closedBall c r) := by
  refine ⟨fun _ ↦ isCompact_inter_closedBall_of_locallyCompactSpace hclosed hconv, ?_⟩
  intro h
  let : ProperSpace K := ⟨fun a r ↦ IsInducing.subtypeVal.isCompact_iff.mpr (by
    rw [Subtype.image_closedBall, inter_comm]
    exact h a.val r)⟩
  infer_instance

end ConvexSets

section Selection

variable {X : Type u} [TopologicalSpace X]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : X → Set E}

omit [NormedSpace ℝ E] in
/-- A nonempty lower hemicontinuous correspondence has an upper semicontinuous
distance from a continuous center. -/
theorem upperSemicontinuous_infDist_of_lowerHemicontinuous (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (c : C(X, E)) :
    UpperSemicontinuous (fun x ↦ infDist (c x) (F x)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  have hb : HasOpenCGraph (fun x ↦ ball (c x) r) := by
    change IsOpen {p : X × E | dist p.2 (c p.1) < r}
    exact isOpen_lt (continuous_snd.dist (c.continuous.comp continuous_fst)) continuous_const
  change IsOpen {x | infDist (c x) (F x) < r}
  have hset : {x | infDist (c x) (F x) < r} = {x | (F x ∩ ball (c x) r).Nonempty} := by
    ext x
    change infDist (c x) (F x) < r ↔ (F x ∩ ball (c x) r).Nonempty
    simp only [infDist_lt_iff (hne x), Set.Nonempty, mem_inter_iff, mem_ball, dist_comm (c x)]
  rw [hset]
  simpa only [inter_univ] using
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (hF.inter_hasOpenCGraph hb) univ isOpen_univ

private theorem closedBallConstraint
    (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (r : C(X, ℝ))
    (hfeas : ∀ x, (F x ∩ ball (c x) (r x)).Nonempty ∨ (r x = 0 ∧ c x ∈ F x)) :
    LowerHemicontinuous (fun x ↦ F x ∩ closedBall (c x) (r x)) ∧
      ∀ x, (F x ∩ closedBall (c x) (r x)).Nonempty ∧
        Convex ℝ (F x ∩ closedBall (c x) (r x)) ∧ 0 ≤ r x := by
  refine ⟨lowerHemicontinuous_inter_closedBall_of_continuous_radius
    hF hclosed hconv c.continuous r.continuous hfeas, fun x ↦ ?_⟩
  have hcv := (hconv x).inter (convex_closedBall (c x) (r x))
  rcases hfeas x with ⟨y, hy, hb⟩ | ⟨hr, hc⟩
  · exact ⟨⟨y, hy, ball_subset_closedBall hb⟩, hcv, (dist_nonneg.trans_lt hb).le⟩
  · exact ⟨⟨c x, hc, mem_closedBall_self (by rw [hr])⟩, hcv, by rw [hr]⟩

private theorem exists_compact_selection_extend_normed
    [NormalSpace X] (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hK : ∀ x, IsCompact (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let e : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  let G (x : X) := e '' F x
  let gC : C(A, Completion E) := ⟨fun a ↦ e (g a), e.continuous.comp g.continuous⟩
  obtain ⟨fC, hfC, hfgC⟩ := exists_selection_extend_compact_of_pointFiniteCoverRefinements hX
    (F := G) (lowerHemicontinuous_image_of_continuous e.continuous hF)
    (fun x ↦ (hne x).image e) (fun x ↦ (hconv x).linear_image e.toLinearMap)
    (fun x ↦ (hK x).image e.continuous) hA (g := gC) (fun a ↦ mem_image_of_mem e (hg a))
  choose f hf hcomp using hfC
  have heq : e ∘ f = fC := funext hcomp
  have hfc : Continuous f := e.isometry.isEmbedding.continuous_iff.mpr (heq.symm ▸ fC.continuous)
  exact ⟨⟨f, hfc⟩, hf, ContinuousMap.ext fun a ↦ e.injective
    ((hcomp a).trans (DFunLike.congr_fun hfgC a))⟩

/-- A prescribed selection in closed locally compact convex fibers can be
extended within a feasible continuous moving ball. Only the point-finite
refinement property and normality of the domain are required. -/
theorem exists_selection_extend_locallyCompact_within_closedBall
    [NormalSpace X] (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hloc : ∀ x, LocallyCompactSpace (F x)) (c : C(X, E)) (r : C(X, ℝ))
    (hfeas : ∀ x, (F x ∩ ball (c x) (r x)).Nonempty ∨ (r x = 0 ∧ c x ∈ F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a ∩ closedBall (c a) (r a)) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ closedBall (c x) (r x)) ∧ f.restrict A = g := by
  obtain ⟨hG, hGval⟩ := closedBallConstraint hF hclosed hconv c r hfeas
  refine exists_compact_selection_extend_normed hX hG
    (fun x ↦ (hGval x).1) (fun x ↦ (hGval x).2.1) (fun x ↦ ?_) hA hg
  let := hloc x
  exact isCompact_inter_closedBall_of_locallyCompactSpace (hclosed x) (hconv x) _ _

/-- On a collectionwise normal domain, feasible continuous moving balls
also permit fibers equal to the whole Banach target. -/
theorem exists_selection_extend_locallyCompactOrWhole_within_closedBall [CompleteSpace E]
    (hX : CollectionwiseNormalSpace X) (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hloc : ∀ x, LocallyCompactSpace (F x) ∨ F x = univ) (c : C(X, E)) (r : C(X, ℝ))
    (hfeas : ∀ x, (F x ∩ ball (c x) (r x)).Nonempty ∨ (r x = 0 ∧ c x ∈ F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a ∩ closedBall (c a) (r a)) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ closedBall (c x) (r x)) ∧ f.restrict A = g := by
  obtain ⟨hG, hGval⟩ := closedBallConstraint hF hclosed hconv c r hfeas
  refine exists_selection_extend_compactOrMovingClosedBall_of_collectionwiseNormal hX hG
    (fun x ↦ (hGval x).1) (fun x ↦ (hGval x).2.1) c r (fun x ↦ (hGval x).2.2)
    (fun x ↦ ?_) hA hg
  rcases hloc x with h | h
  · let := h
    exact Or.inl (isCompact_inter_closedBall_of_locallyCompactSpace (hclosed x) (hconv x) _ _)
  · exact Or.inr (by rw [h, univ_inter])

omit [NormedSpace ℝ E] in
/-- A normal countably paracompact space admits a continuous radius whose
open ball meets every fiber and contains all the prescribed points over
a closed subset. The center can be any ambient continuous map. -/
theorem exists_continuous_feasibleRadius [NormalSpace X] [CountablyParacompactSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (c : C(X, E))
    {A : Set X} (hA : IsClosed A) (g : C(A, E)) :
    ∃ r : C(X, ℝ), (∀ x, (F x ∩ ball (c x) (r x)).Nonempty) ∧
      ∀ a : A, g a ∈ ball (c a) (r a) := by
  let d : C(A, ℝ) :=
    ⟨fun a ↦ dist (g a) (c a), g.continuous.dist (c.continuous.comp continuous_subtype_val)⟩
  obtain ⟨D, hD⟩ := d.exists_restrict_eq hA
  let l (x : X) := max (infDist (c x) (F x)) (D x)
  have hl : UpperSemicontinuous l :=
    (upperSemicontinuous_infDist_of_lowerHemicontinuous hF hne c).sup D.continuous.upperSemicontinuous
  have hopen : HasOpenLowerSections (fun x ↦ Ioi (l x)) :=
    hasOpenLowerSections_iff_isOpen.mpr fun z ↦ hl.isOpen_preimage z
  obtain ⟨r, hr⟩ := exists_selection_of_openLowerSections_of_countable_range hopen
    (fun _ ↦ convex_Ioi _) (fun n : ℕ ↦ (n : ℝ)) (fun x ↦ exists_nat_gt (l x))
  refine ⟨r, fun x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff (hne x)).mp ((le_max_left _ _).trans_lt (hr x))
    exact ⟨y, hy, mem_ball.mpr (by simpa only [dist_comm] using hdist)⟩
  · have heq : D a = dist (g a) (c a) := DFunLike.congr_fun hD a
    exact mem_ball.mpr (heq ▸ (le_max_right _ _).trans_lt (hr a.val))

/-- Closed locally compact convex values in an arbitrary real normed target
admit selection with closed-set prescription on a normal countably
paracompact space with locally finite refinements of point-finite covers. -/
theorem exists_selection_extend_locallyCompact [NormalSpace X] [CountablyParacompactSpace X]
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hloc : ∀ x, LocallyCompactSpace (F x)) {A : Set X} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let c := ContinuousMap.const X (0 : E)
  obtain ⟨r, hr, hgr⟩ := exists_continuous_feasibleRadius hF hne c hA g
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_locallyCompact_within_closedBall
    hX hF hclosed hconv hloc c r (fun x ↦ Or.inl (hr x)) hA
    (fun a ↦ ⟨hg a, ball_subset_closedBall (hgr a)⟩)
  exact ⟨f, fun x ↦ (hf x).1, hfg⟩

/-- On a countably paracompact collectionwise normal space, a continuous
selection extends from a closed subset for closed locally compact convex
fibers and fibers equal to the whole real Banach target. -/
theorem exists_selection_extend_locallyCompactOrWhole [CountablyParacompactSpace X]
    [CompleteSpace E] (hX : CollectionwiseNormalSpace X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hloc : ∀ x, LocallyCompactSpace (F x) ∨ F x = univ) {A : Set X} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let : CollectionwiseNormalSpace X := hX
  let c := ContinuousMap.const X (0 : E)
  obtain ⟨r, hr, hgr⟩ := exists_continuous_feasibleRadius hF hne c hA g
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_locallyCompactOrWhole_within_closedBall
    hX hF hclosed hconv hloc c r (fun x ↦ Or.inl (hr x)) hA
    (fun a ↦ ⟨hg a, ball_subset_closedBall (hgr a)⟩)
  exact ⟨f, fun x ↦ (hf x).1, hfg⟩

end Selection

section Characterization

variable {X : Type u} [TopologicalSpace X]

/-- Continuous selection for nonempty closed locally compact convex values
in every real normed target. -/
@[expose] def HasLocallyCompactConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
      (∀ x, LocallyCompactSpace (F x)) → ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- Continuous selection for nonempty closed locally compact convex values
and whole-space values in every real Banach target. -/
@[expose] def HasLocallyCompactOrWholeConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
      (∀ x, LocallyCompactSpace (F x) ∨ F x = univ) → ∃ f : C(X, E), ∀ x, f x ∈ F x

private theorem hasClosedRealSelections_of_ulift
    (select : ∀ F : X → Set (ULift.{u} ℝ), LowerHemicontinuous F →
      (∀ x, (F x).Nonempty) → (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, LocallyCompactSpace (F x)) → ∃ f : C(X, ULift.{u} ℝ), ∀ x, f x ∈ F x) :
    HasClosedRealSelections X := by
  intro F hF hne hclosed hconv
  let e : ULift.{u} ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.ulift ℝ ℝ
  let : LocallyCompactSpace (ULift.{u} ℝ) := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let G (x : X) := e.symm '' F x
  have hGclosed (x : X) : IsClosed (G x) :=
    e.symm.toHomeomorph.isClosedMap _ (hclosed x)
  obtain ⟨g, hg⟩ := select G (lowerHemicontinuous_image_of_continuous e.symm.continuous hF)
    (fun x ↦ (hne x).image _) hGclosed (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
    (fun x ↦ (hGclosed x).locallyCompactSpace)
  refine ⟨⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩, fun x ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := hg x
  change e (g x) ∈ F x
  rw [← heq, e.apply_symm_apply]
  exact hy

/-- The compact-fiber and closed-interval characterizations in §3 combine
to characterize continuous selection for closed locally compact convex values. -/
theorem normal_countablyParacompact_pointFiniteRefinements_iff_hasLocallyCompactConvexSelections :
    (NormalSpace X ∧ CountablyParacompactSpace X ∧
      HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} X) ↔
      HasLocallyCompactConvexSelections.{u, u} X := by
  constructor
  · rintro ⟨hN, hC, hR⟩ E _ _ F hF hne hclosed hconv hloc
    obtain ⟨f, hf, _⟩ := exists_selection_extend_locallyCompact hR hF hne hclosed hconv hloc
      isClosed_empty (g := ContinuousMap.const (∅ : Set X) (0 : E)) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩
  · intro h
    have hcompact : HasCompactConvexSelections.{u, u} X :=
      fun E _ _ _ F hF hne hconv hK ↦ h E F hF hne (fun x ↦ (hK x).isClosed) hconv
        (fun x ↦ by
          let : CompactSpace (F x) := isCompact_iff_compactSpace.mp (hK x)
          infer_instance)
    obtain ⟨hN, hR⟩ := normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mpr
      hcompact
    exact ⟨hN, countablyParacompactSpace_of_hasClosedRealSelections
      (hasClosedRealSelections_of_ulift (h (ULift.{u} ℝ))), hR⟩

/-- Allowing the whole Banach target as a fiber replaces the point-finite
refinement condition by collectionwise normality, while the closed-interval
test still forces countable paracompactness. -/
theorem collectionwiseNormal_countablyParacompact_iff_hasLocallyCompactOrWholeConvexSelections :
    (CollectionwiseNormalSpace X ∧ CountablyParacompactSpace X) ↔
      HasLocallyCompactOrWholeConvexSelections.{u, u} X := by
  constructor
  · rintro ⟨hN, hC⟩ E _ _ _ F hF hne hclosed hconv hloc
    obtain ⟨f, hf, _⟩ := exists_selection_extend_locallyCompactOrWhole hN hF hne hclosed hconv hloc
      isClosed_empty (g := ContinuousMap.const (∅ : Set X) (0 : E)) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩
  · intro h
    have hcompact : HasCompactOrWholeConvexSelections.{u, u} X := by
      intro E _ _ _ F hF hne hconv hK
      refine h E F hF hne (fun x ↦ ?_) hconv
        (fun x ↦ (hK x).imp (fun hKx ↦ by
          let : CompactSpace (F x) := isCompact_iff_compactSpace.mp hKx
          infer_instance) id)
      rcases hK x with hKx | hKx
      · exact hKx.isClosed
      · rw [hKx]
        exact isClosed_univ
    refine ⟨collectionwiseNormal_of_hasCompactOrWholeConvexSelections hcompact,
      countablyParacompactSpace_of_hasClosedRealSelections (hasClosedRealSelections_of_ulift ?_)⟩
    exact fun F hF hne hclosed hconv hloc ↦
      h _ F hF hne hclosed hconv (fun x ↦ Or.inl (hloc x))

end Characterization

/-- Bing's perfectly normal example separates the two locally compact convex
selection criteria for an uncountable set of marked points. -/
theorem locallyCompactConvexSelections_bingPerfectExample {D : Type u} [Uncountable D] :
    HasLocallyCompactConvexSelections.{u, u} (BingPerfectExample D) ∧
      ¬ HasLocallyCompactOrWholeConvexSelections.{u, u} (BingPerfectExample D) := by
  refine ⟨normal_countablyParacompact_pointFiniteRefinements_iff_hasLocallyCompactConvexSelections.mp
    ⟨inferInstance, countablyParacompactSpace_of_perfectlyNormal, ?_⟩, fun h ↦ ?_⟩
  · intro ι U hU hcov hfin
    exact BingPerfectExample.exists_locallyFinite_open_refinement_of_pointCountable
      U hU hcov (fun x ↦ (hfin x).countable)
  · exact BingPerfectExample.not_collectionwiseNormalSpace
      (collectionwiseNormal_countablyParacompact_iff_hasLocallyCompactOrWholeConvexSelections.mpr h).1

/-- The countable ordinals have locally compact-or-whole convex selection
and fail the unrestricted closed convex selection theorem. -/
theorem locallyCompactOrWholeConvexSelections_firstUncountableOrdinal :
    HasLocallyCompactOrWholeConvexSelections.{1, 1} FirstUncountableOrdinal ∧
      ¬ HasClosedConvexSelections.{1, 1} FirstUncountableOrdinal := by
  let : CountablyCompactSpace FirstUncountableOrdinal := countablyCompactSpace_firstUncountableOrdinal
  let : NormalSpace FirstUncountableOrdinal := normalSpace_firstUncountableOrdinal
  exact ⟨collectionwiseNormal_countablyParacompact_iff_hasLocallyCompactOrWholeConvexSelections.mp
    ⟨collectionwiseNormalSpace_of_countablyCompactSpace, countablyParacompactSpace_of_countablyCompactSpace⟩,
    selection_properties_firstUncountableOrdinal.{1}.2.2⟩

end UWCommons.MichaelSelections
