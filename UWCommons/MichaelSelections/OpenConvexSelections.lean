module

public import UWCommons.MichaelSelections.FiniteDimensionalSelections
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import PaperLib.Topology.Compactness.Michael
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Open convex values in arbitrary Banach spaces

The finite-dimensional selection results in §3 of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>, allow nonclosed convex values. Requiring
selection for all lower hemicontinuous correspondences with nonempty open
convex values in arbitrary real Banach spaces characterizes the paracompact
Hausdorff spaces that are countable unions of closed discrete sets, among
T₁ spaces. To obtain the closed-discrete decomposition, select in the
intersection of the open unit ball of ℓ¹(X) with the positive half-space
at the coordinate indexed by the current point. This correspondence has
no continuous selection on the compact unit interval.

For a closed zero set `A` in a paracompact Hausdorff space, suppose the nonempty
convex fibers off `A` have open lower sections in a real Banach target. A continuous
prescription on `A` extends to a selection off `A` exactly when the distance from each
prescribed value to the outside fibers tends to zero. First select in their closures
using Proposition 2.3 and the closed-set construction of Example 1.3*. Then
select in the original fibers on the complement within a radius tending to zero at `A`.
The zero-set hypothesis is sharp for the universal extension property.
-/

public section

open Set Filter Topology
open scoped lp

namespace UWCommons.MichaelSelections

universe u v

variable {X : Type u}

/-- The open unit ball restricted to vectors positive at the indicated coordinate. -/
@[expose] noncomputable def positiveCoordinateBall (x : X) : Set (ℓ¹(X, ℝ)) :=
  {z | 0 < z x} ∩ Metric.ball 0 1

variable [TopologicalSpace X]

private theorem lowerHemicontinuous_positiveCoordinate [T1Space X] :
    LowerHemicontinuous (fun x : X ↦ {z : ℓ¹(X, ℝ) | 0 < z x}) := by
  classical
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨z, hz, hzU⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z hzU
  let S := {y | ε / 3 ≤ ‖z y‖} \ {x}
  have hS : S.Finite := (finite_large_lpOne_coordinates z (by positivity)).sdiff
  have hxS : x ∈ Sᶜ := fun h ↦ h.2 rfl
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxS] with y hy
  by_cases h : y = x
  · exact ⟨z, h.symm ▸ hz, hzU⟩
  have hsmall : ‖z y‖ < ε / 3 := lt_of_not_ge fun hy' ↦ hy ⟨hy', h⟩
  let w : ℓ¹(X, ℝ) := lp.single 1 y (2 * ε / 3)
  refine ⟨z + w, ?_, hεU ?_⟩
  · have hw : w y = 2 * ε / 3 := lp.single_apply_self ..
    change 0 < z y + w y
    rw [hw]
    rw [Real.norm_eq_abs, abs_lt] at hsmall
    linarith [hsmall.1]
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, lp.norm_single (by norm_num)]
    rw [Real.norm_of_nonneg (by positivity)]
    linarith

/-- The bounded positive-coordinate correspondence is lower hemicontinuous
even when the index space has no countability assumptions. -/
theorem lowerHemicontinuous_positiveCoordinateBall [T1Space X] :
    LowerHemicontinuous (positiveCoordinateBall (X := X)) :=
  lowerHemicontinuous_positiveCoordinate.inter_hasOpenCGraph (.const Metric.isOpen_ball)

omit [TopologicalSpace X] in
theorem positiveCoordinateBall_nonempty (x : X) : (positiveCoordinateBall x).Nonempty := by
  classical
  let w : ℓ¹(X, ℝ) := lp.single 1 x (1 / 2)
  refine ⟨w, ?_, ?_⟩
  · change 0 < w x
    have hw : w x = 1 / 2 := lp.single_apply_self ..
    rw [hw]
    norm_num
  · rw [Metric.mem_ball, dist_zero_right]
    change ‖lp.single (E := fun _ : X ↦ ℝ) 1 x (1 / 2)‖ < _
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
    norm_num

omit [TopologicalSpace X] in
theorem positiveCoordinateBall_isOpen (x : X) : IsOpen (positiveCoordinateBall x) :=
  (isOpen_Ioi.preimage (lp.lipschitzWith_one_eval 1 x).continuous).inter Metric.isOpen_ball

omit [TopologicalSpace X] in
theorem positiveCoordinateBall_convex (x : X) : Convex ℝ (positiveCoordinateBall x) :=
  ((convex_Ioi (0 : ℝ)).linear_preimage (lp.evalCLM ℝ (fun _ : X ↦ ℝ) 1 x).toLinearMap).inter
    (convex_ball _ _)

private theorem isClosed_and_isDiscrete_of_positive_threshold [T1Space X]
    (f : C(X, ℓ¹(X, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    IsClosed {x | ε ≤ f x x} ∧ IsDiscrete {x | ε ≤ f x x} := by
  rw [isClosed_and_discrete_iff]
  intro x
  rw [disjoint_principal_right]
  let S := {y | ε / 2 ≤ ‖f x y‖} \ {x}
  have hS : S.Finite := (finite_large_lpOne_coordinates (f x) (by positivity)).sdiff
  have hxS : x ∈ Sᶜ := fun h ↦ h.2 rfl
  have hclose : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε / 2 :=
    f.continuous.continuousAt (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hclose.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (hS.isClosed.isOpen_compl.mem_nhds hxS),
    self_mem_nhdsWithin (s := ({x} : Set X)ᶜ)] with y hdist hmem hne hle
  have h₁ : ‖f x y‖ < ε / 2 := lt_of_not_ge fun hy ↦ hmem ⟨hy, hne⟩
  have h₂ : dist (f y y) (f x y) < ε / 2 :=
    ((lp.lipschitzWith_one_eval 1 y).dist_le_mul (f y) (f x)).trans_lt (by simpa using hdist)
  change ε ≤ f y y at hle
  have h₃ : ‖f y y‖ ≤ ‖f y y - f x y‖ + ‖f x y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f y y - f x y) (f x y)
  rw [dist_eq_norm] at h₂
  have h₄ : f y y ≤ ‖f y y‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (f y y)
  linarith

/-- A continuous positive diagonal in ℓ¹(X) gives a countable decomposition of
the index space into closed discrete sets. Each set consists of the points
whose diagonal entry meets a fixed positive threshold. -/
theorem exists_closedDiscrete_cover_of_positive_diagonal [T1Space X]
    (f : C(X, ℓ¹(X, ℝ))) (hf : ∀ x, 0 < f x x) :
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) ∧ ⋃ n, K n = univ := by
  let K (n : ℕ) := {x | 1 / ((n : ℝ) + 1) ≤ f x x}
  refine ⟨K, fun n ↦ isClosed_and_isDiscrete_of_positive_threshold f (by positivity), ?_⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hf x)
  exact mem_iUnion.mpr ⟨n, hn.le⟩

/-- For a T₁ domain the open convex selection property in all real Banach
spaces is equivalent to being paracompact Hausdorff and a countable union
of closed discrete sets. -/
theorem hasOpenConvexSelections_iff_paracompactHausdorff_closedDiscrete_cover [T1Space X] :
    HasOpenConvexSelections.{u, u} X ↔ T2Space X ∧ ParacompactSpace X ∧
      (∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) ∧ ⋃ n, K n = univ) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h (ℓ¹(X, ℝ)) positiveCoordinateBall lowerHemicontinuous_positiveCoordinateBall
      positiveCoordinateBall_nonempty positiveCoordinateBall_convex positiveCoordinateBall_isOpen
    obtain ⟨K, hK, hcover⟩ := exists_closedDiscrete_cover_of_positive_diagonal f (fun x ↦ (hf x).1)
    let : CollectionwiseNormalSpace X := collectionwiseNormal_of_hasOpenConvexSelections h
    exact ⟨inferInstance, paracompactSpace_of_collectionwiseNormal_closedDiscrete_cover hK hcover,
      K, hK, hcover⟩
  · rintro ⟨hT2, hpara, K, hK, hcover⟩ E _ _ _ F hF hne hconv ho
    let : T2Space X := hT2
    let : ParacompactSpace X := hpara
    have hvalues (x : X) : IsClosed (F x) ∨
        IsClosed (affineSpan ℝ (F x) : Set E) ∧ (intrinsicInterior ℝ (F x)).Nonempty := by
      refine Or.inr ⟨?_, ?_⟩
      · rw [(ho x).affineSpan_eq_top (hne x), AffineSubspace.top_coe]
        exact isClosed_univ
      · obtain ⟨y, hy⟩ := hne x
        exact ⟨y, TauCeti.mem_intrinsicInterior_iff_eventually.mpr
          ⟨subset_affineSpan _ _ hy, Filter.mem_of_superset ((ho x).mem_nhds hy) fun _ hz _ ↦ hz⟩⟩
    obtain ⟨f, hf, _⟩ := exists_selection_of_closedDiscrete_cover hK hcover hF hne hconv hvalues
    exact ⟨f, hf⟩

/-- The positive-coordinate correspondence on a nonempty perfect Baire space
has no continuous selection. A closed discrete set has empty interior in
such a space, so countably many of them cannot cover it. -/
theorem not_exists_positiveCoordinateBall_selection [T1Space X] [Nonempty X]
    [PerfectSpace X] [BaireSpace X] :
    ¬ ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ positiveCoordinateBall x := by
  rintro ⟨f, hf⟩
  obtain ⟨K, hK, hcover⟩ := exists_closedDiscrete_cover_of_positive_diagonal f
    (fun x ↦ (hf x).1)
  have hnowhere (n : ℕ) : IsNowhereDense (K n) := by
    apply (hK n).1.isNowhereDense_iff.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hs : Disjoint (𝓝[≠] x) (𝓟 (K n)) :=
      (isClosed_and_discrete_iff.mp (hK n)) x
    have hk : K n ∈ 𝓝[≠] x := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)
    have hkc : (K n)ᶜ ∈ 𝓝[≠] x := disjoint_principal_right.mp hs
    exact (Filter.nonempty_of_mem (inter_mem hk hkc)).ne_empty (inter_compl_self _)
  have hm : IsMeagre (univ : Set X) := hcover ▸ isMeagre_iUnion (fun n ↦ (hnowhere n).isMeagre)
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hm

/-- Even on the compact unit interval, nonempty bounded open convex values
and lower hemicontinuity do not suffice for selection in every Banach space. -/
theorem exists_boundedOpenConvex_no_selection_unitInterval :
    ∃ F : unitInterval → Set (ℓ¹(unitInterval, ℝ)), LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty) ∧ (∀ x, IsOpen (F x)) ∧ (∀ x, Convex ℝ (F x)) ∧
      (∀ x, F x ⊆ Metric.ball 0 1) ∧ ¬ ∃ f : C(unitInterval, ℓ¹(unitInterval, ℝ)), ∀ x, f x ∈ F x :=
  ⟨positiveCoordinateBall, lowerHemicontinuous_positiveCoordinateBall,
    positiveCoordinateBall_nonempty, positiveCoordinateBall_isOpen, positiveCoordinateBall_convex,
    fun _ ↦ inter_subset_right, not_exists_positiveCoordinateBall_selection⟩

section ZeroSetPrescription

variable [T2Space X] [ParacompactSpace X]

/-- The complement of a `Gδ` in a paracompact Hausdorff space is paracompact.
Refining an open cover on the closed pieces of the complement gives a σ-locally finite
open refinement. -/
theorem paracompactSpace_compl_of_isGDelta {A : Set X} (hG : IsGδ A) :
    ParacompactSpace (Aᶜ : Set X) := by
  classical
  apply paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mpr
  intro ι U hUo hUc
  obtain ⟨W, hWo, hWU⟩ := hG.eq_iInter_nat
  choose B hBo hBU using fun i ↦ isOpen_induced_iff.mp (hUo i)
  have hAC : Aᶜ ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hUc (⟨x, hx⟩ : (Aᶜ : Set X))
    exact mem_iUnion.mpr ⟨i, show (⟨x, hx⟩ : (Aᶜ : Set X)) ∈ Subtype.val ⁻¹' B i by rwa [hBU i]⟩
  have hWc : ⋃ n, (W n)ᶜ = Aᶜ := by rw [← compl_iInter, ← hWU]
  choose V hVo hVc hVlf hVB using fun n ↦ precise_refinement_set (hWo n).isClosed_compl B hBo
    ((subset_iUnion (fun k ↦ (W k)ᶜ) n).trans (hWc ▸ hAC))
  let S (k : ℕ × ι) : Set (Aᶜ : Set X) := Subtype.val ⁻¹' V k.1 k.2
  refine ⟨ℕ × ι, S, fun k ↦ (hVo k.1 k.2).preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · apply iUnion_eq_univ_iff.mpr
    intro x
    have hx : x.val ∈ ⋃ n, (W n)ᶜ := by rw [hWc]; exact x.property
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVc n hn)
    exact ⟨(n, i), hi⟩
  · refine ⟨fun n ↦ {k | k.1 = n}, iUnion_eq_univ_iff.mpr (fun k ↦ ⟨k.1, rfl⟩), ?_⟩
    intro n
    let q : {k : ℕ × ι | k.1 = n} → ι := fun k ↦ k.val.2
    have hq : Function.Injective q := by
      intro j k heq
      exact Subtype.ext (Prod.ext (j.property.trans k.property.symm) heq)
    have hlf := ((hVlf n).preimage_continuous (continuous_subtype_val :
      Continuous (Subtype.val : (Aᶜ : Set X) → X))).comp_injective hq
    convert hlf using 1
    funext k
    change Subtype.val ⁻¹' V k.val.1 k.val.2 = Subtype.val ⁻¹' V n k.val.2
    rw [show k.val.1 = n from k.property]
  · intro k
    refine ⟨k.2, ?_⟩
    rw [← hBU k.2]
    exact preimage_mono (hVB k.1 k.2)

/-- Closed-set extension under the open-lower-section hypothesis is governed by the
same boundary condition as for closed convex values, provided the prescribed subset
is a zero set. The extension is a selection in the original, possibly nonclosed fibers. -/
theorem exists_selection_off_zeroSet_iff_of_hasOpenLowerSections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set X} {u : C(X, ℝ)} (hA : A = u ⁻¹' {0}) {F : X → Set E}
    (hF : HasOpenLowerSections ((Aᶜ : Set X).domRestrict F))
    (hne : ∀ x ∉ A, (F x).Nonempty) (hconv : ∀ x ∉ A, Convex ℝ (F x)) (g : C(A, E)) :
    (∃ f : C(X, E), (∀ x ∉ A, f x ∈ F x) ∧ f.restrict A = g) ↔
      ∀ a : A, Tendsto (fun x ↦ Metric.infEDist (g a) (F x)) (𝓝[Aᶜ] a.val) (𝓝 0) := by
  have hAc : IsClosed A := hA ▸ isClosed_singleton.preimage u.continuous
  have hcl : LowerHemicontinuousOn (fun x ↦ closure (F x)) Aᶜ :=
    lowerHemicontinuous_restrict_iff.mp hF.lowerHemicontinuous.closure
  have hcriterion := exists_selection_off_closed_iff_tendsto_infEDist hAc hcl
    (fun x hx ↦ (hne x hx).mono subset_closure) (fun _ _ ↦ isClosed_closure)
    (fun x hx ↦ (hconv x hx).closure) g
  simp only [Metric.infEDist_closure] at hcriterion
  constructor
  · rintro ⟨f, hf, hfg⟩
    exact hcriterion.mp ⟨f, fun x hx ↦ subset_closure (hf x hx), hfg⟩
  · intro hboundary
    obtain ⟨c, hc, hcg⟩ := hcriterion.mpr hboundary
    let : ParacompactSpace (Aᶜ : Set X) := paracompactSpace_compl_of_isGDelta
      (hA ▸ IsGδ.preimage u.continuous isClosed_singleton.isGδ)
    have hu : ∀ x : X, x ∈ A ↔ u x = 0 := fun x ↦ by rw [hA]; rfl
    let G (x : (Aᶜ : Set X)) := F x.val ∩ Metric.ball (c x.val) |u x.val|
    have hG : HasOpenLowerSections G := by
      apply hasOpenLowerSections_iff_isOpen.mpr
      intro y
      exact (hF.isOpen y).inter (isOpen_lt
        (continuous_const.dist (c.continuous.comp continuous_subtype_val))
        (u.continuous.abs.comp continuous_subtype_val))
    have hGne (x : (Aᶜ : Set X)) : (G x).Nonempty := by
      have hr : 0 < |u x.val| := abs_pos.mpr fun hx ↦ x.property ((hu x.val).mpr hx)
      obtain ⟨y, hy, hyr⟩ := Metric.mem_closure_iff.mp (hc x.val x.property) _ hr
      exact ⟨y, hy, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
    obtain ⟨k, hk, hkG⟩ := hG.exists_continuous_selection hGne
      (fun x ↦ (hconv x.val x.property).inter (convex_ball _ _))
    classical
    let f (x : X) := if hx : x ∈ Aᶜ then k ⟨x, hx⟩ else c x
    have hfc (x : X) : dist (f x) (c x) ≤ |u x| := by
      by_cases hx : x ∈ Aᶜ
      · simpa only [f, dite_eq_left hx] using (Metric.mem_ball.mp (hkG ⟨x, hx⟩).2).le
      · rw [show f x = c x from dite_eq_right hx, dist_self]
        exact abs_nonneg _
    have hfo (x : (Aᶜ : Set X)) : f x.val = k x := dite_eq_left x.property
    have hfA (x : A) : f x.val = c x.val := dite_eq_right (not_not_intro x.property)
    have hcont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ A
      · rw [ContinuousAt, hfA ⟨x, hx⟩, Metric.tendsto_nhds]
        intro ε hε
        have hcε : ∀ᶠ y in 𝓝 x, dist (c y) (c x) < ε / 2 :=
          Metric.tendsto_nhds.mp c.continuous.continuousAt _ (by positivity)
        have huε : ∀ᶠ y in 𝓝 x, |u y| < ε / 2 :=
          (isOpen_lt u.continuous.abs continuous_const).mem_nhds (by simp [(hu x).mp hx, hε])
        filter_upwards [hcε, huε] with y hyc hyu
        linarith [dist_triangle (f y) (c y) (c x), hfc y]
      · have hfRestrict : Continuous (fun y : (Aᶜ : Set X) ↦ f y.val) := by
          rw [funext hfo]
          exact hk
        exact (continuousOn_iff_continuous_domRestrict.mpr hfRestrict x hx).continuousAt
          (hAc.isOpen_compl.mem_nhds hx)
    refine ⟨⟨f, hcont⟩, fun x hx ↦ ?_, ContinuousMap.ext fun a ↦ ?_⟩
    · change f x ∈ F x
      exact (hfo ⟨x, hx⟩).symm ▸ (hkG ⟨x, hx⟩).1
    · exact (hfA a).trans (DFunLike.congr_fun hcg a)

/-- A closed subset has the universal compatible extension property for convex fibers
with open lower sections off it exactly when it is a zero set. For necessity, use
the constant fiber `(0, ∞)` off the prescribed subset and prescribe zero on it. -/
theorem zeroSet_iff_hasOpenLowerSectionSelectionExtensions {A : Set X} :
    (∃ u : C(X, ℝ), A = u ⁻¹' {0}) ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), HasOpenLowerSections ((Aᶜ : Set X).domRestrict F) →
          (∀ x ∉ A, (F x).Nonempty) → (∀ x ∉ A, Convex ℝ (F x)) →
          ∀ g : C(A, E),
            (∀ a : A, Tendsto (fun x ↦ Metric.infEDist (g a) (F x)) (𝓝[Aᶜ] a.val) (𝓝 0)) →
              ∃ f : C(X, E), (∀ x ∉ A, f x ∈ F x) ∧ f.restrict A = g := by
  constructor
  · rintro ⟨u, hu⟩ E _ _ _ F hF hne hconv g hboundary
    exact (exists_selection_off_zeroSet_iff_of_hasOpenLowerSections hu hF hne hconv g).mpr hboundary
  · intro h
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let F : X → Set (ULift.{v} ℝ) := fun _ ↦ e.symm '' Ioi 0
    let g : C(A, ULift.{v} ℝ) := ContinuousMap.const _ (e.symm 0)
    have hF : HasOpenLowerSections ((Aᶜ : Set X).domRestrict F) := by
      rw [hasOpenLowerSections_restrict_iff]
      exact HasOpenLowerSectionsOn.const
    have hd : Metric.infEDist (e.symm 0) (e.symm '' Ioi 0) = 0 := by
      have hIso : Isometry (e.symm : ℝ → ULift.{v} ℝ) := by
        intro x y
        change edist (ULift.up.{v, 0} x) (ULift.up.{v, 0} y) = edist x y
        rfl
      rw [Metric.infEDist_image hIso]
      rw [← Metric.infEDist_closure, closure_Ioi]
      exact Metric.infEDist_zero_of_mem self_mem_Ici
    have hboundary (a : A) :
        Tendsto (fun x ↦ Metric.infEDist (g a) (F x)) (𝓝[Aᶜ] a.val) (𝓝 0) := by
      simpa only [g, ContinuousMap.const_apply, F, hd] using tendsto_const_nhds
    obtain ⟨f, hf, hfg⟩ := h (ULift.{v} ℝ) F hF
      (fun _ _ ↦ (nonempty_Ioi.image e.symm))
      (fun _ _ ↦ (convex_Ioi 0).linear_image e.symm.toLinearMap) g hboundary
    refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, Set.ext fun x ↦ ?_⟩
    change x ∈ A ↔ e (f x) = 0
    constructor
    · intro hx
      have hzero : f x = e.symm 0 := by
        simpa [g] using DFunLike.congr_fun hfg ⟨x, hx⟩
      simp [hzero]
    · intro hz
      by_contra hAx
      obtain ⟨y, hy, hfy⟩ := hf x hAx
      have hpositive : 0 < e (f x) := by
        rw [← hfy, e.apply_symm_apply]
        exact hy
      exact (ne_of_gt hpositive) hz

end ZeroSetPrescription

end UWCommons.MichaelSelections
