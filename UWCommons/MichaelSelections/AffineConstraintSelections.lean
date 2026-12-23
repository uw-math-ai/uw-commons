module

public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Normed.Affine.Convex
import PaperLib.Analysis.Convex.UniformConvergence

/-!
# Continuous selections satisfying affine constraints

Let `F` be a lower hemicontinuous correspondence with nonempty complete convex
values in a first-countable Hausdorff locally convex real space. Let `L` be a
jointly continuous family of affine maps into a finite-dimensional real
normed space. If `b` is continuous and `b x` belongs to the interior of
`L x '' F x` for every `x`, then the feasible correspondence
`F x ∩ L x ⁻¹' {b x}` is lower hemicontinuous. On a normal paracompact
domain every continuous feasible selection on a closed subset extends to a
continuous feasible selection on the entire domain.

This applies Theorem 3.2″ and the closed-set prescription of Example 1.3* in
Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63**
(1956), 361–382, <https://doi.org/10.2307/1969615>. The hypothesis tests the
image of the entire fiber. Convexity lets one move a finite simplex of
preimages toward any particular feasible point while keeping its image
around the required value. Stability of the image simplex then gives
lower hemicontinuity for the exact equality constraint.

In finite-dimensional targets, the same stability of interior balls lets
constant prescriptions detect closedness of the graph when every fiber has
nonempty interior. If a point outside a fiber is approached by feasible
pairs, a short step from it toward an interior point still lies outside that
fiber. Nearby fibers containing both the nearby feasible value and the
interior ball must contain the fixed point reached by that step.
-/

public section

open Filter Set Topology

namespace UWCommons.MichaelSelections

section Image

variable {X E Y : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]

/-- Taking the image of each fiber by a jointly continuous family preserves
lower hemicontinuity. -/
theorem lowerHemicontinuous_image_of_jointly_continuous {F : X → Set E}
    (hF : LowerHemicontinuous F) {L : X → E → Y}
    (hL : Continuous (fun p : X × E ↦ L p.1 p.2)) :
    LowerHemicontinuous (fun x ↦ L x '' F x) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨_, ⟨z, hz, rfl⟩, hzU⟩
  obtain ⟨V, W, hV, hW, hxV, hzW, hVW⟩ :=
    isOpen_prod_iff.mp (hU.preimage hL) x z hzU
  have hhit := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF W hW
  filter_upwards [hV.mem_nhds hxV, hhit.mem_nhds ⟨z, hz, hzW⟩]
    with q hq ⟨w, hwF, hwW⟩
  have hwU : (q, w) ∈ (fun p : X × E ↦ L p.1 p.2) ⁻¹' U :=
    hVW (mk_mem_prod hq hwW)
  exact ⟨L q w, mem_image_of_mem _ hwF, hwU⟩

/-- The fiberwise product of two lower hemicontinuous correspondences is
lower hemicontinuous. -/
theorem lowerHemicontinuous_prod_of_lowerHemicontinuous {F : X → Set E} {G : X → Set Y}
    (hF : LowerHemicontinuous F) (hG : LowerHemicontinuous G) :
    LowerHemicontinuous (fun x ↦ F x ×ˢ G x) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨z, w⟩, ⟨hz, hw⟩, hzw⟩
  obtain ⟨V, W, hV, hW, hzV, hwW, hVW⟩ := isOpen_prod_iff.mp hU z w hzw
  have hVhit := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF V hV
  have hWhit := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hG W hW
  filter_upwards [hVhit.mem_nhds ⟨z, hz, hzV⟩, hWhit.mem_nhds ⟨w, hw, hwW⟩]
    with q ⟨z', hz'F, hz'V⟩ ⟨w', hw'G, hw'W⟩
  exact ⟨(z', w'), ⟨hz'F, hw'G⟩, hVW (mk_mem_prod hz'V hw'W)⟩

end Image

section Interior

variable {X Y : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- An interior point of one convex value lies in a fixed ball contained
in all nearby values. -/
theorem exists_eventually_ball_subset_of_mem_interior {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x)) {x : X} {y : Y}
    (hy : y ∈ interior (F x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 x, Metric.ball y r ⊆ F q := by
  obtain ⟨b, hyb, hbF⟩ := exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyb)
  have hvertex : ∀ i, b i ∈ F x :=
    fun i ↦ hbF (subset_convexHull ℝ _ (mem_range_self i))
  have hhit : ∀ᶠ q in 𝓝 x, ∀ i, (F q ∩ Metric.ball (b i) (r / 3)).Nonempty :=
    eventually_all.mpr fun i ↦
      (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ Metric.isOpen_ball).mem_nhds
        ⟨b i, hvertex i, Metric.mem_ball_self (by positivity)⟩
  refine ⟨r / 3, by positivity, hhit.mono ?_⟩
  intro q hq
  choose v hv using hq
  exact (Convex.ball_subset_convexHull_of_dist_lt hr hrb
    (fun i ↦ (hv i).2)).trans (convexHull_min (range_subset_iff.mpr fun i ↦ (hv i).1) (hc q))

/-- The interior fibers of a finite-dimensional convex lower hemicontinuous
correspondence have open graph. -/
theorem isOpen_graph_interior_of_lowerHemicontinuous {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x)) :
    IsOpen {p : X × Y | p.2 ∈ interior (F p.1)} := by
  rw [isOpen_prod_iff]
  intro x y hy
  obtain ⟨r, hr, hball⟩ := exists_eventually_ball_subset_of_mem_interior hF hc hy
  obtain ⟨V, hVW, hV, hxV⟩ := eventually_nhds_iff.mp hball
  refine ⟨V, Metric.ball y r, hV, Metric.isOpen_ball, hxV, Metric.mem_ball_self hr, ?_⟩
  intro p hp
  exact interior_maximal (hVW p.1 hp.1) Metric.isOpen_ball hp.2

/-- When every fiber has nonempty interior in a finite-dimensional space,
closedness of the graph is equivalent to closedness of every lower section. -/
theorem isClosed_graph_iff_isClosed_lower_sections_of_nonempty_interior
    {F : X → Set Y} (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hclosed : ∀ x, IsClosed (F x)) (hint : ∀ x, (interior (F x)).Nonempty) :
    IsClosed {p : X × Y | p.2 ∈ F p.1} ↔ ∀ y : Y, IsClosed {x | y ∈ F x} := by
  constructor
  · intro h y
    exact h.preimage (continuous_id.prodMk continuous_const)
  · intro h
    apply closure_subset_iff_isClosed.mp
    rintro ⟨x, y⟩ hxy
    by_contra hy
    change y ∉ F x at hy
    obtain ⟨z, hz⟩ := hint x
    obtain ⟨r, hr, hball⟩ := exists_eventually_ball_subset_of_mem_interior hF hc hz
    let move : ℝ → Y := fun t ↦ (1 - t) • y + t • z
    have hmove : Continuous move := by dsimp [move]; fun_prop
    have hstart : move 0 ∉ F x := by simpa [move] using hy
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp
      ((hclosed x).isOpen_compl.preimage hmove) 0 hstart
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε zero_lt_one)
    have ht1 : t < 1 := ht.trans_le (min_le_right _ _)
    let w := move t
    have hw : w ∉ F x := hε' (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht.trans_le (min_le_left _ _))
    let v : Y → Y := fun a ↦ t⁻¹ • (w - (1 - t) • a)
    have hv : Continuous v := by dsimp [v]; fun_prop
    have hvy : v y = z := by
      dsimp [v, w, move]
      rw [add_sub_cancel_left, inv_smul_smul₀ ht0.ne']
    have hV : v ⁻¹' Metric.ball z r ∈ 𝓝 y := by
      apply hv.continuousAt
      rw [hvy]
      exact Metric.ball_mem_nhds z hr
    have hx : x ∈ closure {q | w ∈ F q} := by
      apply mem_closure_iff_nhds.mpr
      intro U hU
      have hprod := mem_nhds_prod_iff.mpr
        ⟨U ∩ {q | Metric.ball z r ⊆ F q}, inter_mem hU hball,
          v ⁻¹' Metric.ball z r, hV, Subset.rfl⟩
      obtain ⟨⟨q, a⟩, ⟨⟨hqU, hqball⟩, haV⟩, ha⟩ := mem_closure_iff_nhds.mp hxy _ hprod
      have hb : v a ∈ F q := hqball haV
      have hw_eq : (1 - t) • a + t • v a = w := by
        dsimp [v]
        rw [smul_inv_smul₀ ht0.ne', add_sub_cancel]
      refine ⟨q, hqU, ?_⟩
      change w ∈ F q
      rw [← hw_eq]
      exact hc q ha hb (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel _ _)
    rw [(h w).closure_eq] at hx
    exact hw hx

/-- The interior image condition holds on an open subset of the space of
parameters and right-hand sides. -/
theorem isOpen_affineConstraint_interiorImage
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {F : X → Set E} {L : X → E →ᵃ[ℝ] Y} (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hL : Continuous (fun p : X × E ↦ L p.1 p.2)) :
    IsOpen {p : X × Y | p.2 ∈ interior (L p.1 '' F p.1)} :=
  isOpen_graph_interior_of_lowerHemicontinuous
    (lowerHemicontinuous_image_of_jointly_continuous hF hL)
    (fun x ↦ (hc x).affine_image (L x))

end Interior

section LocalImage

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A feasible point over an interior image value still sees an interior
image value after the fiber is restricted to any convex neighborhood of
that point. -/
theorem mem_interior_affine_image_inter_of_mem_nhds {D V : Set E} (hD : Convex ℝ D)
    (hV : Convex ℝ V) {L : E →ᵃ[ℝ] Y} {z : E} (hz : z ∈ D) (hzV : V ∈ 𝓝 z)
    (hy : L z ∈ interior (L '' D)) :
    L z ∈ interior (L '' (D ∩ V)) := by
  obtain ⟨b, hb, hbD⟩ := exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp hy)
  have hlift : ∀ i, ∃ w ∈ D, L w = b i :=
    fun i ↦ hbD (subset_convexHull ℝ _ (mem_range_self i))
  choose w hwD hw using hlift
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, t • (w i - z) + z ∈ V := by
    refine eventually_all.mpr fun i ↦ ?_
    have ht : Continuous (fun t : ℝ ↦ t • (w i - z) + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    exact ht.continuousAt (by simpa using hzV)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hnear
  let t := min (ε / 2) 1
  have ht : 0 < t := lt_min (half_pos hε) zero_lt_one
  have ht1 : t ≤ 1 := min_le_right ..
  have htV : ∀ i, t • (w i - z) + z ∈ V := hεV <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  let H := AffineMap.homothety (L z) t
  have hHopen : IsOpenMap H := by
    change IsOpenMap (fun y : Y ↦ t • (y - L z) + L z)
    exact (isOpenMap_add_right (L z)).comp ((isOpenMap_smul₀ ht.ne').comp (isOpenMap_sub_right _))
  have hHmap : MapsTo H (convexHull ℝ (range b)) (L '' (D ∩ V)) := by
    change convexHull ℝ (range b) ⊆ H ⁻¹' (L '' (D ∩ V))
    rw [← image_subset_iff, H.image_convexHull]
    refine convexHull_min ?_ ((hD.inter hV).affine_image L)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨t • (w i - z) + z, ⟨?_, htV i⟩, ?_⟩
    · convert hD hz (hwD i) (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t) using 1
      rw [smul_sub, sub_smul, one_smul]
      abel
    · calc
        L (t • (w i - z) + z) = L (AffineMap.homothety z t (w i)) := rfl
        _ = AffineMap.homothety (L z) t (L (w i)) := by
          rw [AffineMap.homothety_apply, AffineMap.homothety_apply, AffineMap.map_vadd,
            map_smul, L.linear_apply_vsub]
        _ = H (b i) := by rw [hw i]
  simpa [H] using hHopen.mapsTo_interior hHmap hb

end LocalImage

section Constraint

variable {X E Y : Type*} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : X → Set E} {L : X → E →ᵃ[ℝ] Y} {b : X → Y}

/-- Exact affine constraints preserve lower hemicontinuity when the required
value is interior to the image of each convex fiber. -/
theorem lowerHemicontinuous_affineConstraint (hF : LowerHemicontinuous F)
    (hc : ∀ x, Convex ℝ (F x)) (hL : Continuous (fun p : X × E ↦ L p.1 p.2))
    (hb : Continuous b) (hint : ∀ x, b x ∈ interior (L x '' F x)) :
    LowerHemicontinuous (fun x ↦ F x ∩ L x ⁻¹' {b x}) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, ⟨hz, hzb⟩, hzU⟩
  have heq : L x z = b x := hzb
  obtain ⟨W, ⟨hWz, hWc⟩, hWU⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) z).mem_iff.mp (hU.mem_nhds hzU)
  let V := interior W
  have hVz : z ∈ V := mem_interior_iff_mem_nhds.mpr hWz
  have hVopen : IsOpen V := isOpen_interior
  have hVc : Convex ℝ V := hWc.interior
  have hVU : V ⊆ U := interior_subset.trans hWU
  have hG : LowerHemicontinuous (fun q ↦ L q '' (F q ∩ V)) :=
    lowerHemicontinuous_image_of_jointly_continuous
      (hF.inter_hasOpenCGraph (.const hVopen)) hL
  have hGc : ∀ q, Convex ℝ (L q '' (F q ∩ V)) :=
    fun q ↦ ((hc q).inter hVc).affine_image (L q)
  have hxi : b x ∈ interior (L x '' (F x ∩ V)) := by
    rw [← heq]
    exact mem_interior_affine_image_inter_of_mem_nhds (hc x) hVc hz
      (hVopen.mem_nhds hVz) (heq.symm ▸ hint x)
  have hopen : IsOpen {q | b q ∈ interior (L q '' (F q ∩ V))} :=
    (isOpen_graph_interior_of_lowerHemicontinuous hG hGc).preimage (continuous_id.prodMk hb)
  filter_upwards [hopen.mem_nhds hxi] with q hq
  obtain ⟨v, ⟨hvF, hvV⟩, hvb⟩ := interior_subset hq
  exact ⟨v, ⟨hvF, hvb⟩, hVU hvV⟩

end Constraint

section Extension

open UniformSpace

variable {X E Y : Type*} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : X → Set E} {L : X → E →ᵃ[ℝ] Y}

/-- A feasible prescription on a closed set extends to a continuous
selection of complete convex fibers subject to an exact affine equation. -/
theorem exists_affineConstraint_selection_extend [NormalSpace X] [ParacompactSpace X]
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hcomplete : ∀ x, IsComplete (F x))
    (hL : Continuous (fun p : X × E ↦ L p.1 p.2)) {b : C(X, Y)}
    (hb : ∀ x, b x ∈ interior (L x '' F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hgF : ∀ a : A, g a ∈ F a) (hgL : ∀ a : A, L a (g a) = b a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ (∀ x, L x (f x) = b x) ∧ f.restrict A = g := by
  have hLx (x : X) : Continuous (L x) :=
    hL.comp (continuous_const.prodMk continuous_id)
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend_of_isComplete
    (lowerHemicontinuous_affineConstraint hF hc hL b.continuous hb)
    (fun x ↦ by
      obtain ⟨z, hz, hzb⟩ := interior_subset (hb x)
      exact ⟨z, hz, hzb⟩)
    (fun x l hl hle ↦ by
      obtain ⟨z, hz, hlim⟩ := hcomplete x l hl (hle.trans (principal_mono.mpr inter_subset_left))
      have hclosed : IsClosed (L x ⁻¹' {b x}) := isClosed_singleton.preimage (hLx x)
      have hright := hle.trans (principal_mono.mpr inter_subset_right)
      exact ⟨z, ⟨hz, isClosed_iff_clusterPt.mp hclosed z (hl.1.mono (le_inf hlim hright))⟩, hlim⟩)
    (fun x ↦ (hc x).inter ((convex_singleton (b x)).affine_preimage (L x)))
    hA (g := g) (fun a ↦ ⟨hgF a, hgL a⟩)
  exact ⟨f, fun x ↦ (hf x).1, fun x ↦ (hf x).2, hfg⟩

/-- In a separable Fréchet space, a feasible prescription extends under
normality alone if the original fibers are compact. -/
theorem exists_affineConstraint_selection_extend_of_isCompact [NormalSpace X]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hcompact : ∀ x, IsCompact (F x))
    (hL : Continuous (fun p : X × E ↦ L p.1 p.2)) {b : C(X, Y)}
    (hb : ∀ x, b x ∈ interior (L x '' F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hgF : ∀ a : A, g a ∈ F a) (hgL : ∀ a : A, L a (g a) = b a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ (∀ x, L x (f x) = b x) ∧ f.restrict A = g := by
  have hLx (x : X) : Continuous (L x) :=
    hL.comp (continuous_const.prodMk continuous_id)
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
    (lowerHemicontinuous_affineConstraint hF hc hL b.continuous hb)
    (fun x ↦ by
      obtain ⟨z, hz, hzb⟩ := interior_subset (hb x)
      exact ⟨z, hz, hzb⟩)
    (fun x ↦ (hc x).inter ((convex_singleton (b x)).affine_preimage (L x)))
    (fun x ↦ Or.inl ((hcompact x).inter_right (isClosed_singleton.preimage (hLx x))))
    hA (g := g) (fun a ↦ ⟨hgF a, hgL a⟩)
  exact ⟨f, fun x ↦ (hf x).1, fun x ↦ (hf x).2, hfg⟩

/-- A feasible prescription can retain both an exact affine equality and
weak convex inequalities indexed by a compact space. The image interior
condition handles the equality. Strict feasibility within the slice
handles the inequalities, even when some prescribed values attain equality. -/
theorem exists_affineConstraint_selection_extend_with_inequalities
    [NormalSpace X] [ParacompactSpace X] [CompleteSpace E]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hcl : ∀ x, IsClosed (F x))
    (hL : Continuous (fun p : X × E ↦ L p.1 p.2)) {b : C(X, Y)}
    (hb : ∀ x, b x ∈ interior (L x '' F x))
    {u : K × (X × E) → ℝ} (hu : Continuous u)
    (huconv : ∀ i x, ConvexOn ℝ (F x) (fun z ↦ u (i, (x, z))))
    {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hstrict : ∀ x, ∃ z ∈ F x, L x z = b x ∧ ∀ i, u (i, (x, z)) < r x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a ∧ L a (g a) = b a ∧ ∀ i, u (i, (a, g a)) ≤ r a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∧ L x (f x) = b x ∧ ∀ i, u (i, (x, f x)) ≤ r x) ∧
      f.restrict A = g := by
  let S (x : X) := F x ∩ L x ⁻¹' {b x}
  have hS : LowerHemicontinuous S :=
    lowerHemicontinuous_affineConstraint hF hc hL b.continuous hb
  have hLx (x : X) : Continuous (L x) :=
    hL.comp (continuous_const.prodMk continuous_id)
  have hScl (x : X) : IsClosed (S x) :=
    (hcl x).inter (isClosed_singleton.preimage (hLx x))
  have hSc (x : X) : Convex ℝ (S x) :=
    (hc x).inter ((convex_singleton (b x)).affine_preimage (L x))
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_of_compact_convex_inequalities hS hScl hSc hu
    (fun i x ↦ (huconv i x).subset inter_subset_left (hSc x)) hr
    (fun x ↦ by
      obtain ⟨z, hz, hzb, hzr⟩ := hstrict x
      exact ⟨z, ⟨hz, hzb⟩, hzr⟩)
    hA (g := g) (fun a ↦ ⟨⟨(hg a).1, (hg a).2.1⟩, (hg a).2.2⟩)
  exact ⟨f, fun x ↦ ⟨(hf x).1.1, (hf x).1.2, (hf x).2⟩, hfg⟩

/-- Lifts of any continuous family of regular right-hand sides can be
prescribed on a closed subset of the parameter space. The correspondence's
original domain does not need a separation or covering hypothesis. -/
theorem exists_affineConstraint_family_extend {P : Type*} [TopologicalSpace P]
    [NormalSpace P] [ParacompactSpace P]
    (hF : LowerHemicontinuous F) (hc : ∀ x, Convex ℝ (F x))
    (hcomplete : ∀ x, IsComplete (F x)) (hL : Continuous (fun p : X × E ↦ L p.1 p.2))
    {d : C(P, X × Y)} (hd : ∀ p, (d p).2 ∈ interior (L (d p).1 '' F (d p).1))
    {A : Set P} (hA : IsClosed A) {g : C(A, E)}
    (hgF : ∀ a : A, g a ∈ F (d a).1) (hgL : ∀ a : A, L (d a).1 (g a) = (d a).2) :
    ∃ f : C(P, E), (∀ p, f p ∈ F (d p).1) ∧
      (∀ p, L (d p).1 (f p) = (d p).2) ∧ f.restrict A = g := by
  have hd₁ : Continuous (fun p ↦ (d p).1) := continuous_fst.comp d.continuous
  have hd₂ : Continuous (fun p ↦ (d p).2) := continuous_snd.comp d.continuous
  exact exists_affineConstraint_selection_extend (hF.comp hd₁)
    (fun p ↦ hc (d p).1) (fun p ↦ hcomplete (d p).1)
    (hL.comp ((hd₁.comp continuous_fst).prodMk continuous_snd))
    (b := ⟨fun p ↦ (d p).2, hd₂⟩) hd hA hgF hgL

end Extension

section Intersection

open scoped Pointwise

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F G : X → Set E}

/-- A transverse intersection of two lower hemicontinuous convex
correspondences is lower hemicontinuous. The difference set must contain
zero in its interior. The intersection itself can be a singleton. -/
theorem lowerHemicontinuous_inter_of_zero_mem_interior_sub
    (hF : LowerHemicontinuous F) (hG : LowerHemicontinuous G)
    (hcF : ∀ x, Convex ℝ (F x)) (hcG : ∀ x, Convex ℝ (G x))
    (hint : ∀ x, 0 ∈ interior (F x - G x)) :
    LowerHemicontinuous (fun x ↦ F x ∩ G x) := by
  let D := ((LinearMap.fst ℝ E E) - (LinearMap.snd ℝ E E)).toAffineMap
  have hL : Continuous (fun p : X × (E × E) ↦ D p.2) :=
    (continuous_fst.sub continuous_snd).comp continuous_snd
  have hLimage (x : X) : D '' (F x ×ˢ G x) = F x - G x := by
    exact image_prod _
  have hEq (x : X) :
      Prod.fst '' ((F x ×ˢ G x) ∩ D ⁻¹' {0}) = F x ∩ G x := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      have heq : a = b := sub_eq_zero.mp (show a - b = 0 from hab)
      exact ⟨ha, heq.symm ▸ hb⟩
    · rintro ⟨hzF, hzG⟩
      exact ⟨(z, z), ⟨⟨hzF, hzG⟩, sub_self z⟩, rfl⟩
  simp_rw [← hEq]
  exact lowerHemicontinuous_image_of_continuous continuous_fst <|
    lowerHemicontinuous_affineConstraint (lowerHemicontinuous_prod_of_lowerHemicontinuous hF hG)
      (fun x ↦ (hcF x).prod (hcG x)) hL continuous_const
      (fun x ↦ hLimage x ▸ hint x)

/-- The common selections of two closed convex correspondences satisfying
the difference-set condition extend continuously from a closed subset. -/
theorem exists_inter_selection_extend_of_zero_mem_interior_sub
    [NormalSpace X] [ParacompactSpace X]
    (hF : LowerHemicontinuous F) (hG : LowerHemicontinuous G)
    (hcF : ∀ x, Convex ℝ (F x)) (hcG : ∀ x, Convex ℝ (G x))
    (hclF : ∀ x, IsClosed (F x)) (hclG : ∀ x, IsClosed (G x))
    (hint : ∀ x, 0 ∈ interior (F x - G x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∩ G a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ G x) ∧ f.restrict A = g := by
  have hne (x : X) : (F x ∩ G x).Nonempty := by
    have hzero := interior_subset (hint x)
    obtain ⟨u, hu, v, hv, huv⟩ := hzero
    exact ⟨u, hu, (sub_eq_zero.mp huv).symm ▸ hv⟩
  exact exists_continuous_selection_extend_frechet
    (lowerHemicontinuous_inter_of_zero_mem_interior_sub hF hG hcF hcG hint) hne
    (fun x ↦ (hclF x).inter (hclG x)) (fun x ↦ (hcF x).inter (hcG x)) hA hg

/-- Two compact convex segments in the plane can satisfy the interior
difference condition while meeting at a single point. -/
theorem exists_transverse_compactConvex_inter_singleton :
    ∃ D K : Set (ℝ × ℝ), IsCompact D ∧ IsCompact K ∧ Convex ℝ D ∧ Convex ℝ K ∧
      0 ∈ interior (D - K) ∧ D ∩ K = {0} := by
  let I := Icc (-1 : ℝ) 1
  let D := I ×ˢ ({0} : Set ℝ)
  let K := ({0} : Set ℝ) ×ˢ I
  have hI : Convex ℝ I := convex_Icc _ _
  refine ⟨D, K, isCompact_Icc.prod isCompact_singleton, isCompact_singleton.prod isCompact_Icc,
    hI.prod (convex_singleton _), (convex_singleton _).prod hI, ?_, ?_⟩
  · let U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hsub : U ⊆ D - K := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x ∈ I := Ioo_subset_Icc_self hx
      have hy' : -y ∈ I := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      refine ⟨(x, 0), ⟨hx', rfl⟩, (0, -y), ⟨rfl, hy'⟩, ?_⟩
      ext <;> simp
    exact interior_maximal hsub hU ⟨by norm_num, by norm_num⟩
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨_, hy⟩, ⟨hx, _⟩⟩
      exact show (x, y) = 0 from Prod.ext hx hy
    · intro h
      have heq : (x, y) = 0 := h
      rw [heq]
      exact ⟨⟨by norm_num [I], rfl⟩, ⟨rfl, by norm_num [I]⟩⟩

end Intersection

/-- Mere feasibility can force a jump even for a fixed compact interval.
With `L x z = x * z` and right-hand side `|x|`, the only possible values
on the two half-lines are their signs. -/
theorem exists_feasible_affineConstraint_no_continuous_selection :
    ∃ (L : ℝ → ℝ →ᵃ[ℝ] ℝ) (b : C(ℝ, ℝ)),
      Continuous (fun p : ℝ × ℝ ↦ L p.1 p.2) ∧
      (∀ x, b x ∈ L x '' Icc (-1) 1) ∧
      ¬ ∃ f : C(ℝ, ℝ), ∀ x, f x ∈ Icc (-1) 1 ∧ L x (f x) = b x := by
  let L : ℝ → ℝ →ᵃ[ℝ] ℝ := fun x ↦ (LinearMap.lsmul ℝ ℝ x).toAffineMap
  refine ⟨L, ⟨abs, continuous_abs⟩, continuous_fst.mul continuous_snd, ?_, ?_⟩
  · intro x
    by_cases hx : 0 ≤ x
    · exact ⟨1, by norm_num, by simp [L, smul_eq_mul, abs_of_nonneg hx]⟩
    · exact ⟨-1, by norm_num, by simp [L, smul_eq_mul, abs_of_neg (lt_of_not_ge hx)]⟩
  · rintro ⟨f, hf⟩
    have hpos : ∀ x > 0, f x = 1 := by
      intro x hx
      have heq : x * f x = |x| := (hf x).2
      exact mul_left_cancel₀ hx.ne' (by simpa [abs_of_pos hx] using heq)
    have hneg : ∀ x < 0, f x = -1 := by
      intro x hx
      have heq : x * f x = |x| := (hf x).2
      exact mul_left_cancel₀ hx.ne (by simpa [abs_of_neg hx] using heq)
    have hlim_pos : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.mono
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x) fun x hx ↦ (hpos x hx).symm)
    have hlim_neg : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 (-1 : ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.mono
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0) fun x hx ↦ (hneg x hx).symm)
    have h₁ : f 0 = 1 := tendsto_nhds_unique f.continuous.continuousWithinAt hlim_pos
    have h₂ : f 0 = -1 := tendsto_nhds_unique f.continuous.continuousWithinAt hlim_neg
    linarith

end UWCommons.MichaelSelections
