module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Geometry.Convex.ClosedBoundedConvex
public import UWCommons.MichaelSelections.HausdorffSelections

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.EMetricSpace.Paracompact
import PaperLib.Geometry.Convex.BoundedConvexSupport
import UWCommons.MichaelSelections.SelectionApplications
import UWCommons.MichaelSelections.SelectionCounterexamples

/-!
# Prescribed selections of compact convex subsets

Let `X` be paracompact Hausdorff, let `E` be a real Banach space, and let `F`
be a lower hemicontinuous correspondence from `X` to the nonempty closed
convex subsets of `E`. Suppose `A ⊆ X` is closed and a Hausdorff-continuous
family `K₀` of nonempty compact convex sets on `A` satisfies `K₀ a ⊆ F a`.
Then there is a Hausdorff-continuous family `K` on `X` such that
`K x ⊆ F x` everywhere and `K.restrict A = K₀`.

The compact convex subsets of each fiber form a closed convex set under
Rådström's support-function embedding. For lower hemicontinuity, a finite net
in a compact convex set at a given point can be moved into nearby fibers.
The convex hull of its new vertices stays close in Hausdorff distance.
Then the prescribed-selection theorem applies in the Banach space of
bounded continuous functions on the dual unit ball.

This is an application of Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382, Theorem 3.2″ and Example 1.3*,
<https://doi.org/10.2307/1969615>, and Hans Rådström, *An embedding theorem for
spaces of convex sets*, Proc. Amer. Math. Soc. **3** (1952), 165–169,
<https://doi.org/10.1090/S0002-9939-1952-0047324-0>.
The support-function isometry and completeness of the convex hyperspace
are from PaperLib.

The distance from a reference body to the family of bodies contained in a
nonempty convex set is the one-sided Hausdorff distance from the reference
body to that set. If this distance is continuous for a family of references
and fibers, the prescribed extension can stay within any fixed factor
greater than one of the infimum. At distance zero it retains the reference.
For separable Banach spaces the same extension holds on normal countably
paracompact domains. If the original fibers are compact, normality suffices.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology ENNReal

namespace UWCommons.MichaelSelections

universe u v

variable {X : Type u} {E : Type v} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_convexBody_of_finite_net
    {K : ConvexBody E} {S T : Set E} (hS : Convex ℝ S)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hTK : T ⊆ K) (hf : T.Finite) (hnet : (K : Set E) ⊆ ⋃ t ∈ T, ball t r)
    (hp : ∀ t ∈ T, ∃ y ∈ S, dist y t ≤ δ) :
    ∃ L : ConvexBody E, (L : Set E) ⊆ S ∧ dist L K ≤ r + δ := by
  classical
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hnet hx)
    exact ⟨t, ht⟩
  choose p hpS hpdist using fun t : T ↦ hp t t.property
  have : Finite T := hf.to_subtype
  have : Nonempty T := hT.to_subtype
  let L : ConvexBody E := ⟨convexHull ℝ (range p), convex_convexHull _ _,
    (finite_range p).isCompact_convexHull ℝ, (range_nonempty p).convexHull⟩
  refine ⟨L, convexHull_min (range_subset_iff.mpr hpS) hS, ?_⟩
  have hdist : dist L K ≤ hausdorffDist (range p) (K : Set E) := by
    rw [← ConvexBody.hausdorffDist_coe]
    change hausdorffDist (convexHull ℝ (range p)) (K : Set E) ≤ _
    conv_lhs => rw [← K.convex.convexHull_eq]
    exact hausdorffDist_convexHull_le (range_nonempty p) K.nonempty
      (finite_range p).isBounded K.isBounded
  apply hdist.trans
  refine hausdorffDist_le_of_mem_dist (add_nonneg hr.le hδ) ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, hTK t.2, (hpdist t).trans (le_add_of_nonneg_left hr.le)⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hnet hx)
    refine ⟨p ⟨t, ht⟩, mem_range_self _, ?_⟩
    calc
      dist x (p ⟨t, ht⟩) ≤ dist x t + dist (p ⟨t, ht⟩) t := by
        rw [dist_comm (p ⟨t, ht⟩) t]
        exact dist_triangle _ _ _
      _ ≤ r + δ := add_le_add (mem_ball.mp hxt).le (hpdist ⟨t, ht⟩)

/-- Compact convex subsets approximate a reference body within any error
strictly above the one-sided Hausdorff distance from that body to the set. -/
theorem exists_convexBody_subset_dist_lt {K : ConvexBody E} {S : Set E}
    (hS : Convex ℝ S) (hne : S.Nonempty) {ε : ℝ}
    (hε : oneSidedHausdorffDist S (K : Set E) < ε) :
    ∃ L : ConvexBody E, (L : Set E) ⊆ S ∧ dist L K < ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  let r := (ε - δ) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hδε)
  have hδp := oneSidedHausdorffDist_nonneg.trans_lt hδ
  obtain ⟨T, hTK, hf, hnet⟩ := K.isCompact.finite_cover_balls hr
  have hp (t : E) (ht : t ∈ T) : ∃ y ∈ S, dist y t ≤ δ := by
    have ht' := (oneSidedHausdorffDist_le_iff hne K.isBounded
      oneSidedHausdorffDist_nonneg).mp le_rfl t (hTK ht)
    obtain ⟨y, hy, hyt⟩ := (infDist_lt_iff hne).mp (ht'.trans_lt hδ)
    exact ⟨y, hy, dist_comm t y ▸ hyt.le⟩
  obtain ⟨L, hL, hd⟩ := exists_convexBody_of_finite_net hS hr hδp.le hTK hf hnet hp
  exact ⟨L, hL, hd.trans_lt (by dsimp [r]; linarith)⟩

/-- Any body in the target set has Hausdorff distance from the reference
at least the one-sided distance to the target set. -/
theorem oneSidedHausdorffDist_le_dist_of_convexBody_subset {K L : ConvexBody E} {S : Set E}
    (hL : (L : Set E) ⊆ S) : oneSidedHausdorffDist S (K : Set E) ≤ dist L K := by
  apply (oneSidedHausdorffDist_le_iff (L.nonempty.mono hL) K.isBounded dist_nonneg).mpr
  intro y hy
  exact (infDist_le_infDist_of_subset hL L.nonempty).trans
    ((infDist_le_hausdorffDist_of_mem hy ConvexBody.hausdorffEDist_ne_top).trans_eq
      ((ConvexBody.hausdorffDist_coe K L).trans (dist_comm K L)))

/-- The compact convex subsets of a lower hemicontinuous convex-valued
correspondence form a lower hemicontinuous correspondence for Hausdorff distance. -/
theorem lowerHemicontinuous_convexBodies_subset {F : X → Set E} (hF : LowerHemicontinuous F)
    (hconv : ∀ x, Convex ℝ (F x)) :
    LowerHemicontinuous (fun x ↦ {K : ConvexBody E | (K : Set E) ⊆ F x}) := by
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨K, hK, hKU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU K hKU
  let r := ε / 3
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨T, hTK, hf, hnet⟩ := K.isCompact.finite_cover_balls hr
  have hevent :
      ∀ᶠ y in 𝓝 x, ∀ t ∈ T, (F y ∩ ball t r).Nonempty := by
    apply hf.eventually_all.mpr
    intro t ht
    exact (lowerHemicontinuousAt_iff.mp ((lowerHemicontinuous_iff.mp hF) x))
      (ball t r) isOpen_ball ⟨t, hK (hTK ht), mem_ball_self hr⟩
  filter_upwards [hevent] with y hy
  obtain ⟨L, hL, hd⟩ := exists_convexBody_of_finite_net (hconv y) hr hr.le hTK hf hnet
    fun t ht ↦ (hy t ht).imp fun _ hz ↦ ⟨hz.1, (mem_ball.mp hz.2).le⟩
  exact ⟨L, hL, hball (mem_ball.mpr (hd.trans_lt (by dsimp [r]; linarith)))⟩

private theorem isClosed_convexBodies_subset {S : Set E} (hS : IsClosed S) :
    IsClosed {K : ConvexBody E | (K : Set E) ⊆ S} :=
  (Closeds.isClosed_subsets_of_isClosed hS).preimage
    (NonemptyCompacts.isometry_toCloseds.comp ConvexBody.isometry_toNonemptyCompacts).continuous

private theorem convex_radstromEmbedding_convexBodies_subset {S : Set E}
    (hS : Convex ℝ S) :
    Convex ℝ (ConvexBody.radstromEmbedding '' {K : ConvexBody E | (K : Set E) ⊆ S}) := by
  rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ a b ha hb hab
  refine ⟨a • K + b • L, ?_, ?_⟩
  · change (a • (K : Set E) + b • (L : Set E)) ⊆ S
    intro x hx
    obtain ⟨u, ⟨p, hp, rfl⟩, v, ⟨q, hq, rfl⟩, rfl⟩ := hx
    exact hS (hK hp) (hL hq) ha hb hab
  · rw [ConvexBody.radstromEmbedding_add, ConvexBody.radstromEmbedding_smul_of_nonneg ha,
      ConvexBody.radstromEmbedding_smul_of_nonneg hb]

private abbrev SupportFunctionSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  BoundedContinuousFunction (closedBall (0 : StrongDual ℝ E) 1) ℝ

private noncomputable def radstromMap : C(ConvexBody E, SupportFunctionSpace E) :=
  ⟨ConvexBody.radstromEmbedding, ConvexBody.isometry_radstromEmbedding.continuous⟩

private noncomputable def supportsOfSubsets (S : Set E) : Set (SupportFunctionSpace E) :=
  ConvexBody.radstromEmbedding '' {K : ConvexBody E | (K : Set E) ⊆ S}

private theorem lowerHemicontinuous_supportsOfSubsets {F : X → Set E}
    (hF : LowerHemicontinuous F) (hconv : ∀ x, Convex ℝ (F x)) :
    LowerHemicontinuous (fun x ↦ supportsOfSubsets (F x)) :=
  lowerHemicontinuous_image_of_continuous ConvexBody.isometry_radstromEmbedding.continuous
    (lowerHemicontinuous_convexBodies_subset hF hconv)

private theorem supportsOfSubsets_nonempty {S : Set E} (hS : S.Nonempty) :
    (supportsOfSubsets S).Nonempty := by
  obtain ⟨y, hy⟩ := hS
  exact ⟨_, ConvexBody.singleton y, by simpa, rfl⟩

private theorem isClosed_supportsOfSubsets [CompleteSpace E] {S : Set E} (hS : IsClosed S) :
    IsClosed (supportsOfSubsets S) :=
  ConvexBody.isometry_radstromEmbedding.isClosedEmbedding.isClosedMap _
    (isClosed_convexBodies_subset hS)

private theorem infDist_radstromEmbedding_supportsOfSubsets
    (K : ConvexBody E) {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty) :
    infDist K.radstromEmbedding (supportsOfSubsets S) = oneSidedHausdorffDist S (K : Set E) := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨L, hL, hd⟩ := exists_convexBody_subset_dist_lt (K := K) hS hne
      (lt_add_of_pos_right _ hε)
    have hmem : L.radstromEmbedding ∈ supportsOfSubsets S := ⟨L, hL, rfl⟩
    refine (infDist_le_dist_of_mem hmem).trans ?_
    rw [ConvexBody.isometry_radstromEmbedding.dist_eq, dist_comm]
    exact hd.le
  · apply (le_infDist (supportsOfSubsets_nonempty hne)).mpr
    rintro _ ⟨L, hL, rfl⟩
    rw [ConvexBody.isometry_radstromEmbedding.dist_eq, dist_comm]
    exact oneSidedHausdorffDist_le_dist_of_convexBody_subset hL

private theorem exists_convexBody_selection_of_radstrom
    {P : X → ConvexBody E → Prop} {A : Set X} {g : C(A, ConvexBody E)}
    (k : C(X, SupportFunctionSpace E))
    (hk : ∀ x, k x ∈ ConvexBody.radstromEmbedding '' {K | P x K})
    (hkg : k.restrict A = radstromMap.comp g) :
    ∃ K : C(X, ConvexBody E), (∀ x, P x (K x)) ∧ K.restrict A = g := by
  choose K hKF heq using hk
  have hi : Isometry (ConvexBody.radstromEmbedding (V := E)) :=
    ConvexBody.isometry_radstromEmbedding
  have hc : Continuous K := by
    apply hi.isEmbedding.continuous_iff.mpr
    exact (show ConvexBody.radstromEmbedding ∘ K = k from funext heq) ▸ k.continuous
  refine ⟨⟨K, hc⟩, hKF, ContinuousMap.ext fun a ↦ ?_⟩
  exact hi.injective ((heq a).trans (ContinuousMap.congr_fun hkg a))

/-- A Hausdorff-continuous family of compact convex subsets prescribed on a closed
set extends inside the original lower hemicontinuous closed convex fibers. -/
theorem exists_convexBody_selection_extend [T2Space X] [ParacompactSpace X] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) (g : C(A, ConvexBody E))
    (hg : ∀ a : A, (g a : Set E) ⊆ F a) :
    ∃ K : C(X, ConvexBody E), (∀ x, (K x : Set E) ⊆ F x) ∧ K.restrict A = g := by
  obtain ⟨k, hk, hkg⟩ := exists_continuous_selection_extend
    (lowerHemicontinuous_supportsOfSubsets hF hconv)
    (fun x ↦ supportsOfSubsets_nonempty (hne x)) (fun x ↦ isClosed_supportsOfSubsets (hcl x))
    (fun x ↦ convex_radstromEmbedding_convexBodies_subset (hconv x)) hA
    (g := radstromMap.comp g) (fun a ↦ ⟨g a, hg a, rfl⟩)
  exact exists_convexBody_selection_of_radstrom k hk hkg

/-- For compact convex fibers, locally finite refinements of point-finite open
covers suffice for prescribed selection of compact convex subsets. -/
theorem exists_convexBody_selection_extend_of_pointFiniteCoverRefinements [NormalSpace X]
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomp : ∀ x, IsCompact (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) (g : C(A, ConvexBody E))
    (hg : ∀ a : A, (g a : Set E) ⊆ F a) :
    ∃ K : C(X, ConvexBody E), (∀ x, (K x : Set E) ⊆ F x) ∧ K.restrict A = g := by
  obtain ⟨k, hk, hkg⟩ := exists_selection_extend_compact_of_pointFiniteCoverRefinements hX
    (lowerHemicontinuous_supportsOfSubsets hF hconv) (fun x ↦ supportsOfSubsets_nonempty (hne x))
    (fun x ↦ convex_radstromEmbedding_convexBodies_subset (hconv x))
    (fun x ↦ (ConvexBody.isCompact_setOf_subset (hcomp x)).image radstromMap.continuous)
    hA (g := radstromMap.comp g) (fun a ↦ ⟨g a, hg a, rfl⟩)
  exact exists_convexBody_selection_of_radstrom k hk hkg

/-- In a separable Banach space the prescribed hyperspace selection theorem is
valid on normal countably paracompact domains, and on any normal domain for compact fibers. -/
theorem exists_convexBody_selection_extend_of_separable [NormalSpace X] [CompleteSpace E]
    [SeparableSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hX : CountablyParacompactSpace X ∨ ∀ x, IsCompact (F x))
    {A : Set X} (hA : IsClosed A) (g : C(A, ConvexBody E))
    (hg : ∀ a : A, (g a : Set E) ⊆ F a) :
    ∃ K : C(X, ConvexBody E), (∀ x, (K x : Set E) ⊆ F x) ∧ K.restrict A = g := by
  let W := (Submodule.span ℝ (range (ConvexBody.radstromEmbedding (V := E)))).topologicalClosure
  have : SeparableSpace W := by
    have heq : (fun K : ConvexBody E ↦ NormedSpace.radstromSupport (K : Set E)) =
        ConvexBody.radstromEmbedding := funext NormedSpace.radstromSupport_coe_convexBody
    have h := NormedSpace.separableSpace_closure_span_range_radstromSupport (V := E)
    rw [heq] at h
    exact h
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  let j (K : ConvexBody E) : W := ⟨K.radstromEmbedding,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self K))⟩
  have hj : Isometry j := fun K L ↦ ConvexBody.isometry_radstromEmbedding K L
  let G (x : X) : Set W := j '' {K : ConvexBody E | (K : Set E) ⊆ F x}
  have hG : LowerHemicontinuous G :=
    lowerHemicontinuous_image_of_continuous hj.continuous
      (lowerHemicontinuous_convexBodies_subset hF hconv)
  have hGne (x : X) : (G x).Nonempty := by
    obtain ⟨y, hy⟩ := hne x
    exact ⟨j (ConvexBody.singleton y), ConvexBody.singleton y, by simpa, rfl⟩
  have hGcl (x : X) : IsClosed (G x) :=
    hj.isClosedEmbedding.isClosedMap _ (isClosed_convexBodies_subset (hcl x))
  have hGconv (x : X) : Convex ℝ (G x) := by
    have heq : G x = Subtype.val ⁻¹' supportsOfSubsets (F x) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨K, hK, rfl⟩
        exact ⟨K, hK, rfl⟩
      · rintro ⟨K, hK, hKz⟩
        exact ⟨K, hK, Subtype.ext hKz⟩
    rw [heq]
    exact (convex_radstromEmbedding_convexBodies_subset (hconv x)).linear_preimage W.subtype
  let jg : C(A, W) := ⟨j ∘ g, hj.continuous.comp g.continuous⟩
  have hjg (a : A) : jg a ∈ G a := ⟨g a, hg a, rfl⟩
  have hchoose : ∃ k : C(X, W), (∀ x, k x ∈ G x) ∧ k.restrict A = jg := by
    rcases hX with hX | hcompact
    · exact exists_selection_extend_of_countablyParacompactSpace hG hGne hGconv hGcl hA hjg
    · refine exists_selection_extend_compactOrWhole_of_separableSpace hG hGne hGconv
        (fun x ↦ Or.inl ?_) hA hjg
      exact (ConvexBody.isCompact_setOf_subset (hcompact x)).image hj.continuous
  obtain ⟨k, hk, hkg⟩ := hchoose
  let i : C(W, SupportFunctionSpace E) := ⟨Subtype.val, continuous_subtype_val⟩
  refine exists_convexBody_selection_of_radstrom (P := fun x K ↦ (K : Set E) ⊆ F x)
    (i.comp k) (fun x ↦ ?_)
    (ContinuousMap.ext fun a ↦ congrArg i (ContinuousMap.congr_fun hkg a))
  obtain ⟨K, hK, heq⟩ := hk x
  exact ⟨K, hK, congrArg Subtype.val heq⟩

/-- A prescribed family extends within any fixed factor above the optimal
Hausdorff distance to a compact convex subset of the fiber. -/
theorem exists_convexBody_selection_extend_dist_le [T2Space X] [ParacompactSpace X]
    [CompleteSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (J : C(X, ConvexBody E))
    (hd : Continuous (fun x ↦ oneSidedHausdorffDist (F x) (J x : Set E)))
    {c : ℝ} (hc : 1 < c) {A : Set X} (hA : IsClosed A) (g : C(A, ConvexBody E))
    (hg : ∀ a : A, (g a : Set E) ⊆ F a ∧
      dist (g a) (J a) ≤ c * oneSidedHausdorffDist (F a) (J a : Set E)) :
    ∃ K : C(X, ConvexBody E), (∀ x, (K x : Set E) ⊆ F x ∧
      dist (K x) (J x) ≤ c * oneSidedHausdorffDist (F x) (J x : Set E)) ∧ K.restrict A = g := by
  have hdist (x : X) :
      infDist (radstromMap (J x)) (supportsOfSubsets (F x)) =
        oneSidedHausdorffDist (F x) (J x : Set E) :=
    infDist_radstromEmbedding_supportsOfSubsets (J x) (hconv x) (hne x)
  obtain ⟨k, hk, hkg⟩ := exists_selection_extend_dist_le_mul_infDist
    (lowerHemicontinuous_supportsOfSubsets hF hconv)
    (fun x ↦ supportsOfSubsets_nonempty (hne x)) (fun x ↦ isClosed_supportsOfSubsets (hcl x))
    (fun x ↦ convex_radstromEmbedding_convexBodies_subset (hconv x)) (radstromMap.comp J)
    (by simpa only [ContinuousMap.comp_apply, hdist] using hd) hc hA (g := radstromMap.comp g)
    (fun a ↦ by
      refine ⟨⟨g a, (hg a).1, rfl⟩, ?_⟩
      change dist (g a).radstromEmbedding (J a).radstromEmbedding ≤
        c * infDist (radstromMap (J a)) (supportsOfSubsets (F a))
      rw [ConvexBody.isometry_radstromEmbedding.dist_eq, hdist]
      exact (hg a).2)
  refine exists_convexBody_selection_of_radstrom (P := fun x K ↦ (K : Set E) ⊆ F x ∧
    dist K (J x) ≤ c * oneSidedHausdorffDist (F x) (J x : Set E)) k (fun x ↦ ?_) hkg
  obtain ⟨L, hL, heq⟩ := (hk x).1
  refine ⟨L, ⟨hL, ?_⟩, heq⟩
  have h := (hk x).2
  change dist (k x) (J x).radstromEmbedding ≤
    c * infDist (radstromMap (J x)) (supportsOfSubsets (F x)) at h
  rwa [← heq, ConvexBody.isometry_radstromEmbedding.dist_eq, hdist] at h

private theorem oneSidedHausdorffDist_le_add {K L : ConvexBody E} {S T : Set E}
    (hS : S.Nonempty) (hT : T.Nonempty) (hfin : hausdorffEDist T S ≠ ⊤) :
    oneSidedHausdorffDist S (K : Set E) ≤
      oneSidedHausdorffDist T (L : Set E) + (dist K L + hausdorffDist T S) := by
  apply (oneSidedHausdorffDist_le_iff hS K.isBounded
    (add_nonneg oneSidedHausdorffDist_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg))).mpr
  intro x hx
  obtain ⟨y, hy, heq⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hxy : dist x y ≤ dist K L := heq ▸
    infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
  have hyT : infDist y T ≤ oneSidedHausdorffDist T (L : Set E) :=
    (oneSidedHausdorffDist_le_iff hT L.isBounded oneSidedHausdorffDist_nonneg).mp le_rfl y hy
  linarith [infDist_le_infDist_add_hausdorffDist (x := x) hfin,
    infDist_le_infDist_add_dist (s := T) (x := x) (y := y)]

/-- The one-sided Hausdorff distance from a compact convex reference body to
a nonempty closed convex set is jointly continuous, including for unbounded targets. -/
theorem continuous_oneSidedHausdorffDist_HausdorffClosedConvex :
    Continuous (fun p : ConvexBody E × HausdorffClosedConvex E ↦
      oneSidedHausdorffDist (p.2.val : Set E) (p.1 : Set E)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  filter_upwards [eball_mem_nhds p (ENNReal.ofReal_pos.mpr hr)] with q hq
  rw [mem_eball, Prod.edist_eq, max_lt_iff, edist_dist] at hq
  have hK : dist q.1 p.1 < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hq.1
  have hs : hausdorffEDist (q.2.val : Set E) p.2.val < ENNReal.ofReal r := hq.2
  have hfin : hausdorffEDist (q.2.val : Set E) p.2.val ≠ ⊤ := hs.ne_top
  have hS : hausdorffDist (q.2.val : Set E) p.2.val < r := by
    change (hausdorffEDist (q.2.val : Set E) p.2.val).toReal < r
    rw [← ENNReal.toReal_ofReal hr.le]
    exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hs
  rw [Real.dist_eq, abs_lt]
  have h₁ := oneSidedHausdorffDist_le_add (K := p.1) (L := q.1)
    p.2.property.1 q.2.property.1 hfin
  have h₂ := oneSidedHausdorffDist_le_add (K := q.1) (L := p.1)
    q.2.property.1 p.2.property.1 (by simpa only [hausdorffEDist_comm] using hfin)
  rw [dist_comm p.1] at h₁
  rw [hausdorffDist_comm (s := (p.2.val : Set E))] at h₂
  dsimp [r] at hK hS
  constructor <;> linarith

/-- One continuous map chooses compact convex subsets within a fixed factor
of the least possible Hausdorff error. It extends every compatible prescription
on a closed subset of the space of reference-body and target-set pairs. -/
theorem exists_approxNearest_convexBody_extend [CompleteSpace E] {c : ℝ} (hc : 1 < c)
    {A : Set (ConvexBody E × HausdorffClosedConvex E)} (hA : IsClosed A)
    (g : C(A, ConvexBody E))
    (hg : ∀ a : A, (g a : Set E) ⊆ a.val.2.val ∧
      dist (g a) a.val.1 ≤ c * oneSidedHausdorffDist (a.val.2.val : Set E) (a.val.1 : Set E)) :
    ∃ R : C(ConvexBody E × HausdorffClosedConvex E, ConvexBody E),
      (∀ p, (R p : Set E) ⊆ p.2.val ∧
        dist (R p) p.1 ≤ c * oneSidedHausdorffDist (p.2.val : Set E) (p.1 : Set E)) ∧
      R.restrict A = g :=
  exists_convexBody_selection_extend_dist_le
    (lowerHemicontinuous_coe_closeds.comp (continuous_subtype_val.comp continuous_snd))
    (fun p ↦ p.2.property.1) (fun p ↦ p.2.val.isClosed) (fun p ↦ p.2.property.2)
    ⟨Prod.fst, continuous_fst⟩ continuous_oneSidedHausdorffDist_HausdorffClosedConvex hc hA g hg

/-- When the reference body lies in the target set, the approximate nearest
body is the reference itself. This gives continuous retractions on the hyperspace. -/
theorem exists_approxNearest_convexBody [CompleteSpace E] {c : ℝ} (hc : 1 < c) :
    ∃ R : C(ConvexBody E × HausdorffClosedConvex E, ConvexBody E),
      (∀ p, (R p : Set E) ⊆ p.2.val ∧
        dist (R p) p.1 ≤ c * oneSidedHausdorffDist (p.2.val : Set E) (p.1 : Set E)) ∧
      (∀ p, (p.1 : Set E) ⊆ p.2.val → R p = p.1) := by
  obtain ⟨R, hR, _⟩ := exists_approxNearest_convexBody_extend hc (A := ∅) isClosed_empty
    (ContinuousMap.const _ (0 : ConvexBody E)) (fun a ↦ a.property.elim)
  refine ⟨R, hR, fun p hp ↦ dist_le_zero.mp ?_⟩
  have hz : oneSidedHausdorffDist (p.2.val : Set E) (p.1 : Set E) = 0 :=
    le_antisymm (by simpa only [dist_self] using
      oneSidedHausdorffDist_le_dist_of_convexBody_subset hp (K := p.1)) oneSidedHausdorffDist_nonneg
  simpa only [hz, mul_zero] using (hR p).2

/-- In the plane with the maximum norm, a Hausdorff-Lipschitz family of compact
convex targets can have constant optimal error one from the reference singleton
at zero, with no continuous family of bodies achieving that error. -/
theorem exists_hausdorffConvexBody_no_exact_nearest :
    ∃ F : C(ℝ, ConvexBody (ℝ × ℝ)), LipschitzWith 2 F ∧
      (∀ x, oneSidedHausdorffDist (F x : Set (ℝ × ℝ)) {(0 : ℝ × ℝ)} = 1) ∧
      ¬ ∃ K : C(ℝ, ConvexBody (ℝ × ℝ)),
        ∀ x, (K x : Set (ℝ × ℝ)) ⊆ F x ∧ dist (K x) (ConvexBody.singleton 0) ≤ 1 := by
  obtain ⟨G, hGL, hG, hno⟩ := exists_hausdorffCompactConvex_no_nearest_selection
  let F (x : ℝ) : ConvexBody (ℝ × ℝ) := ⟨G x, (hG x).1, (G x).isCompact, (G x).nonempty⟩
  have hF : LipschitzWith 2 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [← ConvexBody.isometry_toNonemptyCompacts.dist_eq]
    exact hGL.dist_le_mul _ _
  refine ⟨⟨F, hF.continuous⟩, hF, ?_, ?_⟩
  · intro x
    have hiff {r : ℝ} (hr : 0 ≤ r) :
        oneSidedHausdorffDist (F x : Set (ℝ × ℝ)) {0} ≤ r ↔ 1 ≤ r := by
      rw [oneSidedHausdorffDist_le_iff (F x).nonempty Bornology.isBounded_singleton hr]
      simp only [Set.forall_mem_singleton, F, ConvexBody.coe_mk, (hG x).2]
    exact le_antisymm ((hiff zero_le_one).mpr le_rfl) ((hiff oneSidedHausdorffDist_nonneg).mp le_rfl)
  · rintro ⟨K, hK⟩
    have hKlc : LowerHemicontinuous (fun x ↦ (K x : Set (ℝ × ℝ))) :=
      lowerHemicontinuous_coe_closeds.comp
        ((NonemptyCompacts.isometry_toCloseds.comp ConvexBody.isometry_toNonemptyCompacts).continuous.comp
          K.continuous)
    obtain ⟨f, hfc, hf⟩ := hKlc.exists_continuous_selection
      (fun x ↦ (K x).nonempty) (fun x ↦ (K x).convex) (fun x ↦ (K x).isClosed)
    refine hno ⟨⟨f, hfc⟩, fun x ↦ ⟨(hK x).1 (hf x), ?_⟩⟩
    let O : ConvexBody (ℝ × ℝ) := ConvexBody.singleton 0
    have hd : infDist (f x) (O : Set (ℝ × ℝ)) ≤ dist (K x) O :=
      infDist_le_hausdorffDist_of_mem (hf x)
        (ConvexBody.hausdorffEDist_ne_top (K := K x) (L := O))
    change infDist (f x) {0} ≤ dist (K x) O at hd
    rw [infDist_singleton] at hd
    exact hd.trans (hK x).2

end UWCommons.MichaelSelections
