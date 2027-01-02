module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import UWCommons.MichaelSelections.ContinuousSelectionsI
public import UWCommons.MichaelSelections.PrescribedSelection

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Maps.Proper.Basic
import PaperLib.Analysis.LocallyConvex.Completion
import PaperLib.Topology.FixedPoint.CorrespondenceSelection

/-!
# Extensions, sections and families of selections

These are applications of the selection results of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
§3, <https://doi.org/10.2307/1969615>.

A compact-or-whole correspondence admits prescribed selection on a closed set
under the same domain hypotheses as the corresponding selection theorem.
For Fréchet targets, the closed convex selection theorem admits prescription
on an arbitrary closed set. Its applications include lifting through open
maps with closed convex fibers, extending sections, and representing a
correspondence by the graphs of its continuous selections. With a separable
Fréchet target and a perfectly normal domain, a countable family suffices for
fiberwise density.

The complete-convex-fiber version of Theorem 3.2″ and Example 1.3* applies
to lower hemicontinuous correspondences on normal paracompact domains with
values in a first-countable Hausdorff locally convex real topological vector
space. If every value is nonempty, complete, and convex, every continuous
selection on a closed subset extends to a continuous selection on the whole
domain. Completeness refers to the additive uniformity on the fibers. Their
images are closed convex subsets of the Fréchet completion, so selection in
the completion lands in the original fibers. For a constant correspondence
this extends footnote 3 to complete convex subsets of incomplete spaces.

For the extension in footnote 3, normality suffices when the original range
is separable, even in a nonseparable Banach space. The extension takes values
in the closed convex hull of the original range when the prescribed domain is
nonempty. In particular, a relatively compact range can be kept relatively
compact.

The approximation used for Theorem 3.2″ also has a relative form. Let
`F` be lower hemicontinuous with nonempty convex values in a real normed
space and let `r : X → ℝ` be lower semicontinuous and strictly positive.
On a normal paracompact domain, an approximation prescribed on a closed
subset within the error `r` extends to an approximation with the same
pointwise error bound whenever the prescribed map extends continuously
into the target. For Banach targets that extension follows from footnote 3.
For separable Banach targets a normal countably paracompact domain suffices.
The open convex neighborhoods `F x + ball 0 (r x)` are the fibers used for
the gluing argument. They give the strict error bound even for nonclosed
original fibers.

The homogeneous right-inverse application is the real Banach-space case of
R. G. Bartle and L. M. Graves, *Mappings between function spaces*,
Transactions of the American Mathematical Society **72** (1952), 400–413,
<https://doi.org/10.1090/S0002-9947-1952-0047910-X>. Its proof uses selection on
the unit sphere and the norm estimate from the open mapping theorem.
-/

public section

open Set Filter Topology

namespace UWCommons.MichaelSelections

universe u v w

/-- A selection theorem gives closed-set extension when the admissible fiber
class contains the singletons. -/
private theorem extend_with_value_property
    {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] {P : X → Set E → Prop} (hP : ∀ x y, P x {y})
    (select : ∀ F : X → Set E, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, P x (F x)) → ∃ f : C(X, E), ∀ x, f x ∈ F x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hvalues : ∀ x, P x (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property
    (P := fun x s ↦ s.Nonempty ∧ Convex ℝ s ∧ P x s)
    (fun x y ↦ ⟨singleton_nonempty _, convex_singleton _, hP x y⟩)
    (fun G hG hPG ↦ select G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1)
      (fun x ↦ (hPG x).2.2)) hF (fun x ↦ ⟨hne x, hconv x, hvalues x⟩) hA hg

section FrechetExtension

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T1Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]

/-- The prescribed-selection form of Michael's theorem for Fréchet targets.
For a normal paracompact domain, a continuous selection of a lower
hemicontinuous correspondence with nonempty closed convex values extends
from any closed subset. -/
theorem exists_continuous_selection_extend_frechet
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ ↦ IsClosed) (fun _ _ ↦ isClosed_singleton)
    (fun _ hG hGne hGc hGclosed ↦ by
      obtain ⟨f, hfc, hf⟩ := hG.exists_continuous_selection hGne hGc hGclosed
      exact ⟨⟨f, hfc⟩, hf⟩)
    hF hne hconv hclosed hA hg

end FrechetExtension

section CompleteFibers

open UniformSpace

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]

/-- Complete convex values suffice for prescribed selection in a first-countable
Hausdorff locally convex target. Embed each value as a closed convex set in the
uniform completion, then pull the selection back along the embedding. -/
theorem exists_continuous_selection_extend_of_isComplete
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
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
  let G (x : X) : Set (Completion E) := e '' F x
  let gC : C(A, Completion E) := ⟨fun a ↦ e (g a), e.continuous.comp g.continuous⟩
  obtain ⟨fC, hfC, hfgC⟩ := exists_continuous_selection_extend_frechet
    (F := G) (lowerHemicontinuous_image_of_continuous e.continuous hF)
    (fun x ↦ (hne x).image e) (fun x ↦ (he.isComplete_iff.mpr (hcomplete x)).isClosed)
    (fun x ↦ (hconv x).linear_image e.toLinearMap) hA (g := gC)
    (fun a ↦ mem_image_of_mem e (hg a))
  choose f hf hfC_eq using hfC
  have hcomp : e ∘ f = fC := funext hfC_eq
  have hfc : Continuous f := he.isEmbedding.continuous_iff.mpr (hcomp.symm ▸ fC.continuous)
  refine ⟨⟨f, hfc⟩, hf, ContinuousMap.ext fun a ↦ he.injective ?_⟩
  exact (hfC_eq a).trans (DFunLike.congr_fun hfgC a)

/-- The range set in Michael's footnote 3 can be a complete convex subset of
an incomplete first-countable Hausdorff locally convex space. -/
theorem exists_extension_to_completeConvex {D : Set E} (hD : IsComplete D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g := by
  let gE : C(A, E) := ⟨fun a ↦ (g a).val, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend_of_isComplete
    (F := fun _ : X ↦ D) LowerHemicontinuous.const (fun _ ↦ hne) (fun _ ↦ hD) (fun _ ↦ hconv)
    hA (g := gE) (fun a ↦ (g a).property)
  refine ⟨⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩, ContinuousMap.ext fun a ↦ ?_⟩
  exact Subtype.ext (DFunLike.congr_fun hfg a)

end CompleteFibers

section Extensions

variable {X : Type u} {E : Type v} [TopologicalSpace X] [NormalSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [T2Space E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
  [CompleteSpace E]

/-- The closed convex selection theorem at a fixed cardinality also extends
a prescribed selection on any closed subset. -/
theorem exists_selection_extend_of_openRefinements {ι : Type w} {b : ι → E} (hb : DenseRange b)
    (hX : HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ ↦ IsClosed) (fun _ _ ↦ isClosed_singleton)
    (fun _ ↦ exists_selection_of_openRefinements hb hX) hF hne hconv hclosed hA hg

/-- Prescribed compact convex selection with refinements of point-finite
covers indexed by a dense family in a real Fréchet target. -/
theorem exists_selection_extend_compact_of_pointFiniteOpenRefinements
    {ι : Type w} {b : ι → E} (hb : DenseRange b)
    (hX : HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦
      ∀ x, {i | x ∈ U i}.Finite))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ ↦ IsCompact) (fun _ _ ↦ isCompact_singleton)
    (fun _ ↦ exists_selection_of_pointFiniteOpenRefinements hb hX) hF hne hconv hcomp hA hg

/-- The prescribed compact-or-whole theorem for disjoint expansions of
discrete closed families indexed by a dense family in the target. -/
theorem exists_selection_extend_compactOrWhole_of_disjointOpenExpansions
    {ι : Type w} [Infinite ι] {b : ι → E} (hb : DenseRange b) (hX : HasDisjointOpenExpansions X ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ s ↦ IsCompact s ∨ s = univ)
    (fun _ _ ↦ Or.inl isCompact_singleton)
    (fun _ ↦ exists_selection_of_disjointOpenExpansions hb hX)
    hF hne hconv hcomp hA hg

/-- On a normal space admitting locally finite refinements of point-finite
covers, the compact convex selection theorem also extends prescribed selections
from closed subsets, with a real Fréchet target. -/
theorem exists_selection_extend_compact_of_pointFiniteCoverRefinements
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_compact_of_pointFiniteOpenRefinements denseRange_id
    (hX E) hF hne hconv hcomp hA hg

/-- Closed-set prescribed selections extend under collectionwise normality and
compact-or-whole hypotheses on the fibers in a real Fréchet target. -/
theorem exists_selection_extend_compactOrWhole_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ s ↦ IsCompact s ∨ s = univ)
    (fun _ _ ↦ Or.inl isCompact_singleton)
    (fun _ ↦ exists_selection_of_collectionwiseNormal hX)
    hF hne hconv hcomp hA hg

/-- A closed-set prescribed selection for a separable Fréchet target extends
from a normal domain when the values are compact or the whole space. -/
theorem exists_selection_extend_compactOrWhole_of_separableSpace [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun _ s ↦ IsCompact s ∨ s = univ)
    (fun _ _ ↦ Or.inl isCompact_singleton)
    (fun _ ↦ exists_selection_of_separableSpace) hF hne hconv hcomp hA hg

omit [T2Space E] in
/-- For a separable Fréchet target, a partial selection of a closed convex
correspondence extends from a closed subset of a normal countably
paracompact space. -/
theorem exists_selection_extend_of_countablyParacompactSpace
    [CountablyParacompactSpace X] [T1Space E] [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (fun _ _ ↦ isClosed_singleton)
    (fun _ ↦ exists_selection_of_countablyParacompactSpace) hF hne hconv hclosed hA hg

end Extensions

section BanachExtensions

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A prescribed continuous selection extends from a closed subset of a
collectionwise normal space when the fibers are compact convex sets or
closed balls with continuous centers and radii. -/
theorem exists_selection_extend_compactOrMovingClosedBall_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun x s ↦ IsCompact s ∨ s = Metric.closedBall (c x) (r x))
    (fun _ _ ↦ Or.inl isCompact_singleton)
    (fun _ hG hGne hGc ↦
      exists_selection_of_collectionwiseNormal_of_compact_or_movingClosedBall hX hG hGne hGc
        c r hr)
    hF hne hconv hcomp hA hg

/-- The moving closed-ball selection extension works in a separable
Banach target on an arbitrary normal domain. -/
theorem exists_selection_extend_compactOrMovingClosedBall_of_normalSpace
    [NormalSpace X] [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  extend_with_value_property (P := fun x s ↦ IsCompact s ∨ s = Metric.closedBall (c x) (r x))
    (fun _ _ ↦ Or.inl isCompact_singleton)
    (fun _ hG hGne hGc ↦
      exists_selection_of_normalSpace_of_compact_or_movingClosedBall hG hGne hGc c r hr)
    hF hne hconv hcomp hA hg

/-- Closed-set prescription for compact-or-closed-ball fibers on a
collectionwise normal source. The modified fibers on the closed subset
are singletons and hence compact. -/
theorem exists_selection_extend_compactOrClosedBall_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall c r)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_compactOrMovingClosedBall_of_collectionwiseNormal hX hF hne hconv
    (ContinuousMap.const X c) (ContinuousMap.const X r) (fun _ ↦ hr) hcomp hA hg

/-- Closed-set prescription for compact-or-closed-ball fibers in a
separable Banach target on a normal source. -/
theorem exists_selection_extend_compactOrClosedBall_of_normalSpace
    [NormalSpace X] [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall c r)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_compactOrMovingClosedBall_of_normalSpace hF hne hconv
    (ContinuousMap.const X c) (ContinuousMap.const X r) (fun _ ↦ hr) hcomp hA hg

/-- The singleton-or-whole selection theorem extends maps into Banach spaces
in any universe from closed subsets of a collectionwise normal domain. -/
theorem hasBanachExtensions_of_collectionwiseNormal (hX : CollectionwiseNormalSpace X) :
    HasBanachExtensions.{u, v} X := by
  intro E _ _ _ A hA g
  have : CollectionwiseNormalSpace X := hX
  obtain ⟨f, _, hf⟩ := exists_selection_extend_compactOrWhole_of_collectionwiseNormal hX
    (F := fun _ ↦ (univ : Set E)) LowerHemicontinuous.const (fun _ ↦ univ_nonempty)
    (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl) hA (g := g) (fun _ ↦ mem_univ _)
  exact ⟨f, hf⟩

/-- Closed-subset extension into every real Banach space is equivalent to
collectionwise normality. -/
theorem collectionwiseNormal_iff_hasBanachExtensions :
    CollectionwiseNormalSpace X ↔ HasBanachExtensions.{u, u} X :=
  ⟨hasBanachExtensions_of_collectionwiseNormal, collectionwiseNormal_of_hasBanachExtensions⟩

/-- A nonempty closed convex subset of a real Banach space is a retract.
Extend its inclusion while keeping every value in the convex subset. -/
theorem exists_retraction_of_closedConvex {D : Set E} (hD : IsClosed D)
    (hne : D.Nonempty) (hconv : Convex ℝ D) :
    ∃ r : C(E, D), ∀ y : D, r y.val = y := by
  obtain ⟨r, hr⟩ := exists_extension_to_closedConvex hD hne hconv hD (ContinuousMap.id D)
  exact ⟨r, fun y ↦ DFunLike.congr_fun hr y⟩

private theorem exists_extension_to_closedConvex_of_extend {A : Set X}
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g)
    {D : Set E} (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    (g : C(A, D)) : ∃ f : C(X, D), f.restrict A = g := by
  obtain ⟨r, hr⟩ := exists_retraction_of_closedConvex hD hne hconv
  let i : C(D, E) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨f, hf⟩ := extend (i.comp g)
  refine ⟨r.comp f, ContinuousMap.ext fun a ↦ ?_⟩
  change r (f.restrict A a) = g a
  rw [hf]
  exact hr (g a)

/-- A map from a closed subset of a collectionwise normal space into a
nonempty closed convex subset of a Banach space extends with its range
still in that convex subset. -/
theorem exists_extension_to_closedConvex_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X)
    {D : Set E} (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g :=
  exists_extension_to_closedConvex_of_extend
    (hasBanachExtensions_of_collectionwiseNormal hX E A hA) hD hne hconv g

/-- The separable case of closed convex range extension on a normal domain.
The compact-or-whole selection theorem gives an ambient extension, and the
retraction from footnote 3 of Michael's paper keeps its range in the convex set. -/
theorem exists_extension_to_closedConvex_of_separableSpace
    [NormalSpace X] [TopologicalSpace.SeparableSpace E]
    {D : Set E} (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g := by
  refine exists_extension_to_closedConvex_of_extend (fun gE ↦ ?_) hD hne hconv g
  obtain ⟨f, _, hf⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
    (F := fun _ ↦ (univ : Set E)) LowerHemicontinuous.const (fun _ ↦ univ_nonempty)
    (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl) hA (g := gE) (fun _ ↦ mem_univ _)
  exact ⟨f, hf⟩

/-- A normal space admits closed-convex-hull extensions of continuous maps with
separable range. Work in the closed linear span of the prescribed range to
use separable Banach extension. -/
theorem exists_extension_range_subset_closedConvexHull_of_isSeparable
    [NormalSpace X] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty)
    (g : C(A, E)) (hg : TopologicalSpace.IsSeparable (range g)) :
    ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ closure (convexHull ℝ (range g)) := by
  let W := (Submodule.span ℝ (range g)).topologicalClosure
  have : CompleteSpace W := Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  have : TopologicalSpace.SeparableSpace W := (hg.span (R := ℝ)).closure.separableSpace
  let D : Set W := Subtype.val ⁻¹' closure (convexHull ℝ (range g))
  have hD (a : A) : g a ∈ closure (convexHull ℝ (range g)) :=
    subset_closure (subset_convexHull ℝ _ (mem_range_self a))
  have hW (a : A) : g a ∈ W :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self a))
  let gW : C(A, W) := ⟨fun a ↦ ⟨g a, hW a⟩, g.continuous.subtype_mk _⟩
  let gD : C(A, D) := ⟨fun a ↦ ⟨gW a, hD a⟩, gW.continuous.subtype_mk _⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf⟩ := exists_extension_to_closedConvex_of_separableSpace
    (isClosed_closure.preimage continuous_subtype_val) ⟨gW ⟨a, ha⟩, hD ⟨a, ha⟩⟩
    ((convex_convexHull ℝ _).closure.linear_preimage W.subtype) hA gD
  let i : C(D, E) := ⟨fun x ↦ x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  exact ⟨i.comp f, ContinuousMap.ext fun x ↦ congrArg i (DFunLike.congr_fun hf x),
    range_subset_iff.mpr fun x ↦ (f x).property⟩

/-- A continuous map with relatively compact range on a nonempty closed subset
of a normal space extends within a compact convex set, the closed convex hull
of its range. -/
theorem exists_extension_range_subset_compact_closedConvexHull
    [NormalSpace X] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty)
    (g : C(A, E)) (hg : TotallyBounded (range g)) :
    IsCompact (closure (convexHull ℝ (range g))) ∧
      ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ closure (convexHull ℝ (range g)) :=
  ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨hg.convexHull.closure, isClosed_closure.isComplete⟩,
    exists_extension_range_subset_closedConvexHull_of_isSeparable hA hne g hg.isSeparable⟩

end BanachExtensions

section OpenGraph

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

private theorem exists_selection_extend_openGraph_of_openRefinements {ι : Type*}
    (hR : HasLocallyFiniteOpenRefinements (fun _ : Option ι → Set X ↦ True))
    {F : X → Set E} (hF : HasOpenCGraph F)
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ x : A, g x ∈ F x) (s : C(X, E)) (hs : s.restrict A = g)
    (b : ι → E) (hb : ∀ x ∉ A, ∃ i, b i ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let U : Option ι → Set X
    | none => {x | s x ∈ F x}
    | some i => {x | b i ∈ F x} \ A
  let a : Option ι → C(X, E) := fun i ↦ i.elim s (fun n ↦ ContinuousMap.const X (b n))
  have hU (i : Option ι) : IsOpen (U i) := by
    cases i with
    | none => exact hF.preimage (continuous_id.prodMk s.continuous)
    | some i =>
      exact (hF.preimage (continuous_id.prodMk (continuous_const (y := b i)))).sdiff hA
  have hsA (x : A) : s x = g x := DFunLike.congr_fun hs x
  have hcov : ⋃ i, U i = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    by_cases hx : x ∈ A
    · refine ⟨none, ?_⟩
      change s x ∈ F x
      rw [hsA ⟨x, hx⟩]
      exact hg ⟨x, hx⟩
    · obtain ⟨i, hi⟩ := hb x hx
      exact ⟨some i, hi, hx⟩
  let G := prescribeOn F A g
  have hGc (x : X) : Convex ℝ (G x) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact convex_singleton _
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact hconv x
  have ha (i : Option ι) (x : X) (hx : x ∈ U i) : a i x ∈ G x := by
    cases i with
    | none =>
      by_cases hxA : x ∈ A
      · rw [show G x = {g ⟨x, hxA⟩} from prescribeOn_of_mem hxA]
        exact mem_singleton_iff.mpr (hsA ⟨x, hxA⟩)
      · rw [show G x = F x from prescribeOn_of_notMem hxA]
        exact hx
    | some i =>
      have hi : b i ∈ F x ∧ x ∉ A := hx
      rw [show G x = F x from prescribeOn_of_notMem hi.2]
      exact hi.1
  obtain ⟨V, hVo, hVc, hVf, hVU⟩ := hR U hU hcov trivial
  obtain ⟨f, hf⟩ := exists_selection_of_openCover_refinement hGc hVo hVc hVf hVU
    (fun i ↦ a i) (fun i ↦ (a i).continuous.continuousOn) ha
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun x ↦ ?_⟩
  simpa only [G, prescribeOn_of_mem x.property, mem_singleton_iff,
    ContinuousMap.restrict_apply] using hf x.val

/-- A continuous map on a normal paracompact domain that selects from an
open-graph convex correspondence on a closed subset can be corrected to
select everywhere and left fixed on that subset. -/
theorem exists_selection_eqOn_of_hasOpenCGraph [ParacompactSpace X]
    {F : X → Set E} (hF : HasOpenCGraph F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A) (s : C(X, E))
    (hs : ∀ x ∈ A, s x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ EqOn f s A := by
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_openGraph_of_openRefinements
    (fun U hU hcov _ ↦ precise_refinement U hU hcov)
    hF hconv hA (g := s.restrict A) (fun x ↦ hs x x.property) s rfl id (fun x _ ↦ hne x)
  exact ⟨f, hf, fun x hx ↦ DFunLike.congr_fun hfg ⟨x, hx⟩⟩

end OpenGraph

section OpenGraphBanach

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a normal countably paracompact domain, an open-graph convex
correspondence with nonempty values in a separable Banach space admits a
continuous selection extending any selection on a closed set. -/
theorem exists_selection_extend_openGraph_of_countablyParacompactSpace
    [CountablyParacompactSpace X] [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : HasOpenCGraph F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨s, _, hs⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
    (F := fun _ ↦ (univ : Set E)) LowerHemicontinuous.const (fun _ ↦ univ_nonempty)
    (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl) hA (fun _ ↦ mem_univ _ : ∀ x : A, g x ∈ univ)
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq E
  refine exists_selection_extend_openGraph_of_openRefinements
    (fun U hU hcov _ ↦ CountablyParacompactSpace.precise_refinement U hU hcov)
    hF hconv hA hg s hs b fun x _ ↦ ?_
  have hFx : IsOpen (F x) := hF.preimage ((continuous_const (y := x)).prodMk continuous_id)
  obtain ⟨_, hn, ⟨n, rfl⟩⟩ := hb.inter_open_nonempty _ hFx (hne x)
  exact ⟨n, hn⟩

end OpenGraphBanach

section Fibers

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T1Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]

/-- An open map with complete convex fibers in a first-countable
locally convex space has relative continuous lifts. The containing subset
and its ambient space may both be incomplete. -/
theorem exists_lift_extend_of_isOpenMap_of_isComplete
    {Z : Type*} [TopologicalSpace Z] {S : Set E} {p : S → Z}
    (hpo : IsOpenMap p) (b : C(X, Z)) (hbp : ∀ x, b x ∈ range p)
    (hcomplete : ∀ x, IsComplete (Subtype.val '' (p ⁻¹' ({b x} : Set Z))))
    (hconv : ∀ x, Convex ℝ (Subtype.val '' (p ⁻¹' ({b x} : Set Z))))
    {A : Set X} (hA : IsClosed A)
    (g : C(A, S)) (hg : ∀ a : A, p (g a) = b a.val) :
    ∃ f : C(X, S), (∀ x, p (f x) = b x) ∧ f.restrict A = g := by
  let F (x : X) := Subtype.val '' (p ⁻¹' ({b x} : Set Z))
  have hF : LowerHemicontinuous F := lowerHemicontinuous_image_of_continuous
    continuous_subtype_val ((isOpenMap_iff_lowerHemicontinuous.mp hpo).comp b.continuous)
  have hne (x : X) : (F x).Nonempty := by
    obtain ⟨s, hs⟩ := hbp x
    exact ⟨s.val, s, hs, rfl⟩
  let gE : C(A, E) := ⟨fun a ↦ (g a).val, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨fE, hfE, hfEg⟩ := exists_continuous_selection_extend_of_isComplete
    hF hne hcomplete hconv hA
    (g := gE) (fun a ↦ ⟨g a, hg a, rfl⟩)
  have hfS (x : X) : fE x ∈ S := by
    obtain ⟨s, _, he⟩ := hfE x
    exact he ▸ s.property
  let f : C(X, S) := ⟨fun x ↦ ⟨fE x, hfS x⟩, fE.continuous.subtype_mk _⟩
  refine ⟨f, ?_, ContinuousMap.ext fun a ↦ Subtype.ext (DFunLike.congr_fun hfEg a)⟩
  intro x
  obtain ⟨s, hs, hsf⟩ := hfE x
  have heq : f x = s := Subtype.ext hsf.symm
  rw [heq]
  exact hs


variable [CompleteSpace E]

/-- An open map from a subset of a Fréchet space with closed convex fibers
lifts continuous maps from a paracompact Hausdorff space. A lift prescribed
on a closed subset extends whenever the map takes values in the range. -/
theorem exists_lift_extend_of_isOpenMap {Z : Type*} [TopologicalSpace Z] {D : Set E}
    {p : D → Z} (hpo : IsOpenMap p) {b : X → Z} (hb : Continuous b)
    (hbp : ∀ x, b x ∈ range p)
    (hclosed : ∀ x, IsClosed (Subtype.val '' p ⁻¹' ({b x} : Set Z)))
    (hconv : ∀ x, Convex ℝ (Subtype.val '' p ⁻¹' ({b x} : Set Z)))
    {A : Set X} (hA : IsClosed A) {g : C(A, D)} (hg : ∀ a : A, p (g a) = b a.val) :
    ∃ f : C(X, D), (∀ x, p (f x) = b x) ∧ f.restrict A = g :=
  exists_lift_extend_of_isOpenMap_of_isComplete hpo ⟨b, hb⟩ hbp
    (fun x ↦ (hclosed x).isComplete) hconv hA g hg

/-- A continuous open surjection from a closed subset of a real Fréchet space
onto a paracompact Hausdorff space admits a section when the fibers are convex.
A prescribed section on a closed subset of the base extends. -/
theorem exists_section_extend_of_isOpenMap {D : Set E} (hD : IsClosed D)
    {p : D → X} (hp : Continuous p) (hpo : IsOpenMap p) (hps : Function.Surjective p)
    (hconv : ∀ x, Convex ℝ (Subtype.val '' p ⁻¹' ({x} : Set X))) {A : Set X} (hA : IsClosed A)
    {g : C(A, D)} (hg : ∀ a : A, p (g a) = a.val) :
    ∃ f : C(X, D), Function.RightInverse f p ∧ f.restrict A = g :=
  exists_lift_extend_of_isOpenMap hpo continuous_id hps
    (fun _ ↦ hD.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hp)) hconv hA hg

/-- For a continuous surjection with closed convex fibers, openness is
equivalent to having a global continuous section through every point of the
source. The forward implication applies Michael's selection theorem to the
inverse fibers with a prescribed value on a singleton. -/
theorem isOpenMap_iff_exists_section_at_each_point {D : Set E} (hD : IsClosed D)
    {p : D → X} (hp : Continuous p) (hps : Function.Surjective p)
    (hconv : ∀ x, Convex ℝ (Subtype.val '' p ⁻¹' ({x} : Set X))) :
    IsOpenMap p ↔ ∀ d : D, ∃ s : C(X, D), Function.RightInverse s p ∧ s (p d) = d := by
  constructor
  · intro hpo d
    let A : Set X := {p d}
    let g : C(A, D) := ContinuousMap.const A d
    have hg (a : A) : p (g a) = a.val := (mem_singleton_iff.mp a.property).symm
    obtain ⟨s, hs, hsg⟩ := exists_section_extend_of_isOpenMap hD hp hpo hps hconv
      isClosed_singleton hg
    exact ⟨s, hs, DFunLike.congr_fun hsg ⟨p d, mem_singleton _⟩⟩
  · intro h U hU
    let Sections := {s : C(X, D) // Function.RightInverse s p}
    have hImage : p '' U = ⋃ s : Sections, s.val ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨s, hs, hsd⟩ := h d
        refine mem_iUnion_of_mem (⟨s, hs⟩ : Sections) ?_
        change s (p d) ∈ U
        rwa [hsd]
      · intro hx
        obtain ⟨s, hs⟩ := mem_iUnion.mp hx
        exact ⟨s.val x, hs, s.property x⟩
    rw [hImage]
    exact isOpen_iUnion fun s ↦ hU.preimage s.val.continuous

end Fibers

section FiberwiseRepresentation

variable {X E : Type*} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T1Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]

/-- Continuous global selections exhaust each fiber of the correspondence. -/
theorem exists_selection_at_value [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {x : X} {y : E} (hy : y ∈ F x) :
    ∃ f : C(X, E), (∀ t, f t ∈ F t) ∧ f x = y := by
  let g := ContinuousMap.const ({x} : Set X) y
  have hg (z : ({x} : Set X)) : g z ∈ F z := by
    change y ∈ F z.val
    rwa [mem_singleton_iff.mp z.property]
  obtain ⟨f, hf, heq⟩ := exists_continuous_selection_extend_frechet hF hne hclosed hconv
    (A := {x}) isClosed_singleton hg
  exact ⟨f, hf, DFunLike.congr_fun heq ⟨x, mem_singleton x⟩⟩


/-- The graphs of continuous selections cover the graph of a closed convex
correspondence exactly when it is lower hemicontinuous. -/
theorem lowerHemicontinuous_iff_exists_selection_at_value [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    LowerHemicontinuous F ↔
      ∀ x y, y ∈ F x → ∃ f : C(X, E), (∀ z, f z ∈ F z) ∧ f x = y := by
  refine ⟨fun hF _ _ ↦ exists_selection_at_value hF hne hclosed hconv, ?_⟩
  intro h
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hyF, hyU⟩
  obtain ⟨f, hf, hfx⟩ := h x y hyF
  have hx : x ∈ f ⁻¹' U := by
    change f x ∈ U
    rwa [hfx]
  exact mem_of_superset ((hU.preimage f.continuous).mem_nhds hx) fun z hz ↦ ⟨f z, hf z, hz⟩

end FiberwiseRepresentation

section ClosedSetConstraints

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [AddCommGroup E]
  [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Restrict the values over the closed set before applying a selection theorem.
An open target set hit at a point of the closed set is hit nearby by the
restricted fibers. Outside the closed set the original fibers apply. -/
theorem exists_selection_mem_closure_on_closed_of_select
    {F : X → Set E}
    (select : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) → (∀ x, IsClosed (G x)) → (∀ x, G x ⊆ F x) →
        ∃ f : C(X, E), ∀ x, f x ∈ G x)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {D : X → Set E} (hD : HasOpenCGraph D)
    (hDconv : ∀ x, Convex ℝ (D x)) (hAmeet : ∀ x ∈ A, (F x ∩ D x).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ closure (D x) := by
  classical
  let B (x : X) := closure (F x ∩ D x)
  have hB : LowerHemicontinuous B := (hF.inter_hasOpenCGraph hD).closure
  have hBF (x : X) : B x ⊆ F x := closure_minimal inter_subset_left (hclosed x)
  let G (x : X) := if x ∈ A then B x else F x
  have hG : LowerHemicontinuous G :=
    lowerHemicontinuous_replaceOn_closed hF hA (hB.comp continuous_subtype_val) (fun a ↦ hBF a)
  have hval (x : X) : (G x).Nonempty ∧ Convex ℝ (G x) ∧ IsClosed (G x) := by
    by_cases hx : x ∈ A
    · rw [show G x = B x from ite_eq_left hx]
      exact ⟨(hAmeet x hx).mono subset_closure, ((hconv x).inter (hDconv x)).closure,
        isClosed_closure⟩
    · rw [show G x = F x from ite_eq_right hx]
      exact ⟨hne x, hconv x, hclosed x⟩
  have hGF (x : X) : G x ⊆ F x := by
    by_cases hx : x ∈ A
    · simpa only [G, ite_eq_left hx] using hBF x
    · exact (ite_eq_right hx : G x = F x) ▸ Subset.rfl
  obtain ⟨f, hf⟩ :=
    select G hG (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1) (fun x ↦ (hval x).2.2) hGF
  exact ⟨f, fun x ↦ hGF x (hf x), fun x hx ↦ closure_mono inter_subset_right
    (show f x ∈ B x by simpa only [G, ite_eq_left hx] using hf x)⟩

end ClosedSetConstraints

/-- Compact convex fibers can respect the closure of an open convex constraint
on a closed set whenever the constraint is feasible there. This combines
the compact-valued selection result of §3 with Propositions 2.3 and 2.5 and
the closed-set replacement in Example 1.3* of *Continuous Selections. I*. -/
theorem exists_selection_mem_closure_on_closed_of_isCompact
    {X : Type u} {E : Type v} [TopologicalSpace X] [NormalSpace X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcompact : ∀ x, IsCompact (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {D : X → Set E} (hD : HasOpenCGraph D)
    (hDconv : ∀ x, Convex ℝ (D x)) (hAmeet : ∀ x ∈ A, (F x ∩ D x).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ closure (D x) :=
  exists_selection_mem_closure_on_closed_of_select
    (fun _ hG hne' hconv' hclosed' hsub ↦
      exists_selection_of_pointFiniteCoverRefinements hX hG hne' hconv'
        (fun x ↦ (hcompact x).of_isClosed_subset (hclosed' x) (hsub x)))
    hF hne (fun x ↦ (hcompact x).isClosed) hconv hA hD hDconv hAmeet

/-- A closed-set convex constraint can be imposed up to closure for a
correspondence with closed convex separable fibers on a normal domain where
point-countable open covers admit locally finite open refinements. -/
theorem exists_selection_mem_closure_on_closed_of_separableFibers
    {X : Type u} {E : Type v} [TopologicalSpace X] [NormalSpace X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]
    (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hsep : ∀ x, TopologicalSpace.IsSeparable (F x))
    {A : Set X} (hA : IsClosed A) {D : X → Set E} (hD : HasOpenCGraph D)
    (hDconv : ∀ x, Convex ℝ (D x)) (hAmeet : ∀ x ∈ A, (F x ∩ D x).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ closure (D x) :=
  exists_selection_mem_closure_on_closed_of_select
    (fun _ hG hne' hconv' hclosed' hsub ↦
      exists_selection_of_pointCountableCoverRefinements hX hG hne' hconv' hclosed'
        (fun x ↦ (hsep x).mono (hsub x)))
    hF hne hclosed hconv hA hD hDconv hAmeet

/-- For a separable real Fréchet target, countable paracompactness and
normality suffice to impose a feasible open convex constraint up to closure
on a closed subset. -/
theorem exists_selection_mem_closure_on_closed_of_countablyParacompactSpace
    {X E : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {D : X → Set E} (hD : HasOpenCGraph D)
    (hDconv : ∀ x, Convex ℝ (D x)) (hAmeet : ∀ x ∈ A, (F x ∩ D x).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ closure (D x) :=
  exists_selection_mem_closure_on_closed_of_select
    (fun _ hG hne' hconv' hclosed' _ ↦
      exists_selection_of_countablyParacompactSpace hG hne' hconv' hclosed')
    hF hne hclosed hconv hA hD hDconv hAmeet

/-- If each complete fiber over a closed subset meets a convex constraint with open
graph, one can select globally and stay in the closure of the constraint
on that subset. This combines Propositions 2.3 and 2.5 with Example 1.3*
and Theorem 3.2″. -/
theorem exists_selection_mem_closure_on_closed_of_isComplete
    {X E : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {D : X → Set E} (hD : HasOpenCGraph D)
    (hDconv : ∀ x, Convex ℝ (D x)) (hAmeet : ∀ x ∈ A, (F x ∩ D x).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ closure (D x) :=
  exists_selection_mem_closure_on_closed_of_select
    (fun G hG hne' hconv' hclosed' hsub ↦ by
      have hGcomplete (x : X) : IsComplete (G x) := by
        intro l hl hle
        obtain ⟨y, _, hy⟩ := hcomplete x l hl (hle.trans (Filter.principal_mono.mpr (hsub x)))
        exact ⟨y, isClosed_iff_clusterPt.mp (hclosed' x) y (hl.1.mono (le_inf hy hle)), hy⟩
      obtain ⟨f, hf, _⟩ := exists_continuous_selection_extend_of_isComplete hG hne'
        hGcomplete hconv' isClosed_empty (g := ContinuousMap.const _ 0) (fun x ↦ x.property.elim)
      exact ⟨f, hf⟩)
    hF hne (fun x ↦ (hcomplete x).isClosed) hconv hA hD hDconv hAmeet

section ConvexConstraints

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E]

/-- A strictly feasible point whose open segments to feasible points stay
strictly feasible lets one recover all feasible points by closure. -/
private theorem closure_inter_of_openSegment [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {F H D : Set E}
    (hF : IsClosed F) (hFc : Convex ℝ F) (hD : IsClosed D) (hHD : H ⊆ D)
    (hseg : ∃ z ∈ F ∩ H, ∀ y ∈ F ∩ D, openSegment ℝ z y ⊆ H) :
    closure (F ∩ H) = F ∩ D := by
  refine (closure_minimal (inter_subset_inter_right F hHD) (hF.inter hD)).antisymm ?_
  obtain ⟨z, hz, hseg⟩ := hseg
  intro y hy
  have hsub : openSegment ℝ z y ⊆ F ∩ H :=
    subset_inter ((openSegment_subset_segment ℝ z y).trans (hFc.segment_subset hz.1 hy.1))
      (hseg y hy)
  exact closure_mono hsub (segment_subset_closure_openSegment (right_mem_segment ℝ z y))

/-- Propositions 2.3 and 2.5 of *Continuous Selections. I* give a closed
constraint with a lower hemicontinuous intersection when an open-graph
constraint approximates the closed constraint from a strictly feasible point
along segments in each original fiber. -/
theorem lowerHemicontinuous_inter_of_openGraph_of_openSegment
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {F H D : X → Set E} (hF : LowerHemicontinuous F) (hH : HasOpenCGraph H)
    (hFclosed : ∀ x, IsClosed (F x)) (hFconv : ∀ x, Convex ℝ (F x))
    (hDclosed : ∀ x, IsClosed (D x)) (hHD : ∀ x, H x ⊆ D x)
    (hseg : ∀ x, ∃ z ∈ F x ∩ H x, ∀ y ∈ F x ∩ D x, openSegment ℝ z y ⊆ H x) :
    LowerHemicontinuous (fun x ↦ F x ∩ D x) := by
  have hclosure (x : X) : closure (F x ∩ H x) = F x ∩ D x :=
    closure_inter_of_openSegment (hFclosed x) (hFconv x) (hDclosed x) (hHD x) (hseg x)
  simpa only [hclosure] using (hF.inter_hasOpenCGraph hH).closure

section CompactConstraints

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {u : K × (X × E) → ℝ} {b : X → ℝ}

omit [AddCommGroup E] [Module ℝ E] in
/-- Strict inequalities indexed by a compact space have open graph when the
costs are jointly continuous and the budget is lower semicontinuous. -/
theorem hasOpenCGraph_forall_lt_of_compactSpace [TopologicalSpace E]
    (hu : Continuous u) (hb : LowerSemicontinuous b) :
    HasOpenCGraph (fun x ↦ {y : E | ∀ i : K, u (i, (x, y)) < b x}) := by
  change IsOpen {p : X × E | ∀ i : K, u (i, p) < b p.1}
  have hbad : IsClosed {q : K × (X × E) | b q.2.1 ≤ u q} := by
    apply isOpen_compl_iff.mp
    simp only [compl_ofPred, not_le]
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨t, hqt, htb⟩ := exists_between (show u q < b q.2.1 from hq)
    have h₁ := (isOpen_lt hu continuous_const).mem_nhds hqt
    have h₂ := ((hb.comp (continuous_fst.comp continuous_snd)).isOpen_preimage t).mem_nhds htb
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact hz₁.trans hz₂
  have hcompl : {p : X × E | ∀ i : K, u (i, p) < b p.1} =
      (Prod.snd '' {q : K × (X × E) | b q.2.1 ≤ u q})ᶜ := by
    ext p
    simp [Set.mem_image, not_le]
  rw [hcompl]
  exact (isClosedMap_snd_of_compactSpace _ hbad).isOpen_compl

end CompactConstraints

section CompactConstraintSelection

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormalSpace X] [ParacompactSpace X] [UniformSpace E] [T1Space E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]

/-- A continuous selection satisfying all weak convex inequalities from
a compact indexing space extends from a closed subset. The cost functions
are jointly continuous and convex along the original fibers. Each fiber
must contain a point satisfying all inequalities strictly. The given
selection can attain equality. -/
theorem exists_selection_extend_of_compact_convex_inequalities
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hFclosed : ∀ x, IsClosed (F x)) (hFconv : ∀ x, Convex ℝ (F x))
    {u : K × (X × E) → ℝ} (hu : Continuous u)
    (huconv : ∀ i x, ConvexOn ℝ (F x) (fun y ↦ u (i, (x, y))))
    {b : X → ℝ} (hb : LowerSemicontinuous b)
    (hstrict : ∀ x, ∃ y ∈ F x, ∀ i, u (i, (x, y)) < b x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a.val ∧ ∀ i, u (i, (a.val, g a)) ≤ b a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∧ ∀ i, u (i, (x, f x)) ≤ b x) ∧ f.restrict A = g := by
  let H (x : X) := {y : E | ∀ i, u (i, (x, y)) < b x}
  let D (x : X) := {y : E | ∀ i, u (i, (x, y)) ≤ b x}
  have hDclosed (x : X) : IsClosed (D x) := by
    rw [show D x = ⋂ i : K, {y : E | u (i, (x, y)) ≤ b x} by ext y; simp [D]]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    exact hu.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hHD (x : X) : H x ⊆ D x := fun _ hy i ↦ (hy i).le
  have hG := lowerHemicontinuous_inter_of_openGraph_of_openSegment hF
    (hasOpenCGraph_forall_lt_of_compactSpace hu hb) hFclosed hFconv hDclosed hHD
    (by
      intro x
      obtain ⟨z, hzF, hzH⟩ := hstrict x
      refine ⟨z, ⟨hzF, hzH⟩, fun y hy w hw i ↦ ?_⟩
      obtain ⟨a, c, ha, hc, hac, rfl⟩ := hw
      have hle := (huconv i x).2 hzF hy.1 ha.le hc.le hac
      change u (i, (x, a • z + c • y)) ≤ a * u (i, (x, z)) + c * u (i, (x, y)) at hle
      exact hle.trans_lt (by
        have hleft := mul_lt_mul_of_pos_left (hzH i) ha
        have hright := mul_le_mul_of_nonneg_left (hy.2 i) hc.le
        linarith [congrArg (fun v : ℝ ↦ v * b x) hac]))
  have hne (x : X) : (F x ∩ D x).Nonempty := by
    obtain ⟨z, hzF, hzH⟩ := hstrict x
    exact ⟨z, hzF, hHD x hzH⟩
  have hconv (x : X) : Convex ℝ (F x ∩ D x) := by
    intro y hy z hz a c ha hc hac
    refine ⟨hFconv x hy.1 hz.1 ha hc hac, fun i ↦ ?_⟩
    have h := (huconv i x).convex_le (b x)
    exact (h ⟨hy.1, hy.2 i⟩ ⟨hz.1, hz.2 i⟩ ha hc hac).2
  exact exists_continuous_selection_extend_frechet hG hne
    (fun x ↦ (hFclosed x).inter (hDclosed x)) hconv hA hg

end CompactConstraintSelection

end ConvexConstraints

section FiberValues

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An open-graph constraint with nonempty intersection with each closed
convex fiber gives a selection into the convex hulls of the intersections.
A prescribed selection of the intersections on a closed subset extends. -/
theorem exists_selection_extend_convexHull_inter_of_hasOpenCGraph
    [T2Space X] [ParacompactSpace X]
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hne : ∀ x, (F x ∩ G x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hFconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x ∩ G x) :
    ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x ∩ G x)) ∧ f.restrict A = g := by
  let H := prescribeOn F A g
  have hh : LowerHemicontinuous H :=
    lowerHemicontinuous_prescribeOn hF hA g.continuous (fun x ↦ (hg x).1)
  have hmeet (x : X) : (H x ∩ G x).Nonempty := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨g ⟨x, hx⟩, mem_singleton _, (hg ⟨x, hx⟩).2⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact hne x
  have hH (x : X) : Convex ℝ (H x) ∧ IsClosed (H x) := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨convex_singleton _, isClosed_singleton⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact ⟨hFconv x, hclosed x⟩
  obtain ⟨f, hfc, hf⟩ := TopologicalSpace.exists_continuous_selection_openGraph_inter_banach
    hh (fun x ↦ (hH x).2) (fun x ↦ (hH x).1) hG hmeet
  refine ⟨⟨f, hfc⟩, fun x ↦ ?_, ContinuousMap.ext fun a ↦ ?_⟩
  · exact convexHull_mono (inter_subset_inter_left (G x)
      (prescribeOn_subset (fun a ↦ (hg a).1) x)) (hf x)
  · change f a.val = g a
    apply mem_singleton_iff.mp
    apply convexHull_min _ (convex_singleton (g a)) (hf a.val)
    rw [show H a.val = {g a} from prescribeOn_of_mem a.property]
    exact inter_subset_left

/-- A prescribed selection extends within the intersection when the
open-graph constraint also has convex values. -/
theorem exists_selection_extend_of_hasOpenCGraph [T2Space X] [ParacompactSpace X]
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hne : ∀ x, (F x ∩ G x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hFconv : ∀ x, Convex ℝ (F x)) (hGconv : ∀ x, Convex ℝ (G x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x ∩ G x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ G x) ∧ f.restrict A = g := by
  obtain ⟨f, hf, hfg⟩ :=
    exists_selection_extend_convexHull_inter_of_hasOpenCGraph hF hG hne hclosed hFconv hA hg
  exact ⟨f, fun x ↦ convexHull_min Subset.rfl ((hFconv x).inter (hGconv x)) (hf x), hfg⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem hasOpenCGraph_ball_of_lowerSemicontinuous
    {c : X → E} (hc : Continuous c) {r : X → ℝ} (hr : LowerSemicontinuous r) :
    HasOpenCGraph (fun x ↦ Metric.ball (c x) (r x)) := by
  change IsOpen {p : X × E | dist p.2 (c p.1) < r p.1}
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨m, hdm, hmr⟩ := exists_between (show dist p.2 (c p.1) < r p.1 from hp)
  have hd : {q : X × E | dist q.2 (c q.1) < m} ∈ 𝓝 p :=
    (isOpen_lt (continuous_snd.dist (hc.comp continuous_fst)) continuous_const).mem_nhds hdm
  have hrad : {q : X × E | m < r q.1} ∈ 𝓝 p :=
    ((hr.comp continuous_fst).isOpen_preimage m).mem_nhds hmr
  filter_upwards [hd, hrad] with q hq hqr
  exact hq.trans hqr

open scoped Pointwise in
omit [CompleteSpace E] in
private theorem strictApproximation_hasOpenCGraph_convex {F : X → Set E}
    (hF : LowerHemicontinuous F) (hconv : ∀ x, Convex ℝ (F x))
    {r : X → ℝ} (hr : LowerSemicontinuous r) :
    let G (x : X) := {y | ∃ z ∈ F x, dist y z < r x}
    HasOpenCGraph G ∧ ∀ x, Convex ℝ (G x) := by
  have hB := hasOpenCGraph_ball_of_lowerSemicontinuous (continuous_const (y := (0 : E))) hr
  let B (x : X) := Metric.ball (0 : E) (r x)
  let G (x : X) := {y | ∃ z ∈ F x, dist y z < r x}
  have heq : G = F + B := by
    funext x
    change {y | ∃ z ∈ F x, dist y z < r x} = F x + B x
    ext y
    constructor
    · rintro ⟨z, hz, hd⟩
      refine ⟨z, hz, y - z, ?_, ?_⟩
      · simpa [B, Metric.mem_ball, dist_eq_norm] using hd
      · change z + (y - z) = y
        rw [add_comm, sub_add_cancel]
    · rintro ⟨z, hz, w, hw, rfl⟩
      refine ⟨z, hz, ?_⟩
      simpa [B, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hw
  change HasOpenCGraph G ∧ ∀ x, Convex ℝ (G x)
  rw [heq]
  exact ⟨hF.hasOpenCGraph_of_add_hasOpenCGraph hB, fun x ↦ (hconv x).add (convex_ball _ _)⟩

omit [CompleteSpace E] in
/-- An approximate selection prescribed on a closed set can be retained
while correcting a continuous map elsewhere. The target need only be
normed, and the positive error bound can vary lower semicontinuously. -/
theorem exists_approxSelection_eqOn [NormalSpace X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hrpos : ∀ x, 0 < r x) {A : Set X} (hA : IsClosed A) (s : C(X, E))
    (hs : ∀ x ∈ A, ∃ z ∈ F x, dist (s x) z < r x) :
    ∃ f : C(X, E), (∀ x, ∃ z ∈ F x, dist (f x) z < r x) ∧ EqOn f s A := by
  obtain ⟨hG, hGc⟩ := strictApproximation_hasOpenCGraph_convex hF hconv hr
  exact exists_selection_eqOn_of_hasOpenCGraph hG
    (fun x ↦ (hne x).imp fun z hz ↦ ⟨z, hz, by simpa only [dist_self] using hrpos x⟩)
    hGc hA s hs

/-- A continuous approximate selection on a closed subset of a normal
paracompact domain extends to a Banach-valued approximate selection with
the same strict pointwise bound. -/
theorem exists_approxSelection_extend [NormalSpace X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hrpos : ∀ x, 0 < r x) {A : Set X} (hA : IsClosed A) (g : C(A, E))
    (hg : ∀ x : A, ∃ z ∈ F x, dist (g x) z < r x) :
    ∃ f : C(X, E), (∀ x, ∃ z ∈ F x, dist (f x) z < r x) ∧ f.restrict A = g := by
  obtain ⟨s, _, hs⟩ := exists_continuous_selection_extend_frechet
    (F := fun _ ↦ (univ : Set E)) LowerHemicontinuous.const (fun _ ↦ univ_nonempty)
    (fun _ ↦ isClosed_univ) (fun _ ↦ convex_univ) hA (fun _ ↦ mem_univ _)
  have hsel (x : A) : s x = g x := DFunLike.congr_fun hs x
  obtain ⟨f, hf, hfs⟩ := exists_approxSelection_eqOn hF hne hconv hr hrpos hA s
    (fun x hx ↦ by rw [hsel ⟨x, hx⟩]; exact hg ⟨x, hx⟩)
  exact ⟨f, hf, ContinuousMap.ext fun x ↦ (hfs x.property).trans (hsel x)⟩

/-- For a separable Banach target, prescribed approximate selections extend
on normal countably paracompact domains with the same strict pointwise
lower semicontinuous error bound. -/
theorem exists_approxSelection_extend_of_countablyParacompactSpace
    [NormalSpace X] [CountablyParacompactSpace X] [TopologicalSpace.SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hrpos : ∀ x, 0 < r x) {A : Set X} (hA : IsClosed A) (g : C(A, E))
    (hg : ∀ x : A, ∃ z ∈ F x, dist (g x) z < r x) :
    ∃ f : C(X, E), (∀ x, ∃ z ∈ F x, dist (f x) z < r x) ∧ f.restrict A = g := by
  obtain ⟨hG, hGc⟩ := strictApproximation_hasOpenCGraph_convex hF hconv hr
  exact exists_selection_extend_openGraph_of_countablyParacompactSpace hG
    (fun x ↦ (hne x).imp fun z hz ↦ ⟨z, hz, by simpa only [dist_self] using hrpos x⟩)
    hGc hA hg

omit [CompleteSpace E] in
private theorem closure_inter_ball_eq_inter_closedBall {K : Set E} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {c : E} {r : ℝ} (hne : (K ∩ Metric.ball c r).Nonempty) :
    closure (K ∩ Metric.ball c r) = K ∩ Metric.closedBall c r := by
  apply closure_inter_of_openSegment hclosed hconv Metric.isClosed_closedBall
    Metric.ball_subset_closedBall
  obtain ⟨z, hzK, hzball⟩ := hne
  have hrpos : 0 < r := Metric.nonempty_ball.mp ⟨z, hzball⟩
  have hzint : z ∈ interior (Metric.closedBall c r) := by
    rwa [interior_closedBall _ hrpos.ne']
  refine ⟨z, ⟨hzK, hzball⟩, fun y hy ↦ ?_⟩
  rw [← interior_closedBall _ hrpos.ne']
  exact (convex_closedBall _ _).openSegment_interior_self_subset_interior hzint hy.2

omit [CompleteSpace E] in
/-- A moving closed-ball constraint preserves lower hemicontinuity if each
closed convex fiber meets the corresponding open ball. The strict feasible
point lets every feasible boundary point be approached along a segment. -/
theorem lowerHemicontinuous_inter_closedBall_of_exists_mem_ball
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {c : X → E} (hc : Continuous c) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hne : ∀ x, (F x ∩ Metric.ball (c x) (r x)).Nonempty) :
    LowerHemicontinuous (fun x ↦ F x ∩ Metric.closedBall (c x) (r x)) := by
  have hopen := hasOpenCGraph_ball_of_lowerSemicontinuous hc hr
  have hclosure (x : X) : closure (F x ∩ Metric.ball (c x) (r x)) =
      F x ∩ Metric.closedBall (c x) (r x) :=
    closure_inter_ball_eq_inter_closedBall (hclosed x) (hconv x) (hne x)
  simpa only [hclosure] using (hF.inter_hasOpenCGraph hopen).closure

omit [CompleteSpace E] in
/-- A continuous moving radius can vanish where its center belongs to the fiber.
At such a point the constrained fiber is a singleton, and nearby constrained
fibers lie in arbitrarily small neighborhoods of that singleton. -/
theorem lowerHemicontinuous_inter_closedBall_of_continuous_radius
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {c : X → E} (hc : Continuous c) {r : X → ℝ} (hr : Continuous r)
    (hfeas : ∀ x, (F x ∩ Metric.ball (c x) (r x)).Nonempty ∨ (r x = 0 ∧ c x ∈ F x)) :
    LowerHemicontinuous (fun x ↦ F x ∩ Metric.closedBall (c x) (r x)) := by
  let G (x : X) := F x ∩ Metric.closedBall (c x) (r x)
  let B (x : X) := closure (F x ∩ Metric.ball (c x) (r x))
  have hB : LowerHemicontinuous B :=
    (hF.inter_hasOpenCGraph (hasOpenCGraph_ball_of_lowerSemicontinuous hc
      hr.lowerSemicontinuous)).closure
  have hBG (x : X) : B x ⊆ G x :=
    closure_minimal (inter_subset_inter_right _ Metric.ball_subset_closedBall)
      ((hclosed x).inter Metric.isClosed_closedBall)
  have hGne (x : X) : (G x).Nonempty := by
    rcases hfeas x with hx | ⟨hx, hcx⟩
    · exact hx.mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)
    · exact ⟨c x, hcx, by simp [hx]⟩
  change LowerHemicontinuous G
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  intro U hU hUx
  rcases hfeas x with hx | ⟨hx, hcx⟩
  · have heq : B x = G x := closure_inter_ball_eq_inter_closedBall (hclosed x) (hconv x) hx
    have hhit := (lowerHemicontinuousAt_iff.mp (hB.lowerHemicontinuousAt x)) U hU
      (heq.symm ▸ hUx)
    exact hhit.mono fun y hy ↦ hy.mono (inter_subset_inter_left _ (hBG y))
  · obtain ⟨z, hzG, hzU⟩ := hUx
    have hzc : z = c x := by
      have hz : dist z (c x) ≤ 0 := hx ▸ Metric.mem_closedBall.mp hzG.2
      exact dist_le_zero.mp hz
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU (c x) (hzc ▸ hzU)
    have hhalf : 0 < δ / 2 := half_pos hδ
    have hnear : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball (c x) (δ / 2) :=
      hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hhalf))
    have hsmall : ∀ᶠ y in 𝓝 x, r y < δ / 2 :=
      hr.continuousAt.eventually (isOpen_Iio.mem_nhds (show r x < δ / 2 from hx.symm ▸ hhalf))
    filter_upwards [hnear, hsmall] with y hy hrsmall
    obtain ⟨w, hw⟩ := hGne y
    refine ⟨w, hw, hsub (Metric.mem_ball.mpr ?_)⟩
    have hw' := Metric.mem_closedBall.mp hw.2
    have hy' := Metric.mem_ball.mp hy
    linarith [dist_triangle w (c y) (c x)]

/-- Quantitative prescribed selection. If the distance of a continuous center
to the fibers varies continuously, a selection can be kept within any fixed
factor greater than one of that distance, including at points of distance zero. -/
theorem exists_selection_extend_dist_le_mul_infDist [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (hd : Continuous (fun x ↦ Metric.infDist (c x) (F x)))
    {k : ℝ} (hk : 1 < k) {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a ∧ dist (g a) (c a) ≤ k * Metric.infDist (c a) (F a)) :
    ∃ f : C(X, E),
      (∀ x, f x ∈ F x ∧ dist (f x) (c x) ≤ k * Metric.infDist (c x) (F x)) ∧
      f.restrict A = g := by
  let r (x : X) := k * Metric.infDist (c x) (F x)
  have hfeas (x : X) : (F x ∩ Metric.ball (c x) (r x)).Nonempty ∨
      (r x = 0 ∧ c x ∈ F x) := by
    by_cases hx : c x ∈ F x
    · exact .inr ⟨by simp [r, Metric.infDist_zero_of_mem hx], hx⟩
    · have hpos := ((hclosed x).notMem_iff_infDist_pos (hne x)).mp hx
      have hlt : Metric.infDist (c x) (F x) < r x := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hk hpos
      obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff (hne x)).mp hlt
      exact .inl ⟨y, hy, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
  have hn (x : X) : (F x ∩ Metric.closedBall (c x) (r x)).Nonempty := by
    rcases hfeas x with hx | ⟨hx, hcx⟩
    · exact hx.mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)
    · exact ⟨c x, hcx, by simp [hx]⟩
  exact exists_continuous_selection_extend_frechet
    (lowerHemicontinuous_inter_closedBall_of_continuous_radius hF hclosed hconv
      c.continuous (continuous_const.mul hd) hfeas) hn
    (fun x ↦ (hclosed x).inter Metric.isClosed_closedBall)
    (fun x ↦ (hconv x).inter (convex_closedBall _ _)) hA hg

/-- A prescribed exact selection on a closed set can attain the prescribed
error tolerance on that set. It extends with the same non-strict error bound
if everywhere there exists a value strictly within the tolerance. -/
theorem exists_selection_extend_dist_le_of_approximation [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {c : X → E} (hc : Continuous c) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (hne : ∀ x, (F x ∩ Metric.ball (c x) (r x)).Nonempty) {A : Set X} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∧ dist (g a) (c a) ≤ r a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∧ dist (f x) (c x) ≤ r x) ∧ f.restrict A = g := by
  have hlhc := lowerHemicontinuous_inter_closedBall_of_exists_mem_ball hF hclosed hconv hc hr hne
  exact exists_continuous_selection_extend_frechet hlhc
    (fun x ↦ (hne x).mono (inter_subset_inter_right _ Metric.ball_subset_closedBall))
    (fun x ↦ (hclosed x).inter Metric.isClosed_closedBall)
    (fun x ↦ (hconv x).inter (convex_closedBall _ _)) hA hg

/-- An approximate selection with lower semicontinuous tolerance can be
replaced by an exact selection within that tolerance. An exact selection
already given on a closed subset and within the tolerance extends. -/
theorem exists_selection_extend_dist_lt_of_approximation [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) {r : X → ℝ} (hr : LowerSemicontinuous r)
    (h : ∀ x, (F x ∩ Metric.ball (c x) (r x)).Nonempty) {A : Set X} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∧ dist (g a) (c a) < r a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∧ dist (f x) (c x) < r x) ∧ f.restrict A = g := by
  exact exists_selection_extend_of_hasOpenCGraph hF
    (hasOpenCGraph_ball_of_lowerSemicontinuous c.continuous hr) h hclosed hconv
    (fun x ↦ convex_ball (c x) (r x)) hA hg

/-- A continuous approximate selection can be replaced by an exact selection
strictly within the prescribed continuous tolerance. -/
theorem exists_selection_dist_lt_of_approximation [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (g : C(X, E)) (r : C(X, ℝ)) (h : ∀ x, (F x ∩ Metric.ball (g x) (r x)).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (f x) (g x) < r x := by
  obtain ⟨f, hf, _⟩ := exists_selection_extend_dist_lt_of_approximation hF hclosed hconv
    g r.continuous.lowerSemicontinuous h (A := ∅) isClosed_empty
    (g := ContinuousMap.const _ 0) (fun x ↦ x.property.elim)
  exact ⟨f, fun x ↦ (hf x).1, fun x ↦ (hf x).2⟩

/-- Suppose every fiber over a closed set meets an open ball of fixed radius
about a continuous map. There is a global selection that lies in the
corresponding closed balls on that set. -/
theorem exists_selection_mem_moving_closedBall_on_closed [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {c : X → E} (hc : Continuous c) {r : ℝ}
    (hAmeet : ∀ x ∈ A, (F x ∩ Metric.ball (c x) r).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ Metric.closedBall (c x) r := by
  obtain ⟨f, hf, hball⟩ :=
    exists_selection_mem_closure_on_closed_of_isComplete hF hne (fun x ↦ (hclosed x).isComplete)
      hconv hA
      (hasOpenCGraph_ball_of_lowerSemicontinuous hc lowerSemicontinuous_const)
      (fun x ↦ convex_ball (c x) r) hAmeet
  exact ⟨f, hf, fun x hx ↦ closure_minimal Metric.ball_subset_closedBall
    Metric.isClosed_closedBall (hball x hx)⟩

/-- A closed set on which every fiber hits an open ball admits a selection
in the corresponding closed ball over that set. -/
theorem exists_selection_mem_closedBall_on_closed [T2Space X] [ParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {c : E} {r : ℝ}
    (hAmeet : ∀ x ∈ A, (F x ∩ Metric.ball c r).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x ∈ A, f x ∈ Metric.closedBall c r :=
  exists_selection_mem_moving_closedBall_on_closed hF hne hclosed hconv hA
    (continuous_const (y := c)) hAmeet

end FiberValues

section DenseSelections

variable {X E : Type*} [TopologicalSpace X] [UniformSpace E] [AddCommGroup E]
  [Module ℝ E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [FirstCountableTopology E] [TopologicalSpace.SeparableSpace E]

/-- Translates of a decreasing convex neighborhood basis by a dense sequence
form a countable convex basis, with the closure of a basic neighborhood
available inside any given open neighborhood. -/
theorem exists_seq_open_convex_basis :
    ∃ D : ℕ × ℕ → Set E, (∀ k, IsOpen (D k)) ∧ (∀ k, Convex ℝ (D k)) ∧
      ∀ (U : Set E), IsOpen U → ∀ y ∈ U, ∃ k, y ∈ D k ∧ closure (D k) ⊆ U := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨V, hV, hstep⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  let D (k : ℕ × ℕ) : Set E := {p | p - b k.1 ∈ V k.2}
  have hD (k : ℕ × ℕ) : IsOpen (D k) :=
    (hstep k.2).1.preimage (continuous_id.sub continuous_const)
  refine ⟨D, hD, ?_, ?_⟩
  · intro k
    have hc : Convex ℝ (V k.2) := (hstep k.2).2.1.2
    exact hc.affine_preimage (AffineMap.id ℝ E - AffineMap.const ℝ E (b k.1))
  · intro U hU y hy
    have ht : {v | y + v ∈ U} ∈ 𝓝 (0 : E) :=
      (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hy)
    obtain ⟨n, hn⟩ := hV.mem_iff.mp ht
    have hN : IsOpen {p | p - y ∈ V (n + 2)} :=
      (hstep (n + 2)).1.preimage (continuous_id.sub continuous_const)
    have hyN : y ∈ {p | p - y ∈ V (n + 2)} := by
      change y - y ∈ V (n + 2)
      rw [sub_self]
      exact mem_of_mem_nhds (hV.mem (n + 2))
    obtain ⟨_, hi, ⟨i, rfl⟩⟩ := hb.inter_open_nonempty _ hN ⟨y, hyN⟩
    have hby : b i - y ∈ V (n + 2) := hi
    refine ⟨(i, n + 2), ?_, ?_⟩
    · change y - b i ∈ V (n + 2)
      rw [← neg_sub]
      exact (hstep (n + 2)).2.1.1.neg_mem_iff.mpr hby
    · intro p hp
      have hpV : p - b i ∈ closure (V (n + 2)) := by
        have hpre : IsClosed ((fun z ↦ z - b i) ⁻¹' closure (V (n + 2))) :=
          isClosed_closure.preimage (continuous_id.sub continuous_const)
        have hsub : D (i, n + 2) ⊆ (fun z ↦ z - b i) ⁻¹' closure (V (n + 2)) :=
          fun z hz ↦ subset_closure (show z - b i ∈ V (n + 2) from hz)
        exact closure_minimal hsub hpre hp
      have h₁ : p - b i ∈ V (n + 1) := (hstep (n + 1)).2.2.2 hpV
      have h₂ : b i - y ∈ V (n + 1) := hV.antitone (Nat.le_succ _) hby
      have hsum : p - y ∈ V n := by
        simpa only [sub_add_sub_cancel] using (hstep n).2.2.1 (Set.add_mem_add h₁ h₂)
      have hmem : y + (p - y) ∈ U := hn hsum
      rwa [add_sub_cancel] at hmem

/-- Countably many closed pieces in each basic open hitting set let one impose
the corresponding convex neighborhood on each piece in turn. -/
private theorem exists_seq_dense_selections_of_select
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hHit : ∀ U : Set E, IsOpen U → IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X))
    (select : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) → (∀ x, IsClosed (G x)) → (∀ x, G x ⊆ F x) →
        ∃ f : C(X, E), ∀ x, f x ∈ G x) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  obtain ⟨D, hDo, hDc, hBasis⟩ := exists_seq_open_convex_basis (E := E)
  let U (k : ℕ × ℕ) := {x | (F x ∩ D k).Nonempty}
  have hcover (k : ℕ × ℕ) : ∃ A : ℕ → Set X, (∀ m, IsClosed (A m)) ∧ (⋃ m, A m) = U k := by
    obtain ⟨B, hBo, hB⟩ := (hHit (D k) (hDo k)).eq_iInter_nat
    refine ⟨fun m ↦ (B m)ᶜ, fun m ↦ (hBo m).isClosed_compl, ?_⟩
    rw [← compl_iInter, ← hB, compl_compl]
  choose A hAc hAu using hcover
  choose g hgF hgD using fun k m ↦
    exists_selection_mem_closure_on_closed_of_select select
      hF hne hclosed hconv (hAc k m)
      ((hDo k).preimage continuous_snd) (fun _ ↦ hDc k)
      (fun x hx ↦ show x ∈ U k from hAu k ▸ mem_iUnion_of_mem m hx)
  obtain ⟨encode, hencode⟩ := exists_surjective_nat ((ℕ × ℕ) × ℕ)
  let f (n : ℕ) : C(X, E) := g (encode n).1 (encode n).2
  refine ⟨f, fun n x ↦ hgF _ _ x, fun x ↦ ?_⟩
  apply Subset.antisymm (closure_minimal (range_subset_iff.mpr fun n ↦ hgF _ _ x) (hclosed x))
  intro y hy
  rw [mem_closure_iff]
  intro W hWo hyW
  obtain ⟨k, hyD, hDW⟩ := hBasis W hWo y hyW
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hAu k ▸ (show x ∈ U k from ⟨y, hy, hyD⟩))
  obtain ⟨n, hn⟩ := hencode (k, m)
  refine ⟨f n x, ?_, mem_range_self n⟩
  apply hDW
  simpa only [f, hn] using hgD k m x hm

omit [AddCommGroup E] [Module ℝ E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [TopologicalSpace.SeparableSpace E] in
/-- A countable family of selections dense in every fiber forces the complement
of every open hitting set to be a `Gδ` set. -/
theorem isGDelta_compl_hit_of_seq_dense_selections {F : X → Set E}
    {f : ℕ → C(X, E)} (hdense : ∀ x, closure (range fun n ↦ f n x) = F x)
    [PerfectlyNormalSpace E] {U : Set E} (hU : IsOpen U) :
    IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X) := by
  have heq : ({x | (F x ∩ U).Nonempty}ᶜ : Set X) = ⋂ n, f n ⁻¹' Uᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff]
    constructor
    · intro h n hmem
      exact h ⟨f n x, hdense x ▸ subset_closure (mem_range_self n), hmem⟩
    · rintro h ⟨y, hyF, hyU⟩
      rw [← hdense x, mem_closure_iff] at hyF
      obtain ⟨_, hy, ⟨n, rfl⟩⟩ := hyF U hU hyU
      exact h n hy
  rw [heq]
  exact IsGδ.iInter fun n ↦ hU.isClosed_compl.isGδ.preimage (f n).continuous

/-- For a lower hemicontinuous closed convex correspondence into a separable
real Fréchet space, a countable fiberwise dense family exists on a normal
countably paracompact domain exactly when each open hitting set is a countable
union of closed sets, provided the target is perfectly normal. -/
theorem exists_seq_dense_selections_iff_hit_compl_isGDelta [NormalSpace X]
    [CountablyParacompactSpace X] [CompleteSpace E] [PerfectlyNormalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧
        ∀ x, closure (range fun n ↦ f n x) = F x) ↔
      ∀ U : Set E, IsOpen U → IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X) := by
  refine ⟨?_, fun hHit ↦ exists_seq_dense_selections_of_select hF hne hclosed hconv hHit
    (fun _ hG hn hc hcl _ ↦ exists_selection_of_countablyParacompactSpace hG hn hc hcl)⟩
  rintro ⟨f, _, hf⟩ U hU
  exact isGDelta_compl_hit_of_seq_dense_selections hf hU

/-- A perfectly normal domain and a separable real Fréchet target admit a
countable family of continuous selections dense in every nonempty closed
convex fiber. -/
theorem exists_seq_dense_selections [PerfectlyNormalSpace X] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  have : CountablyParacompactSpace X := countablyParacompactSpace_of_perfectlyNormal
  exact exists_seq_dense_selections_of_select hF hne hclosed hconv
    (fun U hU ↦ ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF U hU).isClosed_compl).isGδ)
    (fun _ hG hn hc hcl _ ↦ exists_selection_of_countablyParacompactSpace hG hn hc hcl)

end DenseSelections

section ClosedGDeltaSeparators

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- A closed `Gδ` set in a normal space admits countably many continuous
separators with values in `[0, 1]`, each zero on the closed set and some
equal to one at every point of its complement. -/
theorem exists_seq_separators_of_isClosed_isGDelta {A : Set X} (hA : IsClosed A) (hAg : IsGδ A) :
    ∃ w : ℕ → C(X, ℝ), (∀ n, EqOn (w n) 0 A) ∧ (∀ n x, w n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∉ A, ∃ n, w n x = 1 := by
  obtain ⟨U, hUo, hAU⟩ := hAg.eq_iInter_nat
  have hdis (m : ℕ) : Disjoint A (U m)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (hAU ▸ iInter_subset U m)
  choose w hwA hwU hw using fun m ↦
    exists_continuous_zero_one_of_isClosed hA (hUo m).isClosed_compl (hdis m)
  refine ⟨w, hwA, hw, fun x hx ↦ ?_⟩
  rw [hAU, mem_iInter] at hx
  obtain ⟨m, hm⟩ := not_forall.mp hx
  exact ⟨m, hwU m hm⟩

end ClosedGDeltaSeparators

section PrescribedDenseSelections

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Given global fiberwise dense selections and individual extensions of a
prescribed dense sequence, one can choose the extensions to remain dense in
each fiber. Over the closed pieces of the complement of `A`, use one member
of the existing dense sequence at a time. Urysohn weights interpolate with
the individual extensions and preserve each prescribed index on `A`. -/
theorem exists_seq_dense_selections_extend_of_isGDelta
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {s : ℕ → C(X, E)} (hs : ∀ n x, s n x ∈ F x)
    (hsdense : ∀ x, closure (range fun n ↦ s n x) = F x)
    {A : Set X} (hA : IsClosed A) (hAg : IsGδ A) {g : ℕ → C(A, E)}
    (hgdense : ∀ a : A, closure (range fun n ↦ g n a) = F a)
    (hext : ∀ n, ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g n) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧ (∀ n, (f n).restrict A = g n) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  obtain ⟨w, hwA, hw, hw₁⟩ := exists_seq_separators_of_isClosed_isGDelta hA hAg
  choose e he heA using hext
  let idx := Nat.pairEquiv.symm
  let f (n : ℕ) : C(X, E) :=
    ⟨fun x ↦ (1 - w (idx n).2 x) • e n x + w (idx n).2 x • s (idx n).1 x,
      ((continuous_const.sub (w (idx n).2).continuous).smul (e n).continuous).add
        ((w (idx n).2).continuous.smul (s (idx n).1).continuous)⟩
  have hf (n : ℕ) (x : X) : f n x ∈ F x :=
    hconv x (he n x) (hs (idx n).1 x) (sub_nonneg.mpr (hw (idx n).2 x).2)
      (hw (idx n).2 x).1 (sub_add_cancel _ _)
  have hfA (n : ℕ) : (f n).restrict A = g n := by
    refine ContinuousMap.ext fun a ↦ ?_
    change (1 - w (idx n).2 a) • e n a + w (idx n).2 a • s (idx n).1 a = g n a
    simpa only [hwA (idx n).2 a.property, Pi.zero_apply, sub_zero, one_smul, zero_smul, add_zero,
      ContinuousMap.restrict_apply]
      using DFunLike.congr_fun (heA n) a
  refine ⟨f, hf, hfA, fun x ↦ ?_⟩
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    have hfa (n : ℕ) : f n x = g n a := DFunLike.congr_fun (hfA n) a
    simp only [hfa, hgdense, a]
  · obtain ⟨m, hm⟩ := hw₁ x hx
    have hrs : (range fun i ↦ s i x) ⊆ range fun n ↦ f n x := by
      rintro _ ⟨i, rfl⟩
      refine ⟨Nat.pairEquiv (i, m), ?_⟩
      change (1 - w (idx (Nat.pairEquiv (i, m))).2 x) • e (Nat.pairEquiv (i, m)) x +
        w (idx (Nat.pairEquiv (i, m))).2 x • s (idx (Nat.pairEquiv (i, m))).1 x = s i x
      simp only [idx, Equiv.symm_apply_apply, hm, sub_self, zero_smul, one_smul, zero_add]
    refine subset_antisymm (closure_minimal (range_subset_iff.mpr fun n ↦ hf n x) (hclosed x)) ?_
    exact hsdense x ▸ closure_mono hrs

end PrescribedDenseSelections

section PrescribedFrechetDenseSelections

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
  [UniformSpace E] [AddCommGroup E] [Module ℝ E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
  [TopologicalSpace.SeparableSpace E] [PerfectlyNormalSpace E]

/-- The separable closed convex selection theorem in §3 and Example 1.3*
extend a prescribed countable dense family from a closed `Gδ` subset, when
every open hitting set is a countable union of closed subsets of the domain. -/
theorem exists_seq_dense_selections_extend_of_hit_compl_isGDelta
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hHit : ∀ U : Set E, IsOpen U → IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X))
    {A : Set X} (hA : IsClosed A) (hAg : IsGδ A) {g : ℕ → C(A, E)}
    (hgdense : ∀ a : A, closure (range fun n ↦ g n a) = F a) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧ (∀ n, (f n).restrict A = g n) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  obtain ⟨s, hs, hsdense⟩ :=
    (exists_seq_dense_selections_iff_hit_compl_isGDelta hF hne hclosed hconv).mpr hHit
  refine exists_seq_dense_selections_extend_of_isGDelta hclosed hconv hs hsdense hA hAg hgdense
    fun n ↦ exists_selection_extend_of_countablyParacompactSpace hF hne hconv hclosed hA ?_
  exact fun a ↦ hgdense a ▸ subset_closure (mem_range_self n)

end PrescribedFrechetDenseSelections

section DenseRealSelections

variable {X : Type*} [TopologicalSpace X]

/-- Countably many global selections dense in each closed real interval
characterize perfect normality. For necessity, use the interval `[0, 1]`
with its values prescribed to be zero on an arbitrary closed set. A
strictly positive average of the dense selections has exactly that zero set. -/
theorem perfectlyNormalSpace_iff_hasDenseRealSelections :
    PerfectlyNormalSpace X ↔
      ∀ F : X → Set ℝ, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
          ∃ f : ℕ → C(X, ℝ), (∀ n x, f n x ∈ F x) ∧
            ∀ x, closure (range fun n ↦ f n x) = F x := by
  constructor
  · intro h F hF hne hclosed hconv
    have : PerfectlyNormalSpace X := h
    exact exists_seq_dense_selections hF hne hclosed hconv
  · intro select
    rw [perfectlyNormalSpace_iff_forall_isClosed_preimage_zero]
    intro A hA
    let F₀ (_ : X) : Set ℝ := Icc 0 1
    let F := prescribeOn F₀ A (ContinuousMap.const A 0)
    have hg (a : A) : ContinuousMap.const A 0 a ∈ F₀ a.val := ⟨le_rfl, zero_le_one⟩
    have hF : LowerHemicontinuous F :=
      lowerHemicontinuous_prescribeOn LowerHemicontinuous.const hA
        (ContinuousMap.const A (0 : ℝ)).continuous hg
    have hval (x : X) : (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x) := by
      by_cases hx : x ∈ A
      · rw [show F x = {0} from prescribeOn_of_mem hx]
        exact ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
      · rw [show F x = Icc 0 1 from prescribeOn_of_notMem hx]
        exact ⟨nonempty_Icc.mpr zero_le_one, isClosed_Icc, convex_Icc _ _⟩
    obtain ⟨f, hf, hdense⟩ := select F hF (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1)
      (fun x ↦ (hval x).2.2)
    have hb (n : ℕ) (x : X) : f n x ∈ Icc (0 : ℝ) 1 := prescribeOn_subset hg x (hf n x)
    have hzero (x : X) (hx : x ∈ A) (n : ℕ) : f n x = 0 := by
      simpa only [F, prescribeOn_of_mem hx, ContinuousMap.const_apply, mem_singleton_iff] using hf n x
    have hpos (x : X) (hx : x ∉ A) : ∃ n, 0 < f n x := by
      by_contra! h
      have h1 : (1 : ℝ) ∈ F x := by
        rw [show F x = Icc 0 1 from prescribeOn_of_notMem hx]
        exact ⟨zero_le_one, le_rfl⟩
      rw [← hdense x] at h1
      have : (1 : ℝ) ∈ Iic 0 :=
        closure_minimal (range_subset_iff.mpr h) isClosed_Iic h1
      exact one_pos.not_ge this
    let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
    have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
    let p (n : ℕ) (x : X) := w n * f n x
    have hp0 (n : ℕ) (x : X) : 0 ≤ p n x :=
      mul_nonneg (hw n).le (hb n x).1
    have hple (n : ℕ) (x : X) : ‖p n x‖ ≤ w n := by
      rw [Real.norm_of_nonneg (hp0 n x)]
      exact mul_le_of_le_one_right (hw n).le (hb n x).2
    have hws : Summable w := summable_geometric_two' 1
    let u : C(X, ℝ) := ⟨fun x ↦ ∑' n, p n x, continuous_tsum
      (fun n ↦ continuous_const.mul (f n).continuous) hws hple⟩
    have hs (x : X) : Summable (fun n ↦ p n x) :=
      hws.of_norm_bounded (fun n ↦ hple n x)
    refine ⟨u, ?_, fun x ↦ ⟨tsum_nonneg (fun n ↦ hp0 n x), ?_⟩⟩
    · ext x
      change x ∈ A ↔ (∑' n, p n x) = 0
      refine ⟨fun hx ↦ by simp [p, hzero x hx], fun hx ↦ ?_⟩
      by_contra hnot
      obtain ⟨n, hn⟩ := hpos x hnot
      exact ((hs x).tsum_pos (fun i ↦ hp0 i x) n (mul_pos (hw n) hn)).ne' hx
    · change (∑' n, p n x) ≤ 1
      calc
        _ ≤ ∑' n, w n := (hs x).tsum_le_tsum
          (fun n ↦ (le_abs_self (p n x)).trans (hple n x)) hws
        _ = 1 := tsum_geometric_two' 1

end DenseRealSelections

section LinearSection

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A continuous section of a linear map identifies each fiber with the kernel
by subtracting the value of the section on that fiber. -/
@[expose] def homeomorphKerProdOfSection (T : E →L[ℝ] Y) (s : C(Y, E))
    (hs : Function.RightInverse s T) : E ≃ₜ (T.ker × Y) := by
  let p (x : E) : T.ker := ⟨x - s (T x), by
    change T (x - s (T x)) = 0
    rw [map_sub, hs (T x), sub_self]⟩
  exact {
    toFun := fun x ↦ (p x, T x)
    invFun := fun z ↦ z.1.val + s z.2
    left_inv := fun x ↦ sub_add_cancel x (s (T x))
    right_inv := by
      rintro ⟨k, y⟩
      have hk : T k.val = 0 := k.property
      have hTy : T (k.val + s y) = y := by rw [map_add, hk, hs y, zero_add]
      refine Prod.ext (Subtype.ext ?_) hTy
      change k.val + s y - s (T (k.val + s y)) = k.val
      rw [hTy, add_sub_cancel_right]
    continuous_toFun :=
      ((continuous_id.sub (s.continuous.comp T.continuous)).subtype_mk _).prodMk T.continuous
    continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
      (s.continuous.comp continuous_snd) }

end LinearSection


section LinearSurjections

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A strict uniform preimage bound makes the bounded fibers on the unit
sphere lower hemicontinuous, including at the boundary of the norm bound. -/
private theorem exists_bounded_section_on_sphere
    (T : E →L[ℝ] Y) (hT : Function.Surjective T) {k C : ℝ} (hkC : k < C)
    (hk : ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ k * ‖y‖)
    {A : Set Y} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, T (g a) = a.val ∧ ‖g a‖ ≤ C * ‖a.val‖) :
    ∃ s : C(Metric.sphere (0 : Y) 1, E),
      (∀ y, T (s y) = y.val ∧ ‖s y‖ ≤ C) ∧
      ∀ (y : Metric.sphere (0 : Y) 1) (hy : y.val ∈ A), s y = g ⟨y.val, hy⟩ := by
  let S := Metric.sphere (0 : Y) 1
  let F (y : S) := T ⁻¹' {(y : Y)}
  let B : Set S := Subtype.val ⁻¹' A
  have hF : LowerHemicontinuous F :=
    ((isOpenMap_iff_lowerHemicontinuous.mp (T.isOpenMap hT)).comp continuous_subtype_val)
  have hFc (y : S) : IsClosed (F y) := isClosed_singleton.preimage T.continuous
  have hFconv (y : S) : Convex ℝ (F y) :=
    (convex_singleton (y : Y)).linear_preimage T.toLinearMap
  have hstrict (y : S) : (F y ∩ Metric.ball 0 C).Nonempty := by
    obtain ⟨x, hxy, hx⟩ := hk y
    have hy := mem_sphere_zero_iff_norm.mp y.property
    rw [hy, mul_one] at hx
    exact ⟨x, hxy, mem_ball_zero_iff.mpr (hx.trans_lt hkC)⟩
  let gB : C(B, E) := g.comp
    ⟨fun y ↦ ⟨y.val.val, y.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hgB (y : B) : gB y ∈ F y.val ∧ dist (gB y) 0 ≤ C := by
    have h := hg ⟨y.val.val, y.property⟩
    have hy := mem_sphere_zero_iff_norm.mp y.val.property
    rw [hy, mul_one] at h
    refine ⟨h.1, ?_⟩
    rw [dist_zero_right]
    exact h.2
  obtain ⟨s, hs, hsg⟩ := exists_selection_extend_dist_le_of_approximation hF hFc hFconv
    continuous_const lowerSemicontinuous_const hstrict
    (hA.preimage continuous_subtype_val) hgB
  refine ⟨s, fun y ↦ ⟨(hs y).1, by simpa only [dist_zero_right] using (hs y).2⟩, fun y hy ↦ ?_⟩
  exact DFunLike.congr_fun hsg (⟨y, hy⟩ : B)

end LinearSurjections

section HomogeneousExtension

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private noncomputable def direction (y : {y : Y // y ≠ 0}) : Metric.sphere (0 : Y) 1 :=
  ⟨‖y.val‖⁻¹ • y.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.property)]⟩

private theorem continuous_direction : Continuous (direction (Y := Y)) := by
  refine ((continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.property).smul
    continuous_subtype_val).subtype_mk _

/-- A continuous section on the unit sphere with von Neumann bounded range
extends radially and by odd symmetrization to a continuous homogeneous
section. The extension retains the prescribed section and every convex
fiber constraint stable under simultaneous rescaling. -/
theorem exists_homogeneous_rightInverse_extend_of_bounded_sphere_section
    (T : E →L[ℝ] Y) (g : C(Metric.sphere (0 : Y) 1, E))
    (hg : ∀ y, T (g y) = y.val) (hgB : Bornology.IsVonNBounded ℝ (range g))
    {A : Set Y} (hAs : ∀ (c : ℝ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {s : C(A, E)} (hs : ∀ (c : ℝ) (y : A), s ⟨c • y.val, hAs c y.property⟩ = c • s y)
    (hgs : ∀ (y : Metric.sphere (0 : Y) 1) (hy : y.val ∈ A), g y = s ⟨y.val, hy⟩)
    {F : Y → Set E} (hF₀ : 0 ∈ F 0) (hFc : ∀ y, Convex ℝ (F y))
    (hFs : ∀ (c : ℝ) (y : Y) {x : E}, x ∈ F y → c • x ∈ F (c • y))
    (hgF : ∀ y : Metric.sphere (0 : Y) 1, g y ∈ F y.val) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      f.restrict A = s ∧ ∀ y, f y ∈ F y := by
  classical
  let R (y : Y) : E := if hy : y ≠ 0 then ‖y‖ • g (direction ⟨y, hy⟩) else 0
  have hR0 : R 0 = 0 := by simp [R]
  have hRdef {y : Y} (hy : y ≠ 0) : R y = ‖y‖ • g (direction ⟨y, hy⟩) :=
    dite_eq_left hy
  have hRright : Function.RightInverse R T := by
    intro y
    by_cases hy : y = 0
    · simp [hy, hR0]
    · rw [hRdef hy, map_smul, hg]
      change ‖y‖ • (‖y‖⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  have hRpos {c : ℝ} (hc : 0 < c) (y : Y) : R (c • y) = c • R y := by
    by_cases hy : y = 0
    · simp [hy, hR0]
    have hyc : c • y ≠ 0 := smul_ne_zero hc.ne' hy
    have hcn : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hd : direction (⟨c • y, hyc⟩ : {y : Y // y ≠ 0}) = direction ⟨y, hy⟩ := by
      apply Subtype.ext
      change ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
      rw [hcn, smul_smul]
      congr 1
      field_simp
    rw [hRdef hyc, hRdef hy, hd, hcn, smul_smul]
  have hRcont : Continuous R := by
    have hpunc : ContinuousOn R ({0} : Set Y)ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let d (y : ↥(({0} : Set Y)ᶜ)) : {y : Y // y ≠ 0} := ⟨y, y.property⟩
      have hd : Continuous d := continuous_subtype_val.subtype_mk _
      have hc := continuous_subtype_val.norm.smul (g.continuous.comp (continuous_direction.comp hd))
      convert hc using 1
      ext y
      exact hRdef y.property
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst y
      rw [← continuousWithinAt_compl_self]
      let v (z : Y) : E := if hz : z ≠ 0 then g (direction ⟨z, hz⟩) else 0
      have hv : ∀ᶠ z in 𝓝[({0} : Set Y)ᶜ] 0, v z ∈ range g := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        refine ⟨direction ⟨z, hz⟩, ?_⟩
        simp [v, show z ≠ 0 from hz]
      rw [ContinuousWithinAt, hR0]
      refine (hgB.smul_tendsto_zero (ε := fun z : Y ↦ ‖z‖) hv ?_).congr' ?_
      · simpa only [ContinuousWithinAt, norm_zero] using
          (continuous_norm.continuousWithinAt : ContinuousWithinAt (fun z : Y ↦ ‖z‖) _ 0)
      · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set Y)ᶜ) (a := (0 : Y))] with z hz
        change ‖z‖ • v z = R z
        rw [hRdef hz]
        simp [v, show z ≠ 0 from hz]
    · exact hpunc.continuousAt (isOpen_compl_singleton.mem_nhds hy)
  let f : C(Y, E) := ⟨fun y ↦ (1 / 2 : ℝ) • (R y - R (-y)),
    continuous_const.smul (hRcont.sub (hRcont.comp continuous_neg))⟩
  have hodd (y : Y) : f (-y) = -f y := by
    change (1 / 2 : ℝ) • (R (-y) - R (- -y)) = -((1 / 2 : ℝ) • (R y - R (-y)))
    rw [neg_neg, ← smul_neg, neg_sub]
  have hfpos {c : ℝ} (hc : 0 < c) (y : Y) : f (c • y) = c • f y := by
    change (1 / 2 : ℝ) • (R (c • y) - R (-(c • y))) =
      c • ((1 / 2 : ℝ) • (R y - R (-y)))
    rw [← smul_neg, hRpos hc y, hRpos hc (-y), ← smul_sub, smul_comm]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro y
    change T ((1 / 2 : ℝ) • (R y - R (-y))) = y
    rw [map_smul, map_sub, hRright y, hRright (-y), sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · intro c y
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have heq : c • y = -((-c) • y) := by rw [neg_smul, neg_neg]
      rw [heq, hodd, hfpos (neg_pos.mpr hc), neg_smul, neg_neg]
    · simp [f, hR0]
    · exact hfpos hc y
  · have hagree (y : A) : R y.val = s y := by
      by_cases hy : y.val = 0
      · have hsy : s y = 0 := by
          have hzero : y = (⟨(0 : ℝ) • y.val, hAs 0 y.property⟩ : A) :=
            Subtype.ext (by simp [hy])
          exact (congrArg s hzero).trans (by rw [hs, zero_smul])
        rw [hy, hR0, hsy]
      · rw [hRdef hy, hgs _ (hAs ‖y.val‖⁻¹ y.property)]
        change ‖y.val‖ • s ⟨‖y.val‖⁻¹ • y.val, hAs _ y.property⟩ = s y
        rw [hs, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    refine ContinuousMap.ext fun y ↦ ?_
    have hny : -y.val ∈ A := by simpa using hAs (-1) y.property
    have hsn : s ⟨-y.val, hny⟩ = -s y := by simpa using hs (-1) y
    change (1 / 2 : ℝ) • (R y.val - R (-y.val)) = s y
    rw [hagree y, ← show (⟨-y.val, hny⟩ : A).val = -y.val from rfl,
      hagree ⟨-y.val, hny⟩, hsn, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · have hRF (y : Y) : R y ∈ F y := by
      by_cases hy : y = 0
      · simpa only [hy, hR0] using hF₀
      rw [hRdef hy]
      have h := hFs ‖y‖ (direction ⟨y, hy⟩).val (hgF (direction ⟨y, hy⟩))
      have heq : ‖y‖ • (direction ⟨y, hy⟩).val = y := by
        change ‖y‖ • (‖y‖⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
      rw [heq] at h
      exact h
    intro y
    have hneg : -R (-y) ∈ F y := by simpa using hFs (-1) (-y) (hRF (-y))
    change (1 / 2 : ℝ) • (R y - R (-y)) ∈ F y
    rw [sub_eq_add_neg, smul_add]
    exact hFc y (hRF y) hneg (by norm_num) (by norm_num) (by norm_num)

end HomogeneousExtension

section LinearSurjections

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace E] [CompleteSpace Y] in
private theorem exists_continuous_homogeneous_rightInverse_extend_of_sphere_section
    (T : E →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (g : C(Metric.sphere (0 : Y) 1, E)) (hg : ∀ y, T (g y) = y.val ∧ ‖g y‖ ≤ C)
    {A : Set Y} (hAs : ∀ (c : ℝ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {s : C(A, E)} (hs : ∀ (c : ℝ) (y : A), s ⟨c • y.val, hAs c y.property⟩ = c • s y)
    (hgs : ∀ (y : Metric.sphere (0 : Y) 1) (hy : y.val ∈ A), g y = s ⟨y.val, hy⟩)
    {F : Y → Set E} (hF₀ : 0 ∈ F 0) (hFc : ∀ y, Convex ℝ (F y))
    (hFs : ∀ (c : ℝ) (y : Y) {x : E}, x ∈ F y → c • x ∈ F (c • y))
    (hgF : ∀ y : Metric.sphere (0 : Y) 1, g y ∈ F y.val) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ ≤ C * ‖y‖) ∧ f.restrict A = s ∧ ∀ y, f y ∈ F y := by
  let G (y : Y) := F y ∩ Metric.closedBall (0 : E) (C * ‖y‖)
  have hzero : 0 ∈ G 0 := ⟨hF₀, Metric.mem_closedBall_self (mul_nonneg hC.le (norm_nonneg _))⟩
  have hconv (y : Y) : Convex ℝ (G y) := (hFc y).inter (convex_closedBall _ _)
  have hsmul (c : ℝ) (y : Y) {x : E} (hx : x ∈ G y) : c • x ∈ G (c • y) := by
    refine ⟨hFs c y hx.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [norm_smul, norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.2) (norm_nonneg c)
  have hB : range g ⊆ Metric.closedBall (0 : E) C :=
    range_subset_iff.mpr fun y ↦ mem_closedBall_zero_iff.mpr (hg y).2
  have hG (y : Metric.sphere (0 : Y) 1) : g y ∈ G y.val := by
    refine ⟨hgF y, mem_closedBall_zero_iff.mpr ?_⟩
    rw [mem_sphere_zero_iff_norm.mp y.property, mul_one]
    exact (hg y).2
  obtain ⟨f, hf, hfsmul, hfs, hfG⟩ :=
    exists_homogeneous_rightInverse_extend_of_bounded_sphere_section T g (fun y ↦ (hg y).1)
      ((NormedSpace.isVonNBounded_closedBall ℝ E C).subset hB) hAs hs hgs hzero hconv hsmul hG
  exact ⟨f, hf, hfsmul, fun y ↦ mem_closedBall_zero_iff.mp (hfG y).2,
    hfs, fun y ↦ (hfG y).1⟩

omit [CompleteSpace E] [CompleteSpace Y] in
/-- A section on the unit sphere with a bounded norm and a convex constraint
that respects simultaneous rescaling gives a continuous homogeneous right
inverse satisfying the same constraint. -/
theorem exists_continuous_homogeneous_rightInverse_of_sphere_section_mem
    (T : E →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (g : C(Metric.sphere (0 : Y) 1, E)) (hg : ∀ y, T (g y) = y.val ∧ ‖g y‖ ≤ C)
    {F : Y → Set E} (hF₀ : 0 ∈ F 0) (hFc : ∀ y, Convex ℝ (F y))
    (hFs : ∀ (c : ℝ) (y : Y) {x : E}, x ∈ F y → c • x ∈ F (c • y))
    (hgF : ∀ y : Metric.sphere (0 : Y) 1, g y ∈ F y.val) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ ≤ C * ‖y‖) ∧ ∀ y, f y ∈ F y := by
  obtain ⟨f, hf, hsmul, hnorm, _, hfF⟩ :=
    exists_continuous_homogeneous_rightInverse_extend_of_sphere_section T hC g hg
      (A := ∅) (fun _ _ hy ↦ hy.elim) (s := ContinuousMap.const (↑(∅ : Set Y)) 0)
      (fun _ y ↦ y.property.elim) (fun _ hy ↦ hy.elim) hF₀ hFc hFs hgF
  exact ⟨f, hf, hsmul, hnorm, hfF⟩

omit [CompleteSpace E] [CompleteSpace Y] in
/-- A bounded continuous section on the unit sphere gives a real-homogeneous
continuous right inverse with the same norm bound. -/
theorem exists_continuous_homogeneous_rightInverse_of_sphere_section
    (T : E →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (g : C(Metric.sphere (0 : Y) 1, E)) (hg : ∀ y, T (g y) = y.val ∧ ‖g y‖ ≤ C) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      ∀ y, ‖f y‖ ≤ C * ‖y‖ := by
  obtain ⟨f, hf, hsmul, hnorm, _⟩ :=
    exists_continuous_homogeneous_rightInverse_of_sphere_section_mem T hC g hg
      (F := fun _ ↦ univ) (mem_univ _) (fun _ ↦ convex_univ) (fun _ _ _ _ ↦ mem_univ _)
      (fun _ ↦ mem_univ _)
  exact ⟨f, hf, hsmul, hnorm⟩

/-- A bounded real-homogeneous section on a closed, scalar-invariant subset
extends without increasing its bound, provided the norm bound allows a
strictly smaller uniform bound for the existence of individual preimages. -/
theorem exists_continuous_linearSurjection_rightInverse_extend_of_bound
    (T : E →L[ℝ] Y) (hT : Function.Surjective T) {k C : ℝ} (hC : 0 < C) (hkC : k < C)
    (hk : ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ k * ‖y‖)
    {A : Set Y} (hA : IsClosed A) (hAs : ∀ (c : ℝ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {g : C(A, E)} (hg : ∀ a : A, T (g a) = a.val ∧ ‖g a‖ ≤ C * ‖a.val‖)
    (hgs : ∀ (c : ℝ) (a : A), g ⟨c • a.val, hAs c a.property⟩ = c • g a) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ ≤ C * ‖y‖) ∧ f.restrict A = g := by
  obtain ⟨s, hs, hsg⟩ := exists_bounded_section_on_sphere T hT hkC hk hA hg
  obtain ⟨f, hf, hsmul, hnorm, hfg, _⟩ :=
    exists_continuous_homogeneous_rightInverse_extend_of_sphere_section T hC s hs hAs hgs hsg
      (F := fun _ ↦ univ) (mem_univ _) (fun _ ↦ convex_univ) (fun _ _ _ _ ↦ mem_univ _)
      (fun _ ↦ mem_univ _)
  exact ⟨f, hf, hsmul, hnorm, hfg⟩

/-- The homogeneous continuous right-inverse construction over the reals.
Any strict slack above a uniform preimage norm bound is allowed. -/
theorem exists_continuous_linearSurjection_rightInverse_of_bound
    (T : E →L[ℝ] Y) (hT : Function.Surjective T) {k C : ℝ} (hC : 0 < C)
    (hkC : k < C) (hk : ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ k * ‖y‖) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧
      ∀ y, ‖f y‖ ≤ C * ‖y‖ := by
  obtain ⟨f, hf, hsmul, hnorm, _⟩ :=
    exists_continuous_linearSurjection_rightInverse_extend_of_bound T hT hC hkC hk
      (A := ∅) isClosed_empty (fun _ _ hy ↦ hy.elim) (g := ContinuousMap.const (↑(∅ : Set Y)) 0)
      (fun y ↦ y.property.elim) (fun _ y ↦ y.property.elim)
  exact ⟨f, hf, hsmul, hnorm⟩

/-- A surjective real Banach-space operator has a continuous homogeneous right
inverse with a global linear bound on its norm. -/
theorem exists_continuous_linearSurjection_rightInverse
    (T : E →L[ℝ] Y) (hT : Function.Surjective T) :
    ∃ (f : C(Y, E)) (C : ℝ), 0 < C ∧ Function.RightInverse f T ∧
      (∀ c : ℝ, ∀ y, f (c • y) = c • f y) ∧ ∀ y, ‖f y‖ ≤ C * ‖y‖ := by
  obtain ⟨k, hk, hpre⟩ := T.exists_preimage_norm_le hT
  obtain ⟨f, hf, hh, hb⟩ := exists_continuous_linearSurjection_rightInverse_of_bound
    T hT (C := k + 1) (by positivity) (by linarith) hpre
  exact ⟨f, k + 1, by positivity, hf, hh, hb⟩

/-- A surjective bounded operator between real Banach spaces is the second
coordinate of a homogeneous homeomorphism with the product of its kernel and
its codomain. This is a consequence of the homogeneous section proved above.
The printed Proposition 7.2 statement is
`exists_continuous_linearSurjection_rightInverse`. -/
theorem exists_homogeneous_homeomorph_kerProd (T : E →L[ℝ] Y) (hT : Function.Surjective T) :
    ∃ e : E ≃ₜ (T.ker × Y), (∀ x, (e x).2 = T x) ∧ (∀ x : T.ker, e x = (x, 0)) ∧
      ∀ (a : ℝ) (x : E), e (a • x) = a • e x := by
  obtain ⟨s, _, _, hs, hsmul, _⟩ := exists_continuous_linearSurjection_rightInverse T hT
  have hs0 : s 0 = 0 := by simpa using hsmul 0 0
  let e := homeomorphKerProdOfSection T s hs
  refine ⟨e, fun _ ↦ rfl, fun k ↦ ?_, fun a x ↦ ?_⟩
  · have hk : T (k : E) = 0 := k.property
    refine Prod.ext (Subtype.ext ?_) hk
    change k.val - s (T k.val) = k.val
    rw [hk, hs0, sub_zero]
  · apply Prod.ext
    · apply Subtype.ext
      change a • x - s (T (a • x)) = a • (x - s (T x))
      rw [map_smul, hsmul, smul_sub]
    · exact map_smul T a x

end LinearSurjections

end UWCommons.MichaelSelections
