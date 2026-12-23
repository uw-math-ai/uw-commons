module

public import PaperLib.Analysis.LocallyConvex.Completion
public import UWCommons.MichaelSelections.SelectionApplications

import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Continuous sections of Fréchet quotients

This is an application of Theorem 3.2″ and Example 1.3* of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>. The source selection theorem says that every
lower semicontinuous correspondence from a paracompact Hausdorff space into a
real Banach space with nonempty closed convex values has a continuous selection.
Singleton prescription extends any continuous selection on a closed subset.

Here, every continuous linear surjection of real Fréchet spaces admits a
continuous section extending any continuous section on a closed subset of the
target. In particular it admits a section sending zero to zero and a
homeomorphism of the source with the product of its kernel and its target.
The homeomorphism identifies the operator with the second projection and
intertwines translations by the kernel. For a closed subspace, these conclusions
also hold for the canonical quotient map. The fibers of an open linear map are
lower hemicontinuous, and they are nonempty closed affine sets. PaperLib supplies
the Fréchet open mapping theorem and the completely metrizable topology, and
Mathlib supplies continuous selection for Fréchet targets.

More generally, if the source is a first-countable Hausdorff locally convex
real space and the target is paracompact Hausdorff, a continuous open linear
surjection with complete kernel has the same section and product conclusions.
Each fiber is a translate of the complete kernel and can be selected using
the complete-convex-fiber version of Example 1.3*.
-/

public section

open Set
open scoped Uniformity

namespace UWCommons.MichaelSelections

section OpenLinearMap

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [T2Space E] [FirstCountableTopology E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [T2Space Y] [ParacompactSpace Y]

/-- A continuous section of an open linear surjection with complete kernel
extends from any closed subset of a paracompact Hausdorff target. -/
theorem exists_continuous_section_extend_of_isComplete_ker
    (T : E →L[ℝ] Y) (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (hker : IsComplete (T.ker : Set E))
    {A : Set Y} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, T (g a) = a.val) :
    ∃ s : C(Y, E), Function.RightInverse s T ∧ s.restrict A = g := by
  let F (y : Y) := T ⁻¹' ({y} : Set Y)
  have hF : LowerHemicontinuous F := isOpenMap_iff_lowerHemicontinuous.mp hTo
  refine exists_continuous_selection_extend_of_isComplete hF (fun y ↦ hTs y) ?_
    (fun y ↦ (convex_singleton y).linear_preimage T.toLinearMap) hA hg
  intro y
  obtain ⟨z, hz⟩ := hTs y
  let tr : E ≃ᵤ E :=
    { toEquiv := Equiv.addLeft z
      uniformContinuous_toFun := uniformContinuous_const.add uniformContinuous_id
      uniformContinuous_invFun := uniformContinuous_const.add uniformContinuous_id }
  have hfib : tr '' (T.ker : Set E) = F y := by
    ext x
    change x ∈ tr '' (T.ker : Set E) ↔ T x = y
    constructor
    · rintro ⟨w, hw, rfl⟩
      change T (z + w) = y
      rw [map_add, hz, show T w = 0 from hw, add_zero]
    · intro hx
      refine ⟨-z + x, ?_, ?_⟩
      · change T (-z + x) = 0
        rw [map_add, map_neg, hz, hx, neg_add_cancel]
      · change z + (-z + x) = x
        rw [← add_assoc, add_neg_cancel, zero_add]
  rw [← hfib]
  exact tr.isUniformEmbedding.isComplete_iff.mpr hker

/-- An open linear surjection with complete kernel onto a paracompact
Hausdorff target is topologically the projection from the product of its
kernel and its target. The homeomorphism intertwines translations by the kernel. -/
theorem exists_homeomorph_kerProd_of_isComplete_ker
    (T : E →L[ℝ] Y) (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (hker : IsComplete (T.ker : Set E)) :
    ∃ e : E ≃ₜ (T.ker × Y), (∀ x, (e x).2 = T x) ∧ (∀ k : T.ker, e k = (k, 0)) ∧
      ∀ (k : T.ker) (x : E), e (k.val + x) = (k + (e x).1, (e x).2) := by
  let g := ContinuousMap.const ({0} : Set Y) (0 : E)
  have hg (a : ({0} : Set Y)) : T (g a) = a.val := by
    rw [mem_singleton_iff.mp a.property]
    exact T.map_zero
  obtain ⟨s, hs, hsg⟩ := exists_continuous_section_extend_of_isComplete_ker
    T hTo hTs hker isClosed_singleton hg
  have hs0 : s 0 = 0 := DFunLike.congr_fun hsg ⟨0, mem_singleton _⟩
  refine ⟨homeomorphKerProdOfSection T s hs, fun _ ↦ rfl, ?_, ?_⟩
  · intro k
    have hk : T k.val = 0 := k.property
    refine Prod.ext (Subtype.ext ?_) hk
    change k.val - s (T k.val) = k.val
    rw [hk, hs0, sub_zero]
  · intro k x
    have hk : T k.val = 0 := k.property
    have hTx : T (k.val + x) = T x := by rw [map_add, hk, zero_add]
    refine Prod.ext (Subtype.ext ?_) hTx
    change (k.val + x) - s (T (k.val + x)) = k.val + (x - s (T x))
    rw [hTx, add_sub_assoc]

end OpenLinearMap

section OpenLinearMapFrechet

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [hE : IsFrechetSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [T2Space Y] [ParacompactSpace Y]

/-- A continuous section of an open linear surjection from a real Fréchet space
extends from any closed subset of a paracompact Hausdorff target. -/
theorem exists_continuous_section_extend_of_isOpenMap_linear
    (T : E →L[ℝ] Y) (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    {A : Set Y} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, T (g a) = a.val) :
    ∃ s : C(Y, E), Function.RightInverse s T ∧ s.restrict A = g := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : FirstCountableTopology E := hE.firstCountableTopology
  let : CompleteSpace E := hE.completeSpace
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  exact exists_continuous_section_extend_of_isComplete_ker T hTo hTs T.isClosed_ker.isComplete hA hg

/-- An open linear surjection from a real Fréchet space onto a paracompact
Hausdorff target is topologically a product projection. -/
theorem exists_homeomorph_kerProd_of_isOpenMap_linear
    (T : E →L[ℝ] Y) (hTo : IsOpenMap T) (hTs : Function.Surjective T) :
    ∃ e : E ≃ₜ (T.ker × Y), (∀ x, (e x).2 = T x) ∧ (∀ k : T.ker, e k = (k, 0)) ∧
      ∀ (k : T.ker) (x : E), e (k.val + x) = (k + (e x).1, (e x).2) := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : FirstCountableTopology E := hE.firstCountableTopology
  let : CompleteSpace E := hE.completeSpace
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  exact exists_homeomorph_kerProd_of_isComplete_ker T hTo hTs T.isClosed_ker.isComplete

end OpenLinearMapFrechet

section FrechetSurjection

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsFrechetSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [hY : IsFrechetSpace ℝ Y]

private theorem isOpenMap_of_surjective_frechet (T : E →L[ℝ] Y)
    (hT : Function.Surjective T) : IsOpenMap T := by
  let : IsUniformAddGroup Y := hY.isUniformAddGroup
  let : T2Space Y := hY.t2Space
  let : FirstCountableTopology Y := hY.firstCountableTopology
  let : ContinuousSMul ℝ Y := (PolynormableSpace.withSeminorms ℝ Y).continuousSMul
  let : BaireSpace Y := hY.baireSpace
  have hn : ¬ IsMeagre (range T) := by
    rw [range_eq_univ.mpr hT]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  exact T.isOpenMap_of_not_isMeagre_range_frechet hn

/-- A continuous linear surjection of real Fréchet spaces admits a continuous
section extending any continuous section on a closed subset of its target. -/
theorem exists_continuous_section_extend_frechet (T : E →L[ℝ] Y)
    (hT : Function.Surjective T) {A : Set Y} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, T (g a) = a.val) :
    ∃ s : C(Y, E), Function.RightInverse s T ∧ s.restrict A = g := by
  let : T2Space Y := hY.t2Space
  let : TopologicalSpace.IsCompletelyMetrizableSpace Y := hY.isCompletelyMetrizableSpace
  exact exists_continuous_section_extend_of_isOpenMap_linear T
    (isOpenMap_of_surjective_frechet T hT) hT hA hg

/-- A continuous linear surjection of real Fréchet spaces is topologically
the product projection, via a homeomorphism respecting kernel translations. -/
theorem exists_homeomorph_kerProd_frechet (T : E →L[ℝ] Y) (hT : Function.Surjective T) :
    ∃ e : E ≃ₜ (T.ker × Y), (∀ x, (e x).2 = T x) ∧ (∀ k : T.ker, e k = (k, 0)) ∧
      ∀ (k : T.ker) (x : E), e (k.val + x) = (k + (e x).1, (e x).2) := by
  let : T2Space Y := hY.t2Space
  let : TopologicalSpace.IsCompletelyMetrizableSpace Y := hY.isCompletelyMetrizableSpace
  exact exists_homeomorph_kerProd_of_isOpenMap_linear T (isOpenMap_of_surjective_frechet T hT) hT

end FrechetSurjection

section CompleteSubmodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [T2Space E] [FirstCountableTopology E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

omit [T2Space E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
private theorem metrizableSpace_quotient_of_isClosed {S : Submodule ℝ E}
    (hS : IsClosed (S : Set E)) : TopologicalSpace.MetrizableSpace (E ⧸ S) := by
  let : IsClosed (S : Set E) := hS
  let : UniformSpace (E ⧸ S) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ S)
  let : IsUniformAddGroup (E ⧸ S) := isUniformAddGroup_of_addCommGroup
  let : FirstCountableTopology (E ⧸ S) := QuotientAddGroup.instFirstCountableTopology S.toAddSubgroup
  let : (𝓤 (E ⧸ S)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.metrizableSpace

/-- Closed-set sections of the quotient by a complete subspace extend to
continuous sections on the entire quotient. -/
theorem exists_continuous_section_extend_mkQ_of_isComplete {S : Submodule ℝ E}
    (hS : IsComplete (S : Set E)) {A : Set (E ⧸ S)} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, S.mkQ (g a) = a.val) :
    ∃ s : C(E ⧸ S, E), Function.RightInverse s S.mkQ ∧ s.restrict A = g := by
  let : TopologicalSpace.MetrizableSpace (E ⧸ S) := metrizableSpace_quotient_of_isClosed hS.isClosed
  have hker : IsComplete (S.mkQL.ker : Set E) := S.ker_mkQ.symm ▸ hS
  exact exists_continuous_section_extend_of_isComplete_ker
    S.mkQL S.isOpenMap_mkQ S.mkQ_surjective hker hA hg

/-- A first-countable Hausdorff locally convex real space is homeomorphic to
the product of a complete subspace and its quotient, with the quotient map
as second coordinate. -/
theorem exists_homeomorph_submoduleProd_of_isComplete {S : Submodule ℝ E}
    (hS : IsComplete (S : Set E)) :
    ∃ e : E ≃ₜ (S × (E ⧸ S)), (∀ x, (e x).2 = S.mkQ x) ∧ (∀ k : S, e k = (k, 0)) ∧
      ∀ (k : S) (x : E), e (k.val + x) = (k + (e x).1, (e x).2) := by
  let : TopologicalSpace.MetrizableSpace (E ⧸ S) := metrizableSpace_quotient_of_isClosed hS.isClosed
  have heq : S.mkQL.ker = S := S.ker_mkQ
  obtain ⟨e, he, he₀, htrans⟩ :=
    exists_homeomorph_kerProd_of_isComplete_ker S.mkQL S.isOpenMap_mkQ S.mkQ_surjective (heq.symm ▸ hS)
  let kE : S.mkQL.ker ≃ₜ S := Homeomorph.setCongr (congrArg (fun R : Submodule ℝ E ↦ (R : Set E)) heq)
  refine ⟨e.trans (kE.prodCongr (Homeomorph.refl _)), he, ?_, ?_⟩
  · intro k
    let k' : S.mkQL.ker := kE.symm k
    change (kE (e k'.val).1, (e k'.val).2) = (k, 0)
    rw [he₀ k']
    exact Prod.ext (kE.apply_symm_apply k) rfl
  · intro k x
    let k' : S.mkQL.ker := kE.symm k
    change (kE (e (k'.val + x)).1, (e (k'.val + x)).2) = (k + kE (e x).1, (e x).2)
    rw [htrans]
    exact Prod.ext (Subtype.ext rfl) rfl

end CompleteSubmodule

section ClosedSubmoduleFrechet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]

/-- Closed-set sections of a Fréchet quotient by a closed subspace extend to
continuous sections on the entire quotient. -/
theorem exists_continuous_section_extend_frechet_mkQ {S : Submodule ℝ E}
    (hS : IsClosed (S : Set E)) {A : Set (E ⧸ S)} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, S.mkQ (g a) = a.val) :
    ∃ s : C(E ⧸ S, E), Function.RightInverse s S.mkQ ∧ s.restrict A = g := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : FirstCountableTopology E := hE.firstCountableTopology
  let : CompleteSpace E := hE.completeSpace
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  exact exists_continuous_section_extend_mkQ_of_isComplete hS.isComplete hA hg

/-- A real Fréchet space is homeomorphic to the product of a closed subspace
and its quotient, with the quotient map as second coordinate. -/
theorem exists_homeomorph_submoduleProd_frechet {S : Submodule ℝ E}
    (hS : IsClosed (S : Set E)) :
    ∃ e : E ≃ₜ (S × (E ⧸ S)), (∀ x, (e x).2 = S.mkQ x) ∧ (∀ k : S, e k = (k, 0)) ∧
      ∀ (k : S) (x : E), e (k.val + x) = (k + (e x).1, (e x).2) := by
  let : IsUniformAddGroup E := hE.isUniformAddGroup
  let : T2Space E := hE.t2Space
  let : FirstCountableTopology E := hE.firstCountableTopology
  let : CompleteSpace E := hE.completeSpace
  let : ContinuousSMul ℝ E := (PolynormableSpace.withSeminorms ℝ E).continuousSMul
  exact exists_homeomorph_submoduleProd_of_isComplete hS.isComplete

end ClosedSubmoduleFrechet

end UWCommons.MichaelSelections
