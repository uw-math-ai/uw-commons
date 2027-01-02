module

public import UWCommons.MichaelSelections.ClosedExhaustion

import Mathlib.Order.Zorn
import Mathlib.Topology.Coherent
import PaperLib.Topology.Separation.NormalMap

/-!
# Prescribed selections on closed covers

Let a space be covered by a locally finite family of closed subspaces. Suppose each
subspace admits selections for all lower hemicontinuous correspondences into a given
target whose fibers have a property shared by every singleton. Then every such
correspondence on the whole space admits a continuous selection extending any
continuous selection prescribed on a closed subset.

The proof extends the adjunction argument in Ernest Michael, *Some extension
theorems for continuous functions*, Pacific J. Math. **3** (1953), 789–806,
Proposition 2.4, pp. 791–792, <https://doi.org/10.2140/pjm.1953.3.789>.
Local finiteness keeps every partial union closed and makes a chain of
agreeing partial selections continuous on its union. The singleton prescription
is Example 1.3* of *Continuous Selections. I*, Annals of Mathematics **63**
(1956), 361–382, <https://doi.org/10.2307/1969615>. Theorem 3.2″ and the
compact-or-whole and separable selection criteria of §3 then yield closed sum
theorems. Grouping finitely many locally finite layers at a time gives the
corresponding statements for countably many layers when the cover determines
the topology.

A well-ordered closed cover also admits prescribed selections if each initial
union is closed and has the topology determined by its pieces. This includes
limit stages, where the prescriptions are assembled from all preceding pieces.
-/

public section

open Filter Set Topology TopologicalSpace

universe u v w

namespace UWCommons.MichaelSelections

section LocallyFinite

variable {X : Type u} {ι : Type v} {E : Type w} {K : ι → Set X}

private def coverUnion (K : ι → Set X) (J : Set ι) : Set X := ⋃ i : J, K i

private theorem subset_coverUnion {J : Set ι} {i : ι} (hi : i ∈ J) :
    K i ⊆ coverUnion K J :=
  subset_iUnion (fun j : J ↦ K j) ⟨i, hi⟩

private theorem coverUnion_insert (i : ι) (J : Set ι) :
    coverUnion K (insert i J) = coverUnion K J ∪ K i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    rcases mem_insert_iff.mp j.property with hj | hj
    · exact Or.inr (hj ▸ hxj)
    · exact Or.inl (subset_coverUnion hj hxj)
  · rintro (hx | hx)
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact subset_coverUnion (mem_insert_of_mem _ j.property) hxj
    · exact subset_coverUnion (mem_insert _ _) hx

private theorem coverUnion_mono {J L : Set ι} (h : J ⊆ L) :
    coverUnion K J ⊆ coverUnion K L :=
  iUnion_subset fun i ↦ subset_coverUnion (h i.property)

variable [TopologicalSpace X] [TopologicalSpace E]

private structure ClosedCoverSelection (K : ι → Set X) (F : X → Set E) where
  indices : Set ι
  value : X → E
  continuousOn : ContinuousOn value (coverUnion K indices)
  mem_fiber : ∀ x ∈ coverUnion K indices, value x ∈ F x

private def ClosedCoverSelection.Extends {F : X → Set E}
    (f g : ClosedCoverSelection K F) : Prop :=
  f.indices ⊆ g.indices ∧ EqOn f.value g.value (coverUnion K f.indices)

private theorem ClosedCoverSelection.Extends.trans {F : X → Set E}
    {f g h : ClosedCoverSelection K F} (hfg : f.Extends g) (hgh : g.Extends h) :
    f.Extends h :=
  ⟨hfg.1.trans hgh.1, fun _ hx ↦ (hfg.2 hx).trans (hgh.2 (coverUnion_mono hfg.1 hx))⟩

private theorem ClosedCoverSelection.chain_upperBound {F : X → Set E}
    (fallback : X → E) {chain : Set (ClosedCoverSelection K F)}
    (hchain : IsChain ClosedCoverSelection.Extends chain)
    (hglue : ∀ v : X → E, (∀ i ∈ ⋃ f : chain, f.val.indices, ContinuousOn v (K i)) →
      ContinuousOn v (coverUnion K (⋃ f : chain, f.val.indices))) :
    ∃ g : ClosedCoverSelection K F,
      g.indices = ⋃ f : chain, f.val.indices ∧ ∀ f ∈ chain, f.Extends g := by
  classical
  let J : Set ι := ⋃ f : chain, f.val.indices
  have hpoint (x : X) (hx : x ∈ coverUnion K J) :
      ∃ f : chain, x ∈ coverUnion K f.val.indices := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨f, hif⟩ := mem_iUnion.mp i.property
    exact ⟨f, subset_coverUnion hif hxi⟩
  let g (x : X) : E :=
    if hx : x ∈ coverUnion K J then (hpoint x hx).choose.val.value x else fallback x
  have hsub (f : ClosedCoverSelection K F) (hf : f ∈ chain) : f.indices ⊆ J :=
    subset_iUnion (fun f : chain ↦ f.val.indices) ⟨f, hf⟩
  have heq (f : ClosedCoverSelection K F) (hf : f ∈ chain) :
      EqOn g f.value (coverUnion K f.indices) := by
    intro x hx
    have hxJ := coverUnion_mono (hsub f hf) hx
    dsimp only [g]
    rw [dite_eq_left hxJ]
    let s := (hpoint x hxJ).choose
    have hxs : x ∈ coverUnion K s.val.indices := (hpoint x hxJ).choose_spec
    rcases eq_or_ne s.val f with h | h
    · exact congrArg (fun u : ClosedCoverSelection K F ↦ u.value x) h
    · rcases hchain s.property hf h with hs | hs
      · exact hs.2 hxs
      · exact (hs.2 hx).symm
  refine ⟨⟨J, g, ?_, ?_⟩, rfl, fun f hf ↦ ⟨hsub f hf, (heq f hf).symm⟩⟩
  · apply hglue
    intro i hi
    obtain ⟨f, hif⟩ := mem_iUnion.mp hi
    exact (f.val.continuousOn.mono (subset_coverUnion hif)).congr
      ((heq f.val f.property).mono (subset_coverUnion hif))
  · intro x hx
    obtain ⟨f, hxf⟩ := hpoint x hx
    exact (heq f.val f.property hxf).symm ▸ f.val.mem_fiber x hxf

private theorem exists_selection_of_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ) {allowed : Set ι → Prop}
    (hUnion : ∀ S : Set (Set ι), (∀ J ∈ S, allowed J) → allowed (⋃₀ S))
    (hclosed : ∀ J, allowed J → IsClosed (coverUnion K J))
    (hglue : ∀ J, allowed J → ∀ v : X → E, (∀ i ∈ J, ContinuousOn v (K i)) →
      ContinuousOn v (coverUnion K J))
    (hnext : ∀ J, allowed J → J ≠ univ → ∃ i ∉ J, allowed (insert i J))
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ i (G : K i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  classical
  have hne (x : X) : (F x).Nonempty := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
    obtain ⟨f, hf⟩ := select i (F ∘ Subtype.val) (hF.comp continuous_subtype_val)
      (fun y ↦ hPF y.val)
    exact ⟨f ⟨x, hi⟩, hf ⟨x, hi⟩⟩
  let fallback (x : X) := (hne x).some
  let Partial := {f : ClosedCoverSelection K F // allowed f.indices}
  let r (f g : Partial) := f.val.Extends g.val
  have hbounded (chain : Set Partial) (hchain : IsChain r chain) :
      ∃ g : Partial, ∀ f ∈ chain, r f g := by
    let S := Subtype.val '' chain
    have hS : IsChain ClosedCoverSelection.Extends S := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
      exact hchain hf hg (fun h ↦ hne (congrArg Subtype.val h))
    have hallowed : allowed (⋃ f : S, f.val.indices) := by
      rw [← sUnion_range]
      refine hUnion _ ?_
      rintro _ ⟨⟨_, f, hf, rfl⟩, rfl⟩
      exact f.property
    obtain ⟨g, hg, hgbound⟩ := ClosedCoverSelection.chain_upperBound fallback hS
      (hglue _ hallowed)
    exact ⟨⟨g, hg.symm ▸ hallowed⟩, fun f hf ↦ hgbound f.val ⟨f, hf, rfl⟩⟩
  obtain ⟨f, hfmax⟩ := exists_maximal_of_chains_bounded (r := r) hbounded
    (fun hfg hgh ↦ ClosedCoverSelection.Extends.trans hfg hgh)
  have hfull : f.val.indices = univ := by
    by_contra hproper
    obtain ⟨i, hi, hJallowed⟩ := hnext _ f.property hproper
    let B : Set (K i) := Subtype.val ⁻¹' coverUnion K f.val.indices
    let g : C(B, E) := ⟨fun x ↦ f.val.value x.val.val, f.val.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.property)⟩
    have hC := hclosed _ f.property
    obtain ⟨s, hsmem, hs⟩ := exists_selection_extend_of_value_property (P := fun _ ↦ P)
      (fun _ ↦ hsingle) (select i) (hF.comp continuous_subtype_val) (fun x ↦ hPF x.val)
      (hC.preimage continuous_subtype_val) (g := g)
      (fun x ↦ f.val.mem_fiber x.val.val x.property)
    let J := insert i f.val.indices
    have hJ : coverUnion K J = coverUnion K f.val.indices ∪ K i := coverUnion_insert i _
    let t (x : X) : E :=
      if hx : x ∈ K i then s ⟨x, hx⟩ else f.val.value x
    have htK_apply (x : K i) : t x = s x := by simp [t, x.property]
    have htK_cont : ContinuousOn t (K i) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (s.continuous.congr fun x ↦ (htK_apply x).symm)
    have htf : EqOn t f.val.value (coverUnion K f.val.indices) := by
      intro x hx
      by_cases hxi : x ∈ K i
      · exact (htK_apply ⟨x, hxi⟩).trans (DFunLike.congr_fun hs (⟨⟨x, hxi⟩, hx⟩ : B))
      · exact dite_eq_right hxi
    have ht : ContinuousOn t (coverUnion K J) := by
      rw [hJ]
      exact (f.val.continuousOn.congr htf).union_of_isClosed htK_cont hC (hK i)
    let q : Partial := ⟨⟨J, t, ht, fun x hx ↦ by
      rw [hJ] at hx
      rcases hx with hx | hx
      · exact (htf hx).symm ▸ f.val.mem_fiber x hx
      · exact (htK_apply ⟨x, hx⟩).symm ▸ hsmem ⟨x, hx⟩⟩, hJallowed⟩
    exact hi ((hfmax q ⟨subset_insert i _, htf.symm⟩).1 (mem_insert i _))
  have hfdom : coverUnion K f.val.indices = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
    exact subset_coverUnion (hfull ▸ mem_univ i) hi
  exact ⟨⟨f.val.value, continuousOn_univ.mp (hfdom ▸ f.val.continuousOn)⟩,
    fun x ↦ f.val.mem_fiber x (hfdom ▸ mem_univ x)⟩

/-- Selection on each member of a locally finite closed cover implies selection
on the whole space. The allowed class of fibers must contain every singleton. -/
theorem exists_selection_of_locallyFinite_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hfin : LocallyFinite K) (hcover : ⋃ i, K i = univ)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ i (G : K i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  refine exists_selection_of_closed_cover hK hcover (allowed := fun _ ↦ True)
    (fun _ _ ↦ trivial) ?_ ?_ ?_ hsingle select hF hPF
  · intro J _
    exact (hfin.comp_injective Subtype.val_injective).isClosed_iUnion (fun i : J ↦ hK i)
  · intro J _ v h
    exact (hfin.comp_injective Subtype.val_injective).continuousOn_iUnion (fun i : J ↦ hK i)
      (fun i ↦ h i.val i.property)
  · intro J _ hJ
    obtain ⟨i, hi⟩ := nonempty_compl.mpr hJ
    exact ⟨i, hi, trivial⟩

/-- Selection on each member of a locally finite closed cover gives selection
with any compatible prescription on a closed subset of the whole space. -/
theorem exists_selection_extend_of_locallyFinite_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hfin : LocallyFinite K) (hcover : ⋃ i, K i = univ)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ i (G : K i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property (P := fun _ ↦ P) (fun _ ↦ hsingle)
    (fun _ ↦ exists_selection_of_locallyFinite_closed_cover hK hfin hcover hsingle select)
    hF hPF hA hg

end LocallyFinite

section WellOrdered

variable {X : Type u} {ι : Type v} {E : Type w} [TopologicalSpace X] [LinearOrder ι]
  [WellFoundedLT ι]
  [TopologicalSpace E] {K : ι → Set X}

/-- Transfinite closed-set selection, extending the adjunction argument in
Michael (1953), Proposition 2.4, pp. 791–792. Every initial union is closed
and its topology is determined by its constituent pieces. If each covering
piece admits selections for the given fiber class, so does the whole space.
The class must contain every singleton. -/
theorem exists_selection_of_wellOrdered_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hweak : ∀ J : Set ι, IsLowerSet J → ∀ B : Set X, B ⊆ ⋃ i : J, K i →
      (∀ i ∈ J, IsClosed ((Subtype.val : K i → X) ⁻¹' B)) → IsClosed B)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ i (G : K i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  refine exists_selection_of_closed_cover hK hcover (allowed := IsLowerSet)
    ?_ ?_ ?_ ?_ hsingle select hF hPF
  · intro S hS a b hab hb
    obtain ⟨J, hJS, hbJ⟩ := mem_sUnion.mp hb
    exact mem_sUnion.mpr ⟨J, hJS, hS J hJS hab hbJ⟩
  · intro J hJ
    apply hweak J hJ _ Subset.rfl
    intro i hi
    have hfull : (Subtype.val : K i → X) ⁻¹' coverUnion K J = univ :=
      eq_univ_of_forall fun x ↦ subset_coverUnion hi x.property
    change IsClosed ((Subtype.val : K i → X) ⁻¹' coverUnion K J)
    rw [hfull]
    exact isClosed_univ
  · intro J hJ v hv
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro D hD
    let B := coverUnion K J ∩ v ⁻¹' D
    have hB : IsClosed B := by
      refine hweak J hJ B inter_subset_left fun i hi ↦ ?_
      have heq : (Subtype.val : K i → X) ⁻¹' B = (K i).domRestrict v ⁻¹' D := by
        ext x
        exact ⟨And.right, fun hx ↦ ⟨subset_coverUnion hi x.property, hx⟩⟩
      rw [heq]
      exact hD.preimage (hv i hi).domRestrict
    have heq : (coverUnion K J).domRestrict v ⁻¹' D =
        (Subtype.val : coverUnion K J → X) ⁻¹' B := by
      ext x
      exact ⟨fun hx ↦ ⟨x.property, hx⟩, And.right⟩
    rw [heq]
    exact hB.preimage continuous_subtype_val
  · intro J hJ hproper
    have hne : Jᶜ.Nonempty := nonempty_compl.mpr hproper
    let i := wellFounded_lt.min Jᶜ hne
    refine ⟨i, wellFounded_lt.min_mem Jᶜ hne, ?_⟩
    intro a b hab hb
    rcases mem_insert_iff.mp hb with rfl | hb
    · rcases eq_or_lt_of_le hab with rfl | hai
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (not_not.mp fun ha ↦ wellFounded_lt.not_lt_min Jᶜ ha hai)
    · exact mem_insert_of_mem _ (hJ hab hb)

/-- For a well-ordered closed cover with coherent initial unions, selections
on the pieces suffice for extension of any compatible prescription on a
closed subset of the whole space. -/
theorem exists_selection_extend_of_wellOrdered_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hweak : ∀ J : Set ι, IsLowerSet J → ∀ B : Set X, B ⊆ ⋃ i : J, K i →
      (∀ i ∈ J, IsClosed ((Subtype.val : K i → X) ⁻¹' B)) → IsClosed B)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ i (G : K i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property (P := fun _ ↦ P) (fun _ ↦ hsingle)
    (fun _ ↦ exists_selection_of_wellOrdered_closed_cover hK hcover hweak hsingle select)
    hF hPF hA hg

/-- Michael's Theorem 3.2″ gives a paracompactness test for a well-ordered
closed cover whose initial unions are closed and have the topology determined
by their pieces. -/
theorem paracompactHausdorff_iff_wellOrdered_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hweak : ∀ J : Set ι, IsLowerSet J → ∀ B : Set X, B ⊆ ⋃ i : J, K i →
      (∀ i ∈ J, IsClosed ((Subtype.val : K i → X) ⁻¹' B)) → IsClosed B) :
    (T2Space X ∧ ParacompactSpace X) ↔ ∀ i, T2Space (K i) ∧ ParacompactSpace (K i) := by
  constructor
  · rintro ⟨hHausdorff, hparacompact⟩ i
    exact ⟨inferInstance, (hK i).isClosedEmbedding_subtypeVal.paracompactSpace⟩
  · intro hpieces
    have : T1Space X := ⟨fun x ↦ hweak univ (fun _ _ h _ ↦ mem_univ _) {x}
      (fun y _ ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ y)
        exact subset_coverUnion (mem_univ i) hi) (fun i _ ↦ by
        let : T2Space (K i) := (hpieces i).1
        exact (subsingleton_singleton.preimage Subtype.val_injective).isClosed)⟩
    apply paracompactHausdorff_iff_hasClosedConvexSelections.{u, u}.mpr
    intro V _ _ _ F hF hne hclosed hconv
    refine exists_selection_of_wellOrdered_closed_cover hK hcover hweak
      (P := fun B : Set V ↦ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B)
      (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ hF
      (fun x ↦ ⟨hne x, hclosed x, hconv x⟩)
    intro i G hG hvalues
    exact paracompactHausdorff_iff_hasClosedConvexSelections.mp (hpieces i) V G hG
      (fun x ↦ (hvalues x).1) (fun x ↦ (hvalues x).2.1) (fun x ↦ (hvalues x).2.2)

/-- The compact-or-whole selection characterization in §3 also transfers
collectionwise normality between the pieces of a well-ordered closed cover
and their union when every initial union is closed with the topology
determined by its pieces. -/
theorem collectionwiseNormal_iff_wellOrdered_closed_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hweak : ∀ J : Set ι, IsLowerSet J → ∀ B : Set X, B ⊆ ⋃ i : J, K i →
      (∀ i ∈ J, IsClosed ((Subtype.val : K i → X) ⁻¹' B)) → IsClosed B) :
    CollectionwiseNormalSpace X ↔ ∀ i, CollectionwiseNormalSpace (K i) := by
  constructor
  · intro h i
    exact (hK i).isClosedEmbedding_subtypeVal.collectionwiseNormalSpace
  · intro hpieces
    apply collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mpr
    intro V _ _ _ F hF hne hconv hvalues
    refine exists_selection_of_wellOrdered_closed_cover hK hcover hweak
      (P := fun B ↦ B.Nonempty ∧ Convex ℝ B ∧ (IsCompact B ∨ B = univ))
      (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩)
      ?_ hF (fun x ↦ ⟨hne x, hconv x, hvalues x⟩)
    intro i G hG hGvalues
    exact collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mp (hpieces i) V G hG
      (fun x ↦ (hGvalues x).1) (fun x ↦ (hGvalues x).2.1) (fun x ↦ (hGvalues x).2.2)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- For a closed cover determining the topology, finite control of intersections
with a partial union makes that union closed and gives it the topology
determined by the initial pieces. Other pieces may intersect the union in
infinitely many of its constituent sets, provided finitely many suffice to
cover that intersection. -/
theorem isClosed_of_closed_cover_of_finite_intersection_cover
    (hK : ∀ i, IsClosed (K i)) (hcoherent : IsCoherentWith (range K))
    {J : Set ι} (htrace : ∀ j ∉ J, ∃ S : Finset ι, (↑S : Set ι) ⊆ J ∧
      K j ∩ (⋃ i : J, K i) ⊆ ⋃ i ∈ S, K i)
    {B : Set X} (hB : B ⊆ ⋃ i : J, K i)
    (hclosed : ∀ i ∈ J, IsClosed ((Subtype.val : K i → X) ⁻¹' B)) : IsClosed B := by
  apply hcoherent.isClosed_iff.mpr
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ J
  · exact hclosed j hj
  obtain ⟨S, hSJ, hSj⟩ := htrace j hj
  have heq : (Subtype.val : K j → X) ⁻¹' B =
      (Subtype.val : K j → X) ⁻¹' (⋃ i ∈ S, K i ∩ B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hSj ⟨x.property, hB hx⟩)
      exact mem_iUnion₂.mpr ⟨i, hi, hxi, hx⟩
    · intro hx
      obtain ⟨i, hi, _, hxB⟩ := mem_iUnion₂.mp hx
      exact hxB
  rw [heq]
  refine (S.finite_toSet.isClosed_biUnion fun i hi ↦ ?_).preimage continuous_subtype_val
  have hclosedI : IsClosed (Subtype.val '' ((Subtype.val : K i → X) ⁻¹' B)) :=
    (hK i).isClosedEmbedding_subtypeVal.isClosedMap _ (hclosed i (hSJ hi))
  rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm] at hclosedI

/-- A Hausdorff paracompactness criterion for a well-ordered closed cover whose
pieces determine the topology. Each piece outside an initial union must
meet that union in a subset of finitely many earlier pieces of the union. -/
theorem paracompactHausdorff_iff_wellOrdered_closed_cover_of_finite_intersection_cover
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hcoherent : IsCoherentWith (range K))
    (htrace : ∀ J : Set ι, IsLowerSet J → ∀ j ∉ J,
      ∃ S : Finset ι, (↑S : Set ι) ⊆ J ∧ K j ∩ (⋃ i : J, K i) ⊆ ⋃ i ∈ S, K i) :
    (T2Space X ∧ ParacompactSpace X) ↔ ∀ i, T2Space (K i) ∧ ParacompactSpace (K i) :=
  paracompactHausdorff_iff_wellOrdered_closed_cover hK hcover fun J hJ _ hB hclosed ↦
    isClosed_of_closed_cover_of_finite_intersection_cover hK hcoherent (htrace J hJ) hB hclosed

end WellOrdered

/-- The countable ordinals have a coherent increasing cover by compact
initial intervals. An initial union at the first infinite ordinal is not
closed, and the closed convex selection property of Theorem 3.2″ fails
on the whole space. -/
theorem firstUncountableOrdinal_compact_initialSegments :
    (∀ a : FirstUncountableOrdinal, IsCompact (Iic a)) ∧
      Monotone (Iic : FirstUncountableOrdinal → Set FirstUncountableOrdinal) ∧
      (⋃ a : FirstUncountableOrdinal, Iic a) = univ ∧
      IsCoherentWith (range (Iic : FirstUncountableOrdinal → Set FirstUncountableOrdinal)) ∧
      (∃ J : Set FirstUncountableOrdinal, IsLowerSet J ∧ ¬ IsClosed (⋃ i : J, Iic i.val)) ∧
      ¬ HasClosedConvexSelections.{1, 1} FirstUncountableOrdinal := by
  refine ⟨?_, fun _ _ hab ↦ Iic_subset_Iic.mpr hab,
    iUnion_eq_univ_iff.mpr (fun a ↦ ⟨a, self_mem_Iic⟩), ?_, ?_, ?_⟩
  · intro a
    have hK : IsCompact (Icc (0 : Ordinal.{0}) a.val) := isCompact_Icc
    have hsub : Icc (0 : Ordinal.{0}) a.val ⊆
        range (Subtype.val : FirstUncountableOrdinal → Ordinal) := by
      rw [Subtype.range_coe]
      exact fun _ hx ↦ hx.2.trans_lt a.property
    convert IsInducing.subtypeVal.isCompact_preimage' hK hsub using 1
    ext x
    exact ⟨fun hx ↦ ⟨zero_le, hx⟩, And.right⟩
  · apply IsCoherentWith.of_nhds
    intro a
    have ha := (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt a.property
    let b : FirstUncountableOrdinal := ⟨Order.succ a.val, ha⟩
    have hab : a < b := Order.lt_succ a.val
    exact ⟨Iic b, mem_range_self b,
      mem_of_superset (isOpen_Iio.mem_nhds hab) Iio_subset_Iic_self⟩
  · let κ : FirstUncountableOrdinal := ⟨Ordinal.omega0, by
      rw [Cardinal.ord_aleph]
      exact Ordinal.omega0_lt_omega_one⟩
    refine ⟨Iio κ, IsLowerSet.Iio κ, ?_⟩
    have heq : (⋃ i : Iio κ, Iic i.val) = Iio κ := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hai⟩ := mem_iUnion.mp ha
        exact (show a ≤ i.val from hai).trans_lt (show i.val < κ from i.property)
      · intro ha
        exact mem_iUnion.mpr ⟨⟨a, ha⟩, self_mem_Iic⟩
    rw [heq]
    have hlub : IsLUB (Iio κ) κ := by
      refine ⟨fun _ hx ↦ le_of_lt hx, fun b hb ↦ le_of_not_gt fun hbκ ↦ ?_⟩
      have hsucc := Ordinal.isSuccLimit_omega0.succ_lt (show b.val < Ordinal.omega0 from hbκ)
      let c : FirstUncountableOrdinal := ⟨Order.succ b.val, hsucc.trans κ.property⟩
      exact (Order.lt_succ b.val).not_ge (hb (show c ∈ Iio κ from hsucc))
    have hne : (Iio κ).Nonempty := by
      have hpos : (0 : Ordinal.{0}) < Ordinal.omega0 := Ordinal.omega0_pos
      exact ⟨⟨0, hpos.trans κ.property⟩, hpos⟩
    exact fun hclosed ↦ (lt_irrefl κ) (hclosed.closure_subset (hlub.mem_closure hne))
  · exact selection_properties_firstUncountableOrdinal.{1}.2.2

section CountablyManyLayers

variable {X : Type u} [TopologicalSpace X] {ι : ℕ → Type w} {K : ∀ n, ι n → Set X}

private theorem locallyFinite_finiteSigma {J : Type*} [Finite J] {I : J → Type*}
    {D : ∀ j, I j → Set X} (hD : ∀ j, LocallyFinite (D j)) :
    LocallyFinite (fun i : Σ j, I j ↦ D i.1 i.2) := by
  rw [locallyFinite_iff_smallSets]
  intro x
  have h : ∀ᶠ U in (𝓝 x).smallSets, ∀ j, {i | (D j i ∩ U).Nonempty}.Finite :=
    Filter.eventually_all.mpr fun j ↦ (hD j).eventually_smallSets x
  filter_upwards [h] with U hU
  exact ((finite_univ (α := J)).sigma (fun j _ ↦ hU j)).subset
    fun i hi ↦ ⟨mem_univ i.1, hi⟩

private def initialClosedUnion (K : ∀ n, ι n → Set X) (m : ℕ) : Set X :=
  ⋃ i : Σ n : Iic m, ι n.val, K i.1.val i.2

omit [TopologicalSpace X] in
private theorem subset_initialClosedUnion {n m : ℕ} (hn : n ≤ m) (i : ι n) :
    K n i ⊆ initialClosedUnion K m :=
  subset_iUnion (fun j : Σ k : Iic m, ι k.val ↦ K j.1.val j.2) ⟨⟨n, hn⟩, i⟩

private def initialClosedUnionPieceHomeomorph {n m : ℕ} (hn : n ≤ m) (i : ι n) :
    K n i ≃ₜ ((Subtype.val : initialClosedUnion K m → X) ⁻¹' K n i : Set (initialClosedUnion K m))
    where
  toFun x := ⟨⟨x.val, subset_initialClosedUnion hn i x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable (hK : ∀ n i, IsClosed (K n i)) (hfin : ∀ n, LocallyFinite (K n))
  (hcover : (⋃ n, ⋃ i, K n i) = univ)
  (hcoherent : IsCoherentWith (range (fun i : Σ n, ι n ↦ K i.1 i.2)))

include hK hfin hcover hcoherent

/-- Michael's closed-set selection argument for countably many locally finite
layers of closed pieces. The topology is determined by the pieces of the cover.
All fibers belong to a fixed class containing the singletons. -/
theorem exists_selection_of_sigmaLocallyFinite_closed_cover {E : Type*} [TopologicalSpace E]
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ n i (G : K n i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K n i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  have hloc (m : ℕ) : LocallyFinite (fun i : Σ n : Iic m, ι n.val ↦ K i.1.val i.2) :=
    locallyFinite_finiteSigma fun (j : Iic m) ↦ hfin j.val
  refine exists_selection_of_closedExhaustion (K := initialClosedUnion K)
    (fun m ↦ (hloc m).isClosed_iUnion fun i ↦ hK i.1.val i.2) ?_ ?_ ?_ hsingle ?_ hF hPF
  · intro n m hnm
    exact iUnion_subset fun i ↦ subset_initialClosedUnion (i.1.property.trans hnm) i.2
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp (hcover ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, subset_initialClosedUnion le_rfl i hi⟩
  · intro S hS
    apply hcoherent.isClosed_iff.mpr
    rintro _ ⟨⟨n, i⟩, rfl⟩
    let j : K n i → initialClosedUnion K n :=
      fun x ↦ ⟨x.val, subset_initialClosedUnion le_rfl i x.property⟩
    exact (hS n).preimage (show Continuous j from continuous_subtype_val.subtype_mk _)
  · intro m G hG hPG
    let D (i : Σ n : Iic m, ι n.val) : Set (initialClosedUnion K m) :=
      Subtype.val ⁻¹' K i.1.val i.2
    have hDcover : ⋃ i, D i = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
      exact mem_iUnion.mpr ⟨i, hi⟩
    refine exists_selection_of_locallyFinite_closed_cover (K := D)
      (fun i ↦ (hK i.1.val i.2).preimage continuous_subtype_val)
      ((hloc m).preimage_continuous continuous_subtype_val) hDcover hsingle ?_ hG hPG
    intro i H hH hPH
    let e : K i.1.val i.2 ≃ₜ D i := initialClosedUnionPieceHomeomorph i.1.property i.2
    obtain ⟨f, hf⟩ := select i.1.val i.2 (H ∘ e) (hH.comp e.continuous) (fun x ↦ hPH (e x))
    exact ⟨f.comp ⟨e.symm, e.symm.continuous⟩, fun x ↦ by simpa using hf (e.symm x)⟩

/-- A prescribed selection on any closed subset extends over a space with a
topology determined by a countably layered, locally finite closed cover,
whenever each covering piece has the required selection property. -/
theorem exists_selection_extend_of_sigmaLocallyFinite_closed_cover {E : Type*} [TopologicalSpace E]
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ n i (G : K n i → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K n i, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property (P := fun _ ↦ P) (fun _ ↦ hsingle)
    (fun _ ↦ exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
      hsingle select) hF hPF hA hg

/-- Paracompact Hausdorffness is equivalent to its restriction to every piece
of a countably layered locally finite closed cover that determines the topology.
As in Michael's adjunction argument, both implications of Theorem 3.2″ enter
the gluing direction. -/
theorem paracompactHausdorff_iff_sigmaLocallyFinite_closed_cover :
    (T2Space X ∧ ParacompactSpace X) ↔ ∀ n i, T2Space (K n i) ∧ ParacompactSpace (K n i) := by
  constructor
  · rintro ⟨hT, hP⟩ n i
    exact ⟨inferInstance, (hK n i).isClosedEmbedding_subtypeVal.paracompactSpace⟩
  · intro hpieces
    have : T1Space X := ⟨fun x ↦ hcoherent.isClosed_iff.mpr (by
      rintro _ ⟨⟨n, i⟩, rfl⟩
      have : T2Space (K n i) := (hpieces n i).1
      exact (subsingleton_singleton.preimage Subtype.val_injective).isClosed)⟩
    apply paracompactHausdorff_iff_hasClosedConvexSelections.{u, u}.mpr
    intro E _ _ _ F hF hne hclosed hconv
    refine exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
      (P := fun S : Set E ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
      (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ hF
      (fun x ↦ ⟨hne x, hclosed x, hconv x⟩)
    intro n i G hG hPG
    exact (paracompactHausdorff_iff_hasClosedConvexSelections.mp (hpieces n i))
      E G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1) (fun x ↦ (hPG x).2.2)

/-- The compact-or-whole Banach selection test gives the closed sum theorem
for collectionwise normality, including the converse by closed heredity. -/
theorem collectionwiseNormal_iff_sigmaLocallyFinite_closed_cover :
    CollectionwiseNormalSpace X ↔ ∀ n i, CollectionwiseNormalSpace (K n i) := by
  constructor
  · intro h n i
    exact (hK n i).isClosedEmbedding_subtypeVal.collectionwiseNormalSpace
  · intro hpieces
    apply collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mpr
    intro E _ _ _ F hF hne hconv hcomp
    refine exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
      (P := fun S ↦ S.Nonempty ∧ Convex ℝ S ∧ (IsCompact S ∨ S = univ))
      (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩) ?_ hF
      (fun x ↦ ⟨hne x, hconv x, hcomp x⟩)
    intro n i G hG hPG
    exact (collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mp (hpieces n i))
      E G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1) (fun x ↦ (hPG x).2.2)

/-- The closed interval selection test gives the simultaneous closed sum
theorem for normality and countable paracompactness. -/
theorem countablyParacompactNormal_iff_sigmaLocallyFinite_closed_cover :
    (NormalSpace X ∧ CountablyParacompactSpace X) ↔
      ∀ n i, NormalSpace (K n i) ∧ CountablyParacompactSpace (K n i) := by
  constructor
  · rintro ⟨hN, hP⟩ n i
    exact ⟨(hK n i).isClosedEmbedding_subtypeVal.normalSpace,
      (hK n i).isClosedEmbedding_subtypeVal.countablyParacompactSpace⟩
  · intro hpieces
    apply countablyParacompactNormal_iff_hasClosedRealSelections.mpr
    intro F hF hne hclosed hconv
    refine exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
      (P := fun S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
      (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ hF
      (fun x ↦ ⟨hne x, hclosed x, hconv x⟩)
    intro n i G hG hPG
    exact (countablyParacompactNormal_iff_hasClosedRealSelections.mp (hpieces n i))
      G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1) (fun x ↦ (hPG x).2.2)

/-- For a countably layered locally finite closed cover determining the
topology, the separable-fiber selection test transfers normality and locally
finite refinability of point-countable open covers to the union. -/
theorem normalSpace_and_pointCountableCoverRefinements_of_sigmaLocallyFinite_closed_cover
    (hpieces : ∀ n i, NormalSpace (K n i) ∧
      HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} (K n i)) :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X := by
  apply normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mpr
  intro E _ _ _ F hF hne hc hv hsep
  refine exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
    (P := fun S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ IsSeparable S)
    (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y,
      (finite_singleton y).isSeparable⟩) ?_ hF (fun x ↦ ⟨hne x, hc x, hv x, hsep x⟩)
  intro n i G hG hPG
  exact (normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mp
    (hpieces n i)) E G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1)
    (fun x ↦ (hPG x).2.2.1) (fun x ↦ (hPG x).2.2.2)

open PaperLib.TopologicalSpace in
/-- Perfect normality is equivalent to perfect normality of each piece of
a countably layered locally finite closed cover determining the topology.
Normality follows by the compact convex selection test. Each open set is
then assembled as a countable union of the closed sets in the pieces. -/
theorem perfectlyNormal_iff_sigmaLocallyFinite_closed_cover :
    PerfectlyNormalSpace X ↔ ∀ n i, PerfectlyNormalSpace (K n i) := by
  constructor
  · intro h n i
    exact Topology.IsInducing.subtypeVal.perfectlyNormalSpace
  · intro hpieces
    apply perfectlyNormalSpace_iff_normalSpace_and_forall_isOpen_isFσ.mpr
    refine ⟨?_, fun U hU ↦ ?_⟩
    · apply normalSpace_iff_hasSeparableCompactConvexSelections.mpr
      intro E _ _ _ _ F hF hne hv hcomp
      refine exists_selection_of_sigmaLocallyFinite_closed_cover hK hfin hcover hcoherent
        (P := fun S : Set E ↦ S.Nonempty ∧ Convex ℝ S ∧ IsCompact S)
        (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, isCompact_singleton⟩) ?_ hF
        (fun x ↦ ⟨hne x, hv x, hcomp x⟩)
      intro n i G hG hPG
      exact (normalSpace_iff_hasSeparableCompactConvexSelections.mp (hpieces n i).toNormalSpace)
        E G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1) (fun x ↦ (hPG x).2.2)
    · have hpieceFsigma (n : ℕ) (i : ι n) :
          IsFσ ((Subtype.val : K n i → X) ⁻¹' U) :=
        (perfectlyNormalSpace_iff_normalSpace_and_forall_isOpen_isFσ.mp (hpieces n i)).2 _
          (hU.preimage continuous_subtype_val)
      choose V hVc hV using fun n i ↦ isFσ_iff_eq_iUnion_nat.mp (hpieceFsigma n i)
      let W (n m : ℕ) := ⋃ i : ι n, Subtype.val '' V n i m
      have hW (n m : ℕ) : IsClosed (W n m) := by
        refine ((hfin n).subset (g := fun i ↦ Subtype.val '' V n i m)
          (fun i ↦ ?_)).isClosed_iUnion fun i ↦ (hK n i).isClosedMap_subtype_val _ (hVc n i m)
        rintro _ ⟨x, _, rfl⟩
        exact x.property
      have hUeq : U = ⋃ p : ℕ × ℕ, W p.1 p.2 := by
        ext x
        constructor
        · intro hx
          obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp (hcover ▸ mem_univ x)
          have hxV : (⟨x, hi⟩ : K n i) ∈ ⋃ m, V n i m := hV n i ▸ hx
          obtain ⟨m, hm⟩ := mem_iUnion.mp hxV
          exact mem_iUnion.mpr ⟨(n, m), mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hm, rfl⟩⟩⟩
        · intro hx
          obtain ⟨⟨n, m⟩, hnm⟩ := mem_iUnion.mp hx
          obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hnm
          change y ∈ (Subtype.val : K n i → X) ⁻¹' U
          exact (hV n i).symm ▸ mem_iUnion_of_mem m hy
      rw [hUeq]
      exact IsFσ.iUnion_of_isClosed fun p : ℕ × ℕ ↦ hW p.1 p.2

end CountablyManyLayers

/-- The requirement that the closed pieces determine the topology cannot be
dropped. In the cofinite topology on the natural numbers, the finite initial
segments are closed, discrete, and exhaust the space. A correspondence with
nonempty compact convex values in the unit interval can have a selection on
every segment and still have no continuous selection on the space. -/
theorem exists_closedExhaustion_compactConvexSelections_not_gluable :
    ∃ K : ℕ → Set (CofiniteTopology ℕ),
      (∀ n, IsClosed (K n) ∧ Finite (K n) ∧ DiscreteTopology (K n)) ∧
      Monotone K ∧ (⋃ n, K n) = univ ∧
      ∃ F : CofiniteTopology ℕ → Set ℝ,
        LowerHemicontinuous F ∧
        (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x) ∧ F x ⊆ Icc 0 1) ∧
        (∀ n, ∃ f : C(K n, ℝ), ∀ x : K n, f x ∈ F x.val) ∧
        ¬ (∃ f : C(CofiniteTopology ℕ, ℝ), ∀ x, f x ∈ F x) := by
  classical
  let e := CofiniteTopology.of (X := ℕ)
  let K (n : ℕ) := e '' Iic n
  have hKfin (n : ℕ) : (K n).Finite := (finite_Iic n).image e
  have : T1Space (CofiniteTopology ℕ) :=
    ⟨fun x ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton x))⟩
  have hKdisc (n : ℕ) : DiscreteTopology (K n) := by
    have : Finite (K n) := (hKfin n).to_subtype
    infer_instance
  have hKcover : ⋃ n, K n = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨e.symm x, e.symm x, mem_Iic.mpr le_rfl, e.apply_symm_apply x⟩
  refine ⟨K, fun n ↦ ⟨CofiniteTopology.isClosed_iff.mpr (Or.inr (hKfin n)),
    (hKfin n).to_subtype, hKdisc n⟩, fun _ _ h ↦ image_mono (Iic_subset_Iic.mpr h), hKcover, ?_⟩
  let A : Set (CofiniteTopology ℕ) := {e 0, e 1}
  have hAfin : A.Finite := (finite_singleton (e 1)).insert (e 0)
  have hA : IsClosed A := hAfin.isClosed
  have : Finite A := hAfin.to_subtype
  have : DiscreteTopology A := inferInstance
  let g (x : A) : ℝ := if x.val = e 0 then 0 else 1
  have hg (x : A) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x.val = e 0 <;> simp [g, hx, zero_le_one]
  let F := prescribeOn (fun _ : CofiniteTopology ℕ ↦ Icc (0 : ℝ) 1) A g
  have hF := lowerHemicontinuous_prescribeOn LowerHemicontinuous.const hA
    (continuous_of_discreteTopology : Continuous g) hg
  have hval (x : CofiniteTopology ℕ) :
      (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x) ∧ F x ⊆ Icc 0 1 := by
    by_cases hx : x ∈ A
    · have hFx : F x = {g ⟨x, hx⟩} := prescribeOn_of_mem hx
      rw [hFx]
      exact ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _, singleton_subset_iff.mpr
        (hg ⟨x, hx⟩)⟩
    · have hFx : F x = Icc (0 : ℝ) 1 := prescribeOn_of_notMem hx
      rw [hFx]
      exact ⟨nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc _ _, Subset.rfl⟩
  refine ⟨F, hF, hval, fun n ↦ ?_, ?_⟩
  · have : DiscreteTopology (K n) := hKdisc n
    choose f hf using fun x : K n ↦ (hval x.val).1
    exact ⟨⟨f, continuous_of_discreteTopology⟩, hf⟩
  · rintro ⟨f, hf⟩
    have h0 : e 0 ∈ A := mem_insert _ _
    have h1 : e 1 ∈ A := mem_insert_of_mem _ (mem_singleton _)
    have he : e 1 ≠ e 0 := fun h ↦ Nat.one_ne_zero (e.injective h)
    have hf0 : f (e 0) = 0 := by simpa [F, prescribeOn_of_mem h0, g] using hf (e 0)
    have hf1 : f (e 1) = 1 := by simpa [F, prescribeOn_of_mem h1, g, he] using hf (e 1)
    have : Infinite (CofiniteTopology ℕ) := Infinite.of_injective e e.injective
    have ht (x : CofiniteTopology ℕ) : Tendsto f cofinite (𝓝 (f x)) :=
      f.continuous.continuousAt.mono_left (CofiniteTopology.nhds_eq x ▸ le_sup_right)
    exact zero_ne_one (hf0.symm.trans ((tendsto_nhds_unique (ht (e 0)) (ht (e 1))).trans hf1))

end UWCommons.MichaelSelections
