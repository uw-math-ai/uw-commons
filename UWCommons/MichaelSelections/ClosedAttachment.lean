module

public import PaperLib.Topology.Constructions.AdjunctionSpace
public import UWCommons.MichaelSelections.ContinuousSelectionsI

import PaperLib.Topology.Separation.NormalMap

/-!
# Paracompactness of an adjunction space

Ernest Michael, *Some extension theorems for continuous functions*,
Pacific J. Math. **3** (1953), 789–806, Proposition 2.4, pp. 791–792,
<https://doi.org/10.2140/pjm.1953.3.789>, proves that if X and Y are
paracompact Hausdorff, A is a closed subset of X, and g is a continuous
map from A to Y, the adjunction space obtained by identifying each
a in A with g(a) in the disjoint sum of X and Y is paracompact Hausdorff.

Michael's proof invokes the selection characterization which became
Theorem 3.2″ of *Continuous Selections. I*,
<https://doi.org/10.2307/1969615>, and the closed-subset prescription.
First select on Y. Its pullback to A extends to a selection on X.
The agreeing selections descend to a continuous selection on the
adjunction space, so the converse of Theorem 3.2″ applies. Proposition 2.4
also uses normal Hausdorff adjunction spaces in the comparison between
extensors and retracts, crediting Hanner. The same selection argument works
for normal spaces with compact convex fibers in separable Banach targets,
using the corresponding characterization in §3.
Perfectly normal Hausdorff spaces also retain their separation property
under this attachment. Each open set in the quotient is a countable union
of closed sets. On the receiving summand use its closed embedding. On the
other summand use closed subsets disjoint from the attachment, obtained
from the complement of the closed Gδ attaching set.

Proposition 2.4 states that, for a metrizable target, the absolute retract
and absolute extensor properties are equivalent on metrizable, paracompact
Hausdorff, normal Hausdorff, and perfectly normal Hausdorff domains. It also
gives the equivalence between the two neighborhood properties for each
of those classes. The metrizable case is in PaperLib. For the three other
classes, the extension is obtained by pulling back a retraction along the
attaching map from the domain to the adjunction space. In the neighborhood
case its open domain pulls back to an open neighborhood of the closed set.

The same proof gives prescribed selections on the adjunction space for any
fiber class containing the singletons. The compact-or-whole and closed
interval selection characterizations in §3 therefore give preservation of
collectionwise normality and of normality with countable paracompactness,
respectively. The quotient itself and its universal property come from
PaperLib's `TopologicalSpace.AdjunctionSpace`.
-/

public section

open Set Topology

namespace UWCommons.MichaelSelections.ClosedAttachment

universe u₁ u₂

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  (g : C(A, Y))

open PaperLib.TopologicalSpace

/-- The adjunction space identifying each point of the closed attaching
subset with its image under the attaching map. -/
abbrev Space := AdjunctionSpace A g

/-- The canonical map from the space being attached. -/
abbrev left : X → Space g := AdjunctionSpace.inl A g

/-- The canonical inclusion of the receiving space. -/
abbrev right : Y → Space g := AdjunctionSpace.inr A g

/-- The image of a point outside the attaching subset. -/
abbrev outside (x : (Aᶜ : Set X)) : Space g := left g x

@[simp] theorem left_of_mem {x : X} (hx : x ∈ A) :
    left g x = right g (g ⟨x, hx⟩) :=
  AdjunctionSpace.inl_coe_eq_inr A g ⟨x, hx⟩

@[simp] theorem left_of_notMem {x : X} (hx : x ∉ A) :
    left g x = outside g ⟨x, hx⟩ := rfl

/-- The identification map from the disjoint sum. -/
abbrev projection : X ⊕ Y → Space g := AdjunctionSpace.mk A g

theorem continuous_left : Continuous (left g) := AdjunctionSpace.continuous_inl A g

theorem continuous_right : Continuous (right g) := AdjunctionSpace.continuous_inr A g

/-- Continuity on the adjunction space is tested on the two summands. -/
theorem continuous_iff {E : Type*} [TopologicalSpace E] (f : Space g → E) :
    Continuous f ↔ Continuous (f ∘ left g) ∧ Continuous (f ∘ right g) :=
  AdjunctionSpace.continuous_iff

/-- Closed attachment preserves the singleton separation axiom, even for an
attaching map with infinite fibers. -/
theorem t1Space [T1Space X] [T1Space Y] (hA : IsClosed A) : T1Space (Space g) := by
  constructor
  have hright (y : Y) : IsClosed ({right g y} : Set (Space g)) := by
    simpa only [image_singleton] using
      (AdjunctionSpace.isClosedEmbedding_inr g.continuous hA).isClosedMap {y} isClosed_singleton
  intro z
  rcases AdjunctionSpace.eq_inl_or_eq_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : x ∈ A
    · rw [AdjunctionSpace.inl_coe_eq_inr A g ⟨x, hx⟩]
      exact hright _
    · rw [← (AdjunctionSpace.isQuotientMap_mk A g).isClosed_preimage,
        AdjunctionSpace.preimage_mk_inl_of_notMem hx]
      simpa only [image_singleton] using isClosedMap_inl ({x} : Set X) isClosed_singleton
  · exact hright y

/-- The receiving summand embeds as a closed subset. -/
theorem isClosedEmbedding_right (hA : IsClosed A) : IsClosedEmbedding (right g) :=
  AdjunctionSpace.isClosedEmbedding_inr g.continuous hA

/-- Michael's proof of Proposition 2.4, phrased as a selection theorem on a
closed adjunction space for any class of fibers containing the singletons. -/
theorem exists_selection {E : Type*} [TopologicalSpace E]
    (hA : IsClosed A) {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (selectX : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(X, E), ∀ x, f x ∈ G x)
    (selectY : ∀ G : Y → Set E, LowerHemicontinuous G → (∀ y, P (G y)) →
      ∃ f : C(Y, E), ∀ y, f y ∈ G y)
    {F : Space g → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ z, P (F z)) :
    ∃ f : C(Space g, E), ∀ z, f z ∈ F z := by
  obtain ⟨r, hr⟩ := selectY (F ∘ right g) (hF.comp (continuous_right g))
    (fun y ↦ hPF (right g y))
  have hrA (a : A) : (r.comp g) a ∈ F (left g a.val) := by
    rw [left_of_mem g a.property]
    exact hr (g a)
  obtain ⟨s, hs, hsr⟩ := exists_selection_extend_of_value_property (P := fun _ ↦ P)
    (fun _ ↦ hsingle) selectX (hF.comp (continuous_left g)) (fun x ↦ hPF (left g x)) hA hrA
  let f := AdjunctionSpace.descContinuousMap A g s r (fun a ↦ DFunLike.congr_fun hsr a)
  refine ⟨f, fun z ↦ ?_⟩
  rcases AdjunctionSpace.eq_inl_or_eq_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hs x
  · exact hr y

/-- A continuous selection on any closed subset of the adjunction space can
be extended if the two summands have the required selection property. -/
theorem exists_selection_extend {E : Type*} [TopologicalSpace E]
    (hA : IsClosed A) {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (selectX : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(X, E), ∀ x, f x ∈ G x)
    (selectY : ∀ G : Y → Set E, LowerHemicontinuous G → (∀ y, P (G y)) →
      ∃ f : C(Y, E), ∀ y, f y ∈ G y)
    {F : Space g → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ z, P (F z))
    {B : Set (Space g)} (hB : IsClosed B) {r : C(B, E)} (hr : ∀ z : B, r z ∈ F z.val) :
    ∃ f : C(Space g, E), (∀ z, f z ∈ F z) ∧ f.restrict B = r :=
  exists_selection_extend_of_value_property (P := fun _ ↦ P) (fun _ ↦ hsingle)
    (fun _ ↦ exists_selection g hA hsingle selectX selectY) hF hPF hB hr

/-- Michael's paracompact adjunction theorem from Proposition 2.4, using both
directions of the Banach-valued selection characterization. -/
theorem paracompactHausdorff [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (hA : IsClosed A) : T2Space (Space g) ∧ ParacompactSpace (Space g) := by
  have : T1Space (Space g) := t1Space g hA
  apply paracompactHausdorff_iff_hasClosedConvexSelections.{max u₁ u₂, max u₁ u₂}.mpr
  intro E _ _ _ F hF hne hclosed hconv
  refine exists_selection (E := E) g hA (P := fun S : Set E ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
    (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ ?_ hF
    (fun z ↦ ⟨hne z, hclosed z, hconv z⟩)
  all_goals
    intro G hG hPG
    obtain ⟨f, hf, hfG⟩ := hG.exists_continuous_selection
      (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.2) (fun x ↦ (hPG x).2.1)
    exact ⟨⟨f, hf⟩, hfG⟩

/-- The normal Hausdorff adjunction used in Proposition 2.4. It follows from
the separable compact convex selection characterization of normality. -/
theorem normalHausdorff [T2Space X] [NormalSpace X] [T2Space Y] [NormalSpace Y]
    (hA : IsClosed A) : T2Space (Space g) ∧ NormalSpace (Space g) := by
  have : T1Space (Space g) := t1Space g hA
  have hN : NormalSpace (Space g) := by
    apply normalSpace_iff_hasSeparableCompactConvexSelections.mpr
    intro E _ _ _ _ F hF hne hconv hcomp
    refine exists_selection (E := E) g hA
      (P := fun S : Set E ↦ S.Nonempty ∧ Convex ℝ S ∧ IsCompact S)
      (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, isCompact_singleton⟩) ?_ ?_ hF
      (fun z ↦ ⟨hne z, hconv z, hcomp z⟩)
    all_goals
      intro G hG hPG
      exact exists_selection_of_separableSpace hG (fun x ↦ (hPG x).1)
        (fun x ↦ (hPG x).2.1) (fun x ↦ Or.inl (hPG x).2.2)
  exact ⟨inferInstance, hN⟩

/-- The compact-or-whole Banach selection characterization gives
collectionwise normality of the closed adjunction of collectionwise
normal spaces. -/
theorem collectionwiseNormalSpace [CollectionwiseNormalSpace X] [CollectionwiseNormalSpace Y]
    (hA : IsClosed A) : CollectionwiseNormalSpace (Space g) := by
  apply (collectionwiseNormal_iff_hasCompactOrWholeConvexSelections
    (X := Space g)).mpr
  intro E _ _ _ F hF hne hconv hcomp
  refine exists_selection (E := E) g hA
    (P := fun S : Set E ↦ S.Nonempty ∧ Convex ℝ S ∧ (IsCompact S ∨ S = univ))
    (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩) ?_ ?_ hF
    (fun z ↦ ⟨hne z, hconv z, hcomp z⟩)
  all_goals
    intro G hG hPG
    exact exists_selection_of_collectionwiseNormal inferInstance hG (fun x ↦ (hPG x).1)
      (fun x ↦ (hPG x).2.1) (fun x ↦ (hPG x).2.2)

/-- The closed interval selection characterization preserves normality
and countable paracompactness together under closed attachment. -/
theorem countablyParacompactNormal [NormalSpace X] [CountablyParacompactSpace X]
    [NormalSpace Y] [CountablyParacompactSpace Y] (hA : IsClosed A) :
    NormalSpace (Space g) ∧ CountablyParacompactSpace (Space g) := by
  apply countablyParacompactNormal_iff_hasClosedRealSelections.mpr
  intro F hF hne hclosed hconv
  refine exists_selection g hA (P := fun S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
    (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ ?_ hF
    (fun z ↦ ⟨hne z, hclosed z, hconv z⟩)
  all_goals
    intro G hG hPG
    exact exists_selection_of_countablyParacompactSpace hG (fun x ↦ (hPG x).1)
      (fun x ↦ (hPG x).2.2) (fun x ↦ (hPG x).2.1)

/-- A closed subset disjoint from the attaching set has closed image. -/
theorem isClosed_image_left_of_disjoint {S : Set X}
    (hS : IsClosed S) (hSA : Disjoint S A) : IsClosed (left g '' S) := by
  have hpre : (Subtype.val : A → X) ⁻¹' S = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ disjoint_left.mp hSA hx x.property
  rw [AdjunctionSpace.isClosed_iff, AdjunctionSpace.preimage_inl_image_inl,
    AdjunctionSpace.preimage_inr_image_inl, hpre]
  simp [hS]

open PaperLib.TopologicalSpace in
/-- The perfectly normal Hausdorff adjunction in Michael's proof of
Proposition 2.4, pp. 791–792. -/
theorem perfectlyNormalHausdorff [T2Space X] [PerfectlyNormalSpace X]
    [T2Space Y] [PerfectlyNormalSpace Y] (hA : IsClosed A) :
    T2Space (Space g) ∧ PerfectlyNormalSpace (Space g) := by
  obtain ⟨hT, hN⟩ := normalHausdorff g hA
  refine ⟨hT, { toNormalSpace := hN, closed_gdelta := fun {S} hS ↦ ?_ }⟩
  apply isFσ_compl_iff.mp
  have hleft : IsFσ (left g ⁻¹' Sᶜ ∩ Aᶜ) :=
    isFσ_iff_isGδ_compl.mpr
      (((hS.isOpen_compl.preimage (continuous_left g)).inter
        hA.isOpen_compl).isClosed_compl.isGδ)
  have hright : IsFσ (right g ⁻¹' Sᶜ) :=
    isFσ_iff_isGδ_compl.mpr
      ((hS.isOpen_compl.preimage (continuous_right g)).isClosed_compl.isGδ)
  have hsplit : Sᶜ = left g '' (left g ⁻¹' Sᶜ ∩ Aᶜ) ∪ right g '' (right g ⁻¹' Sᶜ) := by
    ext z
    refine ⟨?_, ?_⟩
    · intro hz
      rcases AdjunctionSpace.eq_inl_or_eq_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · by_cases hx : x ∈ A
        · rw [AdjunctionSpace.inl_coe_eq_inr A g ⟨x, hx⟩] at hz ⊢
          exact Or.inr ⟨g ⟨x, hx⟩, hz, rfl⟩
        · exact Or.inl ⟨x, ⟨hz, hx⟩, rfl⟩
      · exact Or.inr ⟨y, hz, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hx.1
      · exact hy
  obtain ⟨K, hK, hKeq⟩ := isFσ_iff_eq_iUnion_nat.mp hleft
  obtain ⟨L, hL, hLeq⟩ := isFσ_iff_eq_iUnion_nat.mp hright
  have hKA (n : ℕ) : Disjoint (K n) A := disjoint_left.mpr fun x hx ha ↦
    (show x ∈ left g ⁻¹' Sᶜ ∩ Aᶜ from hKeq ▸ mem_iUnion_of_mem n hx).2 ha
  rw [hsplit, hKeq, hLeq, image_iUnion, image_iUnion]
  exact (IsFσ.iUnion_of_isClosed fun n ↦ isClosed_image_left_of_disjoint g (hK n) (hKA n)).union
    (IsFσ.iUnion_of_isClosed fun n ↦ (isClosedEmbedding_right g hA).isClosedMap _ (hL n))

end UWCommons.MichaelSelections.ClosedAttachment

namespace UWCommons.MichaelSelections

open ClosedAttachment

universe u

section AbsoluteExtension

variable {Y : Type u} [TopologicalSpace Y]

private theorem absoluteRetract_iff_absoluteExtensor_of_closedAttachment
    (P : ∀ X : Type u, [TopologicalSpace X] → Prop)
    (attach : ∀ (X : Type u) [TopologicalSpace X] (A : Set X), P X →
      IsClosed A → ∀ g : C(A, Y), P (Space g)) :
    (∀ (X : Type u) [TopologicalSpace X], P X → ∀ j : Y → X,
      IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
    (∀ (X : Type u) [TopologicalSpace X], P X → ∀ (A : Set X),
      IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) := by
  constructor
  · intro retract X _ hX A hA g
    obtain ⟨r, hr⟩ := retract (Space g) (attach X A hX hA g)
      (right g) (isClosedEmbedding_right g hA)
    let j : C(X, Space g) := ⟨left g, continuous_left g⟩
    refine ⟨r.comp j, ContinuousMap.ext fun a ↦ ?_⟩
    change r (left g a.val) = g a
    rw [left_of_mem g a.property, hr (g a)]
  · intro extend X _ hX j hj
    let e := hj.isEmbedding.toHomeomorph
    let g : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
    obtain ⟨f, hf⟩ := extend X hX (range j) hj.isClosed_range g
    exact ⟨f, fun y ↦ (DFunLike.congr_fun hf (e y)).trans (e.symm_apply_apply y)⟩

private theorem absoluteNeighborhoodRetract_iff_absoluteNeighborhoodExtensor_of_closedAttachment
    (P : ∀ X : Type u, [TopologicalSpace X] → Prop)
    (attach : ∀ (X : Type u) [TopologicalSpace X] (A : Set X), P X →
      IsClosed A → ∀ g : C(A, Y), P (Space g)) :
    (∀ (X : Type u) [TopologicalSpace X], P X → ∀ j : Y → X,
      IsClosedEmbedding j → ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
        ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
    (∀ (X : Type u) [TopologicalSpace X], P X → ∀ (A : Set X),
      IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) := by
  constructor
  · intro retract X _ hX A hA g
    obtain ⟨V, hV, hJV, r, hr⟩ := retract (Space g) (attach X A hX hA g)
      (right g) (isClosedEmbedding_right g hA)
    let j : C(X, Space g) := ⟨left g, continuous_left g⟩
    have hAV : A ⊆ j ⁻¹' V := by
      intro x hx
      change left g x ∈ V
      rw [left_of_mem g hx]
      exact hJV (mem_range_self _)
    refine ⟨j ⁻¹' V, hV.preimage j.continuous, hAV, r.comp (j.restrictPreimage V), fun a ↦ ?_⟩
    have ha : j.restrictPreimage V ⟨a.val, hAV a.property⟩ =
        (⟨right g (g a), hJV (mem_range_self _)⟩ : V) :=
      Subtype.ext (left_of_mem g a.property)
    exact (congrArg r ha).trans (hr (g a))
  · intro extend X _ hX j hj
    let e := hj.isEmbedding.toHomeomorph
    let g : C(range j, Y) := ⟨e.symm, e.symm.continuous⟩
    obtain ⟨U, hU, hjU, f, hf⟩ := extend X hX (range j) hj.isClosed_range g
    exact ⟨U, hU, hjU, f, fun y ↦ (hf (e y)).trans (e.symm_apply_apply y)⟩

private theorem closedAttachment_paracompactHausdorff [ParacompactSpace Y] [T2Space Y]
    {X : Type u} [TopologicalSpace X] {A : Set X} (hX : ParacompactSpace X ∧ T2Space X)
    (hA : IsClosed A) (g : C(A, Y)) : ParacompactSpace (Space g) ∧ T2Space (Space g) := by
  obtain ⟨hP, hT⟩ := hX
  exact (paracompactHausdorff g hA).symm

private theorem closedAttachment_normalHausdorff [NormalSpace Y] [T2Space Y]
    {X : Type u} [TopologicalSpace X] {A : Set X} (hX : NormalSpace X ∧ T2Space X)
    (hA : IsClosed A) (g : C(A, Y)) : NormalSpace (Space g) ∧ T2Space (Space g) := by
  obtain ⟨hN, hT⟩ := hX
  exact (normalHausdorff g hA).symm

private theorem closedAttachment_perfectlyNormalHausdorff [PerfectlyNormalSpace Y] [T2Space Y]
    {X : Type u} [TopologicalSpace X] {A : Set X} (hX : PerfectlyNormalSpace X ∧ T2Space X)
    (hA : IsClosed A) (g : C(A, Y)) : PerfectlyNormalSpace (Space g) ∧ T2Space (Space g) := by
  obtain ⟨hN, hT⟩ := hX
  exact (perfectlyNormalHausdorff g hA).symm

/-- Michael's 1953 Proposition 2.4, global case for paracompact Hausdorff spaces.
The target may be any paracompact Hausdorff space, including a metrizable space. -/
theorem paracompactRetract_iff_paracompactExtension [ParacompactSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) := by
  have comparison := absoluteRetract_iff_absoluteExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ ParacompactSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_paracompactHausdorff)
  exact ⟨fun h X _ hp ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hp, ht⟩,
    fun h X _ hp ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hp, ht⟩⟩

/-- Michael's 1953 Proposition 2.4, neighborhood case for paracompact Hausdorff spaces. -/
theorem paracompactNeighborhoodRetract_iff_paracompactNeighborhoodExtension
    [ParacompactSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
    (∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) := by
  have comparison := absoluteNeighborhoodRetract_iff_absoluteNeighborhoodExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ ParacompactSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_paracompactHausdorff)
  exact ⟨fun h X _ hp ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hp, ht⟩,
    fun h X _ hp ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hp, ht⟩⟩

/-- Michael's 1953 Proposition 2.4, global case for normal Hausdorff spaces. -/
theorem normalRetract_iff_normalExtension [NormalSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) := by
  have comparison := absoluteRetract_iff_absoluteExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ NormalSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_normalHausdorff)
  exact ⟨fun h X _ hn ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩,
    fun h X _ hn ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩⟩

/-- Michael's 1953 Proposition 2.4, neighborhood case for normal Hausdorff spaces. -/
theorem normalNeighborhoodRetract_iff_normalNeighborhoodExtension [NormalSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) := by
  have comparison := absoluteNeighborhoodRetract_iff_absoluteNeighborhoodExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ NormalSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_normalHausdorff)
  exact ⟨fun h X _ hn ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩,
    fun h X _ hn ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩⟩

/-- Michael's 1953 Proposition 2.4, global case for perfectly normal Hausdorff spaces. -/
theorem perfectlyNormalRetract_iff_perfectlyNormalExtension [PerfectlyNormalSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔
    (∀ (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y), ∃ f : C(X, Y), f.restrict A = g) := by
  have comparison := absoluteRetract_iff_absoluteExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ PerfectlyNormalSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_perfectlyNormalHausdorff)
  exact ⟨fun h X _ hn ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩,
    fun h X _ hn ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩⟩

/-- Michael's 1953 Proposition 2.4, neighborhood case for perfectly normal Hausdorff spaces. -/
theorem perfectlyNormalNeighborhoodRetract_iff_perfectlyNormalNeighborhoodExtension
    [PerfectlyNormalSpace Y] [T2Space Y] :
    (∀ (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] [T2Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
    (∀ (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] [T2Space X]
      (A : Set X), IsClosed A → ∀ g : C(A, Y),
        ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
          ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a) := by
  have comparison := absoluteNeighborhoodRetract_iff_absoluteNeighborhoodExtensor_of_closedAttachment
    (Y := Y) (fun X _ ↦ PerfectlyNormalSpace X ∧ T2Space X)
    (fun _ _ _ ↦ closedAttachment_perfectlyNormalHausdorff)
  exact ⟨fun h X _ hn ht ↦ comparison.mp (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩,
    fun h X _ hn ht ↦ comparison.mpr (fun Z _ hZ ↦ @h Z _ hZ.1 hZ.2) X ⟨hn, ht⟩⟩

end AbsoluteExtension

end UWCommons.MichaelSelections
