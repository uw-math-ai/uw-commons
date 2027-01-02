module

public import UWCommons.MichaelSelections.PrescribedSelection
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Homotopy.Lifting.Basic
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Retractions onto graphs of convex-valued correspondences

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, Theorem 3.2″, characterizes paracompact Hausdorff spaces among
`T₁` spaces by the existence of continuous selections for all lower
hemicontinuous correspondences into real Banach spaces with nonempty
closed convex values. Example 1.3* permits a prescribed selection on a closed
subset by replacing the fibers there with singletons.
<https://doi.org/10.2307/1969615>

Apply the prescribed-selection theorem to the pullback of a correspondence
along the first projection from the product of the domain and the Banach
space. If the product is paracompact Hausdorff and the graph is closed, the
second projection supplies a prescription on the graph. The resulting
selection is a jointly continuous retraction onto the fibers. Additional
compatible values can be prescribed on any closed subset of the product.

A fiberwise retraction forces the graph to be closed, as the equality set
with the second projection. Its restrictions along constant second
coordinates also witness lower hemicontinuity. Linear interpolation makes the
graph a strong deformation retract by a homotopy that preserves the base.
The retraction carries lifts along the product projection to lifts along
the graph projection, giving the homotopy lifting property for every space.
-/

public section

open Set Filter Topology unitInterval

namespace UWCommons.MichaelSelections

variable {X E : Type*}

/-- The set of point-value pairs of a correspondence, reusing PaperLib's
set-valued-map graph representation. -/
abbrev selectionGraph (F : X → Set E) : Set (X × E) := SetValuedMap.graph F

section OpenProjection

variable [TopologicalSpace X] [TopologicalSpace E] {F : X → Set E}

/-- Pointwise images under a continuous target map preserve lower
hemicontinuity. An open set in the new target tests the original fibers
against its open preimage. -/
theorem lowerHemicontinuous_image_of_continuous {Y : Type*} [TopologicalSpace Y]
    {g : E → Y} (hg : Continuous g) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun x ↦ g '' F x) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  have heq : {x | ((g '' F x) ∩ U).Nonempty} = {x | (F x ∩ g ⁻¹' U).Nonempty} := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyU⟩
      exact ⟨y, hy, hyU⟩
    · rintro ⟨y, hy, hyU⟩
      exact ⟨g y, ⟨y, hy, rfl⟩, hyU⟩
  rw [heq]
  exact lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ (hU.preimage hg)

/-- Lower hemicontinuity is equivalent to openness of the projection of the
graph onto the domain, for arbitrary values. -/
theorem lowerHemicontinuous_iff_isOpenMap_selectionGraph_fst :
    LowerHemicontinuous F ↔ IsOpenMap (fun p : selectionGraph F ↦ p.val.1) := by
  constructor
  · intro h V hV
    have hh := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp h
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨⟨⟨_, y⟩, hy⟩, hp, rfl⟩
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨U, U', hU, hU', hx, hy', hUW⟩ :=
      isOpen_prod_iff.mp hWo _ _ hp
    refine mem_of_superset ((hU.inter (hh U' hU')).mem_nhds ⟨hx, y, hy, hy'⟩) ?_
    rintro z ⟨hz, w, hwF, hwU⟩
    exact ⟨⟨(z, w), hwF⟩, hUW ⟨hz, hwU⟩, rfl⟩
  · intro h
    let p (q : selectionGraph F) := q.val.1
    let q (s : selectionGraph F) := s.val.2
    have hF (x : X) : q '' (p ⁻¹' {x}) = F x := by
      ext y
      constructor
      · rintro ⟨⟨⟨z, y⟩, hy⟩, hz, rfl⟩
        have hzx : z = x := mem_singleton_iff.mp hz
        exact hzx ▸ hy
      · exact fun hy ↦ ⟨⟨(x, y), hy⟩, mem_singleton x, rfl⟩
    rw [← funext hF]
    exact lowerHemicontinuous_image_of_continuous (continuous_snd.comp continuous_subtype_val)
      (isOpenMap_iff_lowerHemicontinuous.mp h)

end OpenProjection

section Retractions

variable [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [ParacompactSpace (X × E)] {F : X → Set E}

/-- Compatible prescriptions on the graph and on another closed set extend
to a jointly continuous retraction onto the fibers. -/
theorem exists_fiberwise_retraction_extend (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hgraph : IsClosed (selectionGraph F)) {A : Set (X × E)} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val.1)
    (hfix : ∀ a : A, a.val.2 ∈ F a.val.1 → g a = a.val.2) :
    ∃ r : C(X × E, E), (∀ p, r p ∈ F p.1) ∧
      (∀ p ∈ selectionGraph F, r p = p.2) ∧ r.restrict A = g := by
  classical
  let D := A ∪ selectionGraph F
  let v (p : X × E) := if h : p ∈ A then g ⟨p, h⟩ else p.2
  have hvA (a : A) : v a.val = g a := dite_eq_left a.property
  have hvF (p : X × E) (hp : p ∈ selectionGraph F) : v p = p.2 := by
    by_cases h : p ∈ A
    · exact (hvA ⟨p, h⟩).trans (hfix ⟨p, h⟩ hp)
    · exact dite_eq_right h
  have hvcont : ContinuousOn v D := by
    apply ContinuousOn.union_of_isClosed _ _ hA hgraph
    · rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr (fun a ↦ (hvA a).symm)
    · exact continuous_snd.continuousOn.congr (fun p hp ↦ hvF p hp)
  let gD : C(D, E) := ⟨fun p ↦ v p.val, hvcont.domRestrict⟩
  have hgD (p : D) : gD p ∈ F p.val.1 := by
    change v p.val ∈ F p.val.1
    rcases p.property with hp | hp
    · rw [hvA ⟨p.val, hp⟩]
      exact hg ⟨p.val, hp⟩
    · rwa [hvF p.val hp]
  have hclosed (x : X) : IsClosed (F x) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hrD⟩ := exists_continuous_selection_extend
    (hF.comp continuous_fst) (fun p ↦ hne p.1) (fun p ↦ hclosed p.1) (fun p ↦ hconv p.1)
    (hA.union hgraph) hgD
  refine ⟨r, hr, fun p hp ↦ ?_, ContinuousMap.ext fun a ↦ ?_⟩
  · exact (DFunLike.congr_fun hrD ⟨p, Or.inr hp⟩).trans (hvF p hp)
  · exact (DFunLike.congr_fun hrD ⟨a.val, Or.inl a.property⟩).trans (hvA a)

/-- For nonempty convex values, a closed graph and lower hemicontinuity
characterize the existence of a jointly continuous fiberwise retraction. -/
theorem isClosed_selectionGraph_and_lowerHemicontinuous_iff_exists_fiberwise_retraction
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x)) :
    IsClosed (selectionGraph F) ∧ LowerHemicontinuous F ↔
      ∃ r : C(X × E, E), (∀ p, r p ∈ F p.1) ∧ ∀ p ∈ selectionGraph F, r p = p.2 := by
  constructor
  · rintro ⟨hgraph, hF⟩
    obtain ⟨r, hr, hrfix, _⟩ := exists_fiberwise_retraction_extend hF hne hconv hgraph
      (A := ∅) isClosed_empty (g := ContinuousMap.const _ (0 : E))
      (fun a ↦ a.property.elim) (fun a ↦ a.property.elim)
    exact ⟨r, hr, hrfix⟩
  · rintro ⟨r, hr, hrfix⟩
    have hgraph : selectionGraph F = {p | r p = p.2} := by
      ext p
      change p.2 ∈ F p.1 ↔ r p = p.2
      exact ⟨hrfix p, fun hp ↦ hp ▸ hr p⟩
    refine ⟨hgraph.symm ▸ isClosed_eq r.continuous continuous_snd, ?_⟩
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y, hyF, hyU⟩
    have hg : Continuous (fun z ↦ r (z, y)) :=
      r.continuous.comp (continuous_id.prodMk continuous_const)
    have hx : r (x, y) ∈ U := hrfix (x, y) hyF ▸ hyU
    exact mem_of_superset ((hU.preimage hg).mem_nhds hx)
      (fun z hz ↦ ⟨r (z, y), hr (z, y), hz⟩)

/-- The convex graph is a strong deformation retract of the product.
Throughout the homotopy, the first coordinate is preserved. -/
theorem exists_fiberwise_strongDeformationRetraction (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hgraph : IsClosed (selectionGraph F)) :
    ∃ r : C(X × E, selectionGraph F),
      (∀ p : selectionGraph F, r p.val = p) ∧
      ∃ H : (ContinuousMap.id (X × E)).HomotopyRel
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(selectionGraph F, X × E)).comp r)
          (selectionGraph F),
        ∀ t : I, ∀ p : X × E, (H (t, p)).1 = p.1 := by
  obtain ⟨r, hr, hrfix⟩ :=
    (isClosed_selectionGraph_and_lowerHemicontinuous_iff_exists_fiberwise_retraction hne hconv).mp
      ⟨hgraph, hF⟩
  let R : C(X × E, selectionGraph F) :=
    ⟨fun p ↦ ⟨(p.1, r p), hr p⟩, (continuous_fst.prodMk r.continuous).subtype_mk _⟩
  refine ⟨R, fun p ↦ Subtype.ext (Prod.ext rfl (hrfix p.val p.property)), ?_⟩
  let H (q : I × (X × E)) : X × E := (q.2.1, (1 - (q.1 : ℝ)) • q.2.2 + (q.1 : ℝ) • r q.2)
  have hH : Continuous H := by
    dsimp only [H]
    fun_prop
  refine ⟨⟨⟨⟨H, hH⟩, ?_, ?_⟩, ?_⟩, fun _ _ ↦ rfl⟩
  · intro p
    simp [H]
  · intro p
    change H (1, p) = (p.1, r p)
    simp [H]
  · intro t p hp
    change H (t, p) = p
    simp only [H, hrfix p hp, ← add_smul, sub_add_cancel, one_smul]

/-- The projection of a closed lower hemicontinuous graph with nonempty
convex fibers has the homotopy lifting property for every parameter space.
Lift first into the ambient product, then apply the fiberwise retraction. -/
theorem hasHomotopyLiftingProperty_selectionGraph_fst (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hgraph : IsClosed (selectionGraph F)) (Y : Type*) [TopologicalSpace Y] :
    TauCeti.HasHomotopyLiftingProperty (fun p : selectionGraph F ↦ p.val.1) Y := by
  obtain ⟨r, hr, hrfix⟩ :=
    (isClosed_selectionGraph_and_lowerHemicontinuous_iff_exists_fiberwise_retraction hne hconv).mp
      ⟨hgraph, hF⟩
  intro f H hH
  let i : C(selectionGraph F, X × E) := ⟨Subtype.val, continuous_subtype_val⟩
  let R : C(X × E, selectionGraph F) :=
    ⟨fun p ↦ ⟨(p.1, r p), hr p⟩, (continuous_fst.prodMk r.continuous).subtype_mk _⟩
  obtain ⟨G, hG, hG₀⟩ := TauCeti.hasHomotopyLiftingProperty_fst E Y (i.comp f) H hH
  refine ⟨R.comp G, hG, fun y ↦ ?_⟩
  change R (G (0, y)) = f y
  rw [hG₀]
  exact Subtype.ext (Prod.ext rfl (hrfix (f y).val (f y).property))

end Retractions

/-- Compact convex fibers and lower hemicontinuity can coexist with a
nonclosed graph. Here each nonzero point has the interval `[0, 1]` as its
fiber, while the fiber at zero is the singleton `{0}`. The jump prevents a
jointly continuous fiberwise retraction over this compact domain. -/
theorem exists_compactConvex_no_fiberwise_retraction :
    ∃ F : I → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x)) ∧
      ¬ ∃ r : C(I × ℝ, ℝ),
        (∀ p, r p ∈ F p.1) ∧ ∀ p ∈ selectionGraph F, r p = p.2 := by
  let F (x : I) : Set ℝ := if x = 0 then {0} else Icc 0 1
  have hvals (x : I) : (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x) := by
    by_cases hx : x = 0
    · simpa only [F, ite_eq_left hx] using
        ⟨singleton_nonempty (0 : ℝ), isCompact_singleton, convex_singleton (0 : ℝ)⟩
    · simpa only [F, ite_eq_right hx] using
        ⟨nonempty_Icc.mpr (zero_le_one (α := ℝ)), isCompact_Icc, convex_Icc (0 : ℝ) 1⟩
  have hF : LowerHemicontinuous F := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    by_cases hzero : (0 : ℝ) ∈ U
    · have hall : {x | (F x ∩ U).Nonempty} = univ := by
        ext x
        simp only [mem_univ, iff_true]
        exact ⟨0, by by_cases hx : x = 0 <;> simp [F, hx], hzero⟩
      rw [hall]
      exact isOpen_univ
    · have heq : {x | (F x ∩ U).Nonempty} =
          ({0} : Set I)ᶜ ∩ {x : I | (Icc (0 : ℝ) 1 ∩ U).Nonempty} := by
        ext x
        by_cases hx : x = 0 <;> simp [F, hx, hzero]
      rw [heq]
      refine isOpen_compl_singleton.inter ?_
      by_cases h : (Icc (0 : ℝ) 1 ∩ U).Nonempty <;> simp [h]
  refine ⟨F, hF, hvals, ?_⟩
  intro h
  have hgraph :=
    ((isClosed_selectionGraph_and_lowerHemicontinuous_iff_exists_fiberwise_retraction
      (fun x ↦ (hvals x).1) (fun x ↦ (hvals x).2.2)).mpr h).1
  have hclosed : IsClosed {x : I | (1 : ℝ) ∈ F x} :=
    hgraph.preimage (continuous_id.prodMk continuous_const)
  have hEq : {x : I | (1 : ℝ) ∈ F x} = ({0} : Set I)ᶜ := by
    ext x
    by_cases hx : x = 0 <;> simp [F, hx]
  rw [hEq] at hclosed
  have hdense : Dense (({0} : Set I)ᶜ) := dense_compl_singleton 0
  have hzero : (0 : I) ∈ ({0} : Set I)ᶜ :=
    hclosed.closure_subset (hdense 0)
  exact hzero (mem_singleton _)

end UWCommons.MichaelSelections
