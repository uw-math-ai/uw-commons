module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.WithBot
public import Mathlib.Order.Minimal
import TauCeti.Analysis.Convex.Extreme

/-! # Proper convex faces and facets -/

public section

namespace UWCommons.KleeMinty

variable {K E : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]

/-- Two points are joined by an edge of `P` when their segment is a
nondegenerate face. Convexity of the segment is automatic. -/
@[expose] def SegmentAdjacent (K : Type*) [Field K] [LinearOrder K]
    [Module K E] (P : Set E) (x y : E) : Prop :=
  x ≠ y ∧ IsExtreme K P (segment K x y)

theorem SegmentAdjacent.symm {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    SegmentAdjacent K P y x :=
  ⟨h.1.symm, segment_symm K x y ▸ h.2⟩

variable [IsStrictOrderedRing K] in
private theorem left_mem_extremePoints_segment {x y : E} (hxy : x ≠ y) :
    x ∈ (segment K x y).extremePoints K := by
  have h := (affineIndependent_of_ne K hxy).isExtreme_convexHull ({0} : Set (Fin 2))
  rw [Matrix.range_cons_cons_empty, convexHull_pair, Set.image_singleton, Matrix.cons_val_zero,
    convexHull_singleton] at h
  exact isExtreme_singleton.mp h

variable [IsStrictOrderedRing K] in
/-- Both endpoints of a segment face are extreme points of the ambient set. -/
theorem SegmentAdjacent.mem_extremePoints {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    x ∈ P.extremePoints K ∧ y ∈ P.extremePoints K :=
  ⟨h.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1),
    h.symm.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1.symm)⟩

/-- The convex faces of a set, ordered by inclusion. -/
abbrev ConvexFaceOf (K : Type*) [Field K] [LinearOrder K] {E : Type*}
    [AddCommGroup E] [Module K E] (P : Set E) :=
  {F : Set E // Convex K F ∧ IsExtreme K P F}

/-- The nonempty convex faces of a set, ordered by inclusion. -/
abbrev NonemptyConvexFaceOf (K : Type*) [Field K] [LinearOrder K] {E : Type*}
    [AddCommGroup E] [Module K E] (P : Set E) :=
  {F : Set E // F.Nonempty ∧ Convex K F ∧ IsExtreme K P F}

open Set in
/-- Adjoin the empty face to recover the full face order. -/
noncomputable def withBotFaceOrderIso (P : Set E) :
    WithBot (NonemptyConvexFaceOf K P) ≃o ConvexFaceOf K P := by
  let empty : ConvexFaceOf K P := ⟨∅, convex_empty, ⟨empty_subset _, fun _ _ _ _ _ h _ => h.elim⟩⟩
  let face : WithBot (NonemptyConvexFaceOf K P) → ConvexFaceOf K P :=
    WithBot.recBotCoe empty (fun F => ⟨F.val, F.property.2⟩)
  have hrel (a b : WithBot (NonemptyConvexFaceOf K P)) : face a ≤ face b ↔ a ≤ b := by
    induction a using WithBot.recBotCoe with
    | bot =>
      exact iff_of_true (empty_subset _) bot_le
    | coe a =>
      induction b using WithBot.recBotCoe with
      | bot =>
        exact iff_of_false (fun h => a.property.1.ne_empty (subset_empty_iff.mp h))
          (fun h => WithBot.coe_ne_bot (WithBot.le_bot_iff.mp h))
      | coe b =>
        simp only [face, WithBot.recBotCoe_coe, WithBot.coe_le_coe]
        rfl
  refine { toEquiv := Equiv.ofBijective face ⟨?_, ?_⟩, map_rel_iff' := hrel _ _ }
  · intro a b hab
    exact le_antisymm ((hrel a b).mp hab.le) ((hrel b a).mp hab.ge)
  · intro F
    by_cases hF : F.val.Nonempty
    · refine ⟨(↑(⟨F.val, hF, F.property⟩ : NonemptyConvexFaceOf K P)), ?_⟩
      simp [face]
    · have h : F.val = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
      exact ⟨⊥, Subtype.ext h.symm⟩

@[simp] theorem withBotFaceOrderIso_bot (P : Set E) :
    (withBotFaceOrderIso (K := K) P ⊥).val = ∅ := by
  unfold withBotFaceOrderIso
  rfl

@[simp] theorem withBotFaceOrderIso_coe {P : Set E} (F : NonemptyConvexFaceOf K P) :
    (withBotFaceOrderIso (K := K) P (↑F)).val = F.val := by
  unfold withBotFaceOrderIso
  rfl

/-- A nonempty convex extreme subset distinct from its ambient set. -/
@[expose] def IsProperFaceOf (P F : Set E) : Prop :=
  F.Nonempty ∧ Convex K F ∧ IsExtreme K P F ∧ F ≠ P

/-- A facet is a maximal proper face. -/
@[expose] def IsFacetOf (P F : Set E) : Prop := Maximal (IsProperFaceOf (K := K) P) F

end UWCommons.KleeMinty
