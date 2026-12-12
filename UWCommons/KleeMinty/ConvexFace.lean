module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.Minimal
import TauCeti.Analysis.Convex.Extreme

/-! # Convex faces, facets and segment adjacency -/

public section

namespace UWCommons.ConvexGeometry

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

instance (P : Set E) : OrderBot (ConvexFaceOf K P) where
  bot := ⟨∅, convex_empty, Set.empty_subset _, fun _ _ _ _ _ h _ => h.elim⟩
  bot_le _ := Set.empty_subset _

@[simp] theorem convexFaceOf_bot_val (P : Set E) : (⊥ : ConvexFaceOf K P).val = ∅ := rfl

/-- The nonempty convex faces of a set, ordered by inclusion. -/
abbrev NonemptyConvexFaceOf (K : Type*) [Field K] [LinearOrder K] {E : Type*}
    [AddCommGroup E] [Module K E] (P : Set E) :=
  {F : Set E // F.Nonempty ∧ Convex K F ∧ IsExtreme K P F}

private theorem convexFace_ne_bot_iff {P : Set E} (F : ConvexFaceOf K P) :
    F ≠ ⊥ ↔ F.val.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  exact not_congr Subtype.ext_iff

/-- Adjoin the empty face to recover the full face order. -/
noncomputable def withBotFaceOrderIso (P : Set E) :
    WithBot (NonemptyConvexFaceOf K P) ≃o ConvexFaceOf K P := by
  classical
  let toNonbot : NonemptyConvexFaceOf K P ≃o {F : ConvexFaceOf K P // F ≠ ⊥} :=
    { toFun := fun F => ⟨⟨F.val, F.property.2⟩, (convexFace_ne_bot_iff _).mpr F.property.1⟩
      invFun := fun F => ⟨F.val.val, (convexFace_ne_bot_iff _).mp F.property, F.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact toNonbot.withBotCongr.trans WithBot.subtypeOrderIso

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

end UWCommons.ConvexGeometry
