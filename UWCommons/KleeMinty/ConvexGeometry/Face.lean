module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.Minimal

/-! # The order of convex faces -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

variable {E : Type*}

/-- A nonempty convex extreme subset distinct from its ambient set. -/
@[expose] def IsProperFaceOf (K : Type*) [Semiring K] [PartialOrder K] [AddCommMonoid E] [SMul K E]
    (P F : Set E) : Prop :=
  F.Nonempty ∧ Convex K F ∧ IsExtreme K P F ∧ F ≠ P

/-- A proper face maximal under inclusion among proper faces. -/
@[expose] def IsMaximalProperFaceOf (K : Type*) [Semiring K] [PartialOrder K] [AddCommMonoid E]
    [SMul K E]
    (P F : Set E) : Prop := Maximal (IsProperFaceOf K P) F

variable {K : Type*} [Semiring K] [PartialOrder K] [AddCommMonoid E] [SMul K E]

/-- The convex faces of a set, ordered by inclusion. -/
abbrev ConvexFaceOf (K : Type*) [Semiring K] [PartialOrder K] {E : Type*}
    [AddCommMonoid E] [SMul K E] (P : Set E) :=
  {F : Set E // Convex K F ∧ IsExtreme K P F}

instance (P : Set E) : OrderBot (ConvexFaceOf K P) where
  bot := ⟨∅, convex_empty, Set.empty_subset _, fun _ _ _ _ _ h _ => h.elim⟩
  bot_le _ := Set.empty_subset _

@[simp] theorem convexFaceOf_bot_val (P : Set E) : (⊥ : ConvexFaceOf K P).val = ∅ := rfl

/-- The nonempty convex faces of a set, ordered by inclusion. -/
abbrev NonemptyConvexFaceOf (K : Type*) [Semiring K] [PartialOrder K] {E : Type*}
    [AddCommMonoid E] [SMul K E] (P : Set E) :=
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

end UWCommons.KleeMinty.ConvexGeometry
