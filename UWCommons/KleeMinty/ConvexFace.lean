module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.WithBot
public import Mathlib.Order.Minimal

/-! # Proper convex faces and facets -/

public section

namespace UWCommons.KleeMinty

variable {K E : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]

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

/-- A nonempty convex extreme subset distinct from its ambient set. -/
@[expose] def IsProperFaceOf (P F : Set E) : Prop :=
  F.Nonempty ∧ Convex K F ∧ IsExtreme K P F ∧ F ≠ P

/-- A facet is a maximal proper face. -/
@[expose] def IsFacetOf (P F : Set E) : Prop := Maximal (IsProperFaceOf (K := K) P) F

end UWCommons.KleeMinty
