module

public import Mathlib.Data.Set.Card

/-! # Counting visits of a strictly increasing finite path -/

public section

namespace UWCommons.ConvexGeometry.PathLength

/-- A strictly increasing objective along a path gives distinct visits.
The number of edges is strictly below the cardinality of the visit space. -/
theorem path_length_lt_card {V A : Type*} [Finite V] [Preorder A] {length : ℕ}
    {objective : V → A} {visit : Fin (length + 1) → V}
    (h : StrictMono (objective ∘ visit)) : length < Nat.card V := by
  have hinj : Function.Injective visit := fun _ _ heq => h.injective (congrArg objective heq)
  exact Nat.lt_of_succ_le (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective visit hinj)

/-- A strictly increasing path with visits in a finite set takes fewer steps than
there are elements of that set. The ambient type may be infinite. -/
theorem path_length_lt_ncard {V A : Type*} [Preorder A] {s : Set V} {length : ℕ}
    {objective : V → A} {visit : Fin (length + 1) → V}
    (hfinite : s.Finite) (hvisit : ∀ i, visit i ∈ s)
    (hmono : StrictMono (objective ∘ visit)) : length < s.ncard := by
  let : Finite s := hfinite
  let visitInSet (i : Fin (length + 1)) : s := ⟨visit i, hvisit i⟩
  have h : StrictMono ((fun v : s => objective v.val) ∘ visitInSet) := hmono
  simpa only [Nat.card_coe_set_eq] using path_length_lt_card h

end UWCommons.ConvexGeometry.PathLength
