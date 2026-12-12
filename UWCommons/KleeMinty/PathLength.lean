module

public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting visits of a strictly increasing finite path -/

public section

namespace UWCommons.KleeMinty

/-- A strictly increasing objective along a path gives distinct visits.
The number of edges is strictly below the cardinality of the visit space. -/
theorem path_length_lt_card {V A : Type*} [Finite V] [Preorder A] {length : ℕ}
    {objective : V → A} {visit : Fin (length + 1) → V}
    (h : StrictMono (objective ∘ visit)) : length < Nat.card V := by
  have hinj : Function.Injective visit := fun _ _ heq => h.injective (congrArg objective heq)
  exact Nat.lt_of_succ_le (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective visit hinj)

end UWCommons.KleeMinty
