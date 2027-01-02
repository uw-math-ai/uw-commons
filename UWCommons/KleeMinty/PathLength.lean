module

public import UWCommons.KleeMinty.ConvexGeometry.PathLength

/-! Public compatibility import for finite strict-path counting
lemmas. The declarations are provided by `UWCommons.KleeMinty.ConvexGeometry.PathLength`. -/

public section

namespace UWCommons.KleeMinty

/-- Compatibility alias for the finite strict-path cardinality bound. -/
theorem path_length_lt_card_compat {V A : Type*} [Finite V] [Preorder A] {length : ℕ}
    {objective : V → A} {visit : Fin (length + 1) → V}
    (h : StrictMono (objective ∘ visit)) : length < Nat.card V :=
  UWCommons.ConvexGeometry.PathLength.path_length_lt_card h

/-- Compatibility alias for the strict-path bound inside a finite set. -/
theorem path_length_lt_ncard_compat {V A : Type*} [Preorder A] {s : Set V} {length : ℕ}
    {objective : V → A} {visit : Fin (length + 1) → V}
    (hfinite : s.Finite) (hvisit : ∀ i, visit i ∈ s)
    (hmono : StrictMono (objective ∘ visit)) : length < s.ncard :=
  UWCommons.ConvexGeometry.PathLength.path_length_lt_ncard hfinite hvisit hmono

end UWCommons.KleeMinty
