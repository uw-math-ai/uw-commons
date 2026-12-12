module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Minimal

/-! # Proper faces and facets -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

variable {E : Type*} [AddCommMonoid E]

/-- A nonempty convex extreme subset distinct from its ambient set. -/
@[expose] def IsProperFaceOf (K : Type*) [Semiring K] [PartialOrder K] [SMul K E]
    (P F : Set E) : Prop :=
  F.Nonempty ∧ Convex K F ∧ IsExtreme K P F ∧ F ≠ P

/-- A facet is a maximal proper face. -/
@[expose] def IsFacetOf (K : Type*) [Semiring K] [PartialOrder K] [SMul K E]
    (P F : Set E) : Prop := Maximal (IsProperFaceOf K P) F

end UWCommons.KleeMinty.ConvexGeometry
