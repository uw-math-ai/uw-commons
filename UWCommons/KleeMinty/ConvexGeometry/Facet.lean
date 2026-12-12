module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Minimal

/-! # Proper faces and facets -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

variable {E : Type*} [AddCommGroup E]

/-- A nonempty convex extreme subset distinct from its ambient set. -/
@[expose] def IsProperFaceOf (K : Type*) [Field K] [LinearOrder K] [Module K E]
    (P F : Set E) : Prop :=
  F.Nonempty ∧ Convex K F ∧ IsExtreme K P F ∧ F ≠ P

/-- A facet is a maximal proper face. -/
@[expose] def IsFacetOf (K : Type*) [Field K] [LinearOrder K] [Module K E]
    (P F : Set E) : Prop := Maximal (IsProperFaceOf K P) F

end UWCommons.KleeMinty.ConvexGeometry
