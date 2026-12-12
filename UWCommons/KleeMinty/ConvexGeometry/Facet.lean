module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.Minimal

/-! # Proper faces and facets -/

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

/-- A facet is a nonempty proper face of relative affine codimension one. -/
@[expose] def IsFacetOf (K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K]
    [AddCommGroup E] [Module K E] [Module.Finite K E] (P F : Set E) : Prop :=
  IsProperFaceOf K P F ∧
    Module.finrank K (affineSpan K F).direction + 1 = Module.finrank K (affineSpan K P).direction

end UWCommons.KleeMinty.ConvexGeometry
