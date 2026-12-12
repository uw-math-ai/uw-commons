module

public import UWCommons.KleeMinty.ConvexGeometry.Face
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Facets -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

variable {E : Type*}

/-- A facet is a nonempty proper face of relative affine codimension one. -/
@[expose] def IsFacetOf (K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K]
    [AddCommGroup E] [Module K E] (P : Set E) [Module.Finite K (affineSpan K P).direction]
    (F : Set E) : Prop :=
  IsProperFaceOf K P F ∧
    Module.finrank K (affineSpan K F).direction + 1 = Module.finrank K (affineSpan K P).direction

end UWCommons.KleeMinty.ConvexGeometry
