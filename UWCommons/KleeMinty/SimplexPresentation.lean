module

public import UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation

/-!
# Deprecated compatibility import

The generic affine facet-presentation API is exported by
`UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation`. This historical
module path remains as a compatibility import and is deprecated for new code.
-/

public section

namespace UWCommons.KleeMinty

@[deprecated UWCommons.ConvexGeometry.SimplexPresentation (since := "2026-12-31")]
abbrev SimplexPresentation {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E ι : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite ι]
    (P : Set E) (facetVar : ι → E →ᵃ[K] K) : Prop :=
  UWCommons.ConvexGeometry.SimplexPresentation P facetVar

end UWCommons.KleeMinty
