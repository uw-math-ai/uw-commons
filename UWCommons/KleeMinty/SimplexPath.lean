module

public import UWCommons.KleeMinty.ConvexGeometry.SimplexPath

/-!
# Deprecated compatibility import

The generic simplex-path definitions and theorems are exported by
`UWCommons.KleeMinty.ConvexGeometry.SimplexPath`. This historical module path
remains as a compatibility import and is deprecated for new code.
-/

public section

namespace UWCommons.KleeMinty

@[deprecated UWCommons.ConvexGeometry.SimplexPath (since := "2026-12-31")]
abbrev SimplexPath {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E ι : Type*} [AddCommGroup E] [Module K E] {length : ℕ}
    (P : Set E) (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop :=
  UWCommons.ConvexGeometry.SimplexPath P objective facetVar path

@[deprecated UWCommons.ConvexGeometry.GeometricSimplexPath (since := "2026-12-31")]
abbrev GeometricSimplexPath {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E ι : Type*} [AddCommGroup E] [Module K E] {length : ℕ}
    (P : Set E) (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop :=
  UWCommons.ConvexGeometry.GeometricSimplexPath P objective facetVar path

end UWCommons.KleeMinty
