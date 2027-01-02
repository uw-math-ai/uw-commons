module

public import UWCommons.KleeMinty.ConvexGeometry.Polyhedron.AffineSpan

/-! Public compatibility import for affine-span lemmas on active
polyhedron faces. The declarations are provided by
`UWCommons.KleeMinty.ConvexGeometry.Polyhedron.AffineSpan`. -/

public section

namespace UWCommons.KleeMinty.Polyhedron

/-- Compatibility alias for the active-constraint affine span theorem. -/
theorem affineSpan_polyhedron_inter_activeSet_compat
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E}
    (hx : x ∈ TauCeti.polyhedron f c) :
    affineSpan 𝕜 (UWCommons.ConvexGeometry.tightFace f c (TauCeti.activeSet f c x)) =
      AffineSubspace.mk' x (UWCommons.ConvexGeometry.activeDirection f (TauCeti.activeSet f c x)) :=
  UWCommons.ConvexGeometry.affineSpan_polyhedron_inter_activeSet hx

end UWCommons.KleeMinty.Polyhedron
