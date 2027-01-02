module

public import UWCommons.KleeMinty.ConvexGeometry.Polyhedron.Face

/-! Public compatibility import for polyhedron face lemmas. The declarations
are provided by `UWCommons.KleeMinty.ConvexGeometry.Polyhedron.Face`. -/

public section

namespace UWCommons.KleeMinty.Polyhedron

/-- Compatibility alias for the finite-polyhedron active-face theorem. -/
theorem exists_eq_polyhedron_inter_activeSet_compat
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {F : Set E}
    (hF : F.Nonempty) (hc : Convex 𝕜 F)
    (he : IsExtreme 𝕜 (TauCeti.polyhedron f c) F) :
    ∃ x ∈ F, F = UWCommons.ConvexGeometry.tightFace f c (TauCeti.activeSet f c x) :=
  UWCommons.ConvexGeometry.exists_eq_polyhedron_inter_activeSet hF hc he

end UWCommons.KleeMinty.Polyhedron
