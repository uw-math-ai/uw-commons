module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import UWCommons.KleeMinty.ConvexGeometry.Facet

/-! # Facets of real polytopes -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

/-- The codimension-one face predicates agree on real polytopes. -/
theorem isFacetOf_iff_isFacet {d : ℕ} {P F : Set (Fin d → ℝ)} (hP : Convex.IsPolytope P) :
    IsFacetOf ℝ P F ↔ Convex.IsFacet P F := by
  rw [IsFacetOf, IsProperFaceOf, Convex.isFacet_iff, hP.isFace_iff_convex_and_isExtreme]
  simp only [Convex.affineDim_eq_finrank_direction_affineSpan]
  tauto

end UWCommons.KleeMinty.ConvexGeometry
