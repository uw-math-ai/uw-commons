module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import UWCommons.KleeMinty.ConvexGeometry.Facet

/-! # Facets of real polytopes -/

public section

namespace UWCommons.ConvexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E}

/-- The convex face order of a real polytope agrees with PaperLib's exposed-face order. -/
def paperLib_faceOrderIso (hP : Convex.IsPolytope P) :
    ConvexFaceOf ℝ P ≃o {F : Set E // Convex.IsFace P F} where
  toEquiv := Equiv.subtypeEquivRight fun _ => hP.isFace_iff_convex_and_isExtreme.symm
  map_rel_iff' := Iff.rfl

@[simp] theorem paperLib_faceOrderIso_apply (hP : Convex.IsPolytope P) (F : ConvexFaceOf ℝ P) :
    (paperLib_faceOrderIso hP F).val = F.val := by
  unfold paperLib_faceOrderIso
  rfl

@[simp] theorem paperLib_faceOrderIso_symm_apply (hP : Convex.IsPolytope P)
    (F : {F : Set E // Convex.IsFace P F}) : ((paperLib_faceOrderIso hP).symm F).val = F.val := by
  unfold paperLib_faceOrderIso
  rfl

/-- The codimension-one face predicates agree on real polytopes. -/
theorem isFacetOf_iff_isFacet (hP : Convex.IsPolytope P) :
    IsFacetOf ℝ P F ↔ Convex.IsFacet P F := by
  rw [IsFacetOf, IsProperFaceOf, Convex.isFacet_iff, hP.isFace_iff_convex_and_isExtreme]
  simp only [Convex.affineDim_eq_finrank_direction_affineSpan]
  tauto

end UWCommons.ConvexGeometry
