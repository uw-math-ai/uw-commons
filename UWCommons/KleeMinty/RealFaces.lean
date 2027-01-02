module

public import UWCommons.KleeMinty.ConvexGeometry.RealSegmentAdjacent
public import UWCommons.KleeMinty.ConvexGeometry.RealFacet
public import UWCommons.KleeMinty.FaceDimension
public import UWCommons.KleeMinty.Graph
public import UWCommons.KleeMinty.RealPolytope
public import PaperLib.Analysis.PolyhedralBanach.Skeleton
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Faces of the deformed cube over the reals

For real polytopes, PaperLib identifies exposed faces with convex extreme
subsets. The affine dimension computation for the deformed cube then
identifies its facets and edges in PaperLib's terminology.
-/

public section

open Set UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℝ} {F : Set (Fin n → ℝ)}

/-- The convex extreme subsets of the real feasible region are its exposed faces. -/
theorem paperLib_isFace_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsFace (feasibleSet ε n) F ↔ Convex ℝ F ∧ IsExtreme ℝ (feasibleSet ε n) F :=
  (isPolytope_feasibleSet hε₀ hε.le).isFace_iff_convex_and_isExtreme

private theorem isPolytope_unitCube : Convex.IsPolytope (Icc (0 : Fin n → ℝ) 1) := by
  rw [← feasibleSet_zero_eq_Icc]
  exact isPolytope_feasibleSet le_rfl (by norm_num)

/-- The real cube and its deformation have isomorphic exposed-face orders. -/
noncomputable def paperLib_unitCubeFaceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    {F : Set (Fin n → ℝ) // Convex.IsFace (Icc 0 1) F} ≃o
      {F : Set (Fin n → ℝ) // Convex.IsFace (feasibleSet ε n) F} :=
  (paperLib_faceOrderIso isPolytope_unitCube).symm.trans
    ((unitCubeFaceOrderIso hε₀ hε).trans (paperLib_faceOrderIso (isPolytope_feasibleSet hε₀ hε.le)))

/-- In PaperLib's exposed-face order, corresponding coordinate faces retain
the same prescribed lower and upper bounds. -/
theorem paperLib_unitCubeFaceOrderIso_apply_coordinateFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool)
    (F : {F : Set (Fin n → ℝ) // Convex.IsFace (Icc 0 1) F}) (hF : F.val = coordinateFace 0 a) :
    (paperLib_unitCubeFaceOrderIso hε₀ hε F).val = coordinateFace ε a := by
  simp only [paperLib_unitCubeFaceOrderIso, OrderIso.trans_apply, paperLib_faceOrderIso_apply]
  apply unitCubeFaceOrderIso_apply_coordinateFace hε₀ hε a
  simpa only [paperLib_faceOrderIso_symm_apply] using hF

/-- The segment-face graph over the reals is PaperLib's polytope 1-skeleton. -/
theorem vertexGraph_eq_polytopeGraph (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    vertexGraph ε n = Convex.polytopeGraph (feasibleSet ε n) := by
  ext x y
  rw [vertexGraph_adj]
  change SegmentAdjacent ℝ (feasibleSet ε n) x.val y.val ↔ _
  rw [SegmentAdjacent.isAdjacentVertex_iff
    (isPolytope_feasibleSet hε₀ hε.le), Convex.isAdjacentVertex_iff,
    Convex.polytopeGraph_adj]
  rw [Convex.isEdge_segment_iff]
  simp only [x.property, y.property, true_and]
  constructor
  · rintro ⟨hxy, -, hface⟩
    exact ⟨hxy, hface⟩
  · rintro ⟨hxy, hface⟩
    exact ⟨hxy, hxy, hface⟩

/-- The affine dimension of the feasible region is exactly its ambient dimension. -/
theorem affineDim_feasibleSet (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.affineDim (feasibleSet ε n) = n := by
  rw [Convex.affineDim_eq_finrank_direction_affineSpan,
    affineSpan_feasibleSet_eq_top hε₀ hε, AffineSubspace.direction_top, finrank_top]
  simp

/-- The maximal proper faces used for the ordered-field model are exactly
the exposed codimension-one faces in PaperLib's real polytope API. -/
theorem paperLib_isFacet_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsFacet (feasibleSet ε n) F ↔ IsFacet ε F :=
  (isFacetOf_iff_isFacet (isPolytope_feasibleSet hε₀ hε.le)).symm.trans (isFacetOf_feasibleSet_iff hε₀ hε)

/-- The exposed one-dimensional faces of the real cube are precisely its edge segments. -/
theorem paperLib_isEdge_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsEdge (feasibleSet ε n) F ↔ ∃ x y, Adjacent ε x y ∧ F = segment ℝ x y := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, _, _, rfl, _⟩ :=
      h.extremePoints_eq_pair (isPolytope_feasibleSet hε₀ hε.le)
    exact ⟨x, y, ⟨hxy, ((paperLib_isFace_iff hε₀ hε).mp h.1).2⟩, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact Convex.isEdge_segment_iff.mpr
      ⟨hxy.1, (paperLib_isFace_iff hε₀ hε).mpr ⟨convex_segment x y, hxy.2⟩⟩

end UWCommons.KleeMinty.DeformedCube
