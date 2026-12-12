module

public import PaperLib.Analysis.PolyhedralBanach.Skeleton
public import UWCommons.KleeMinty.FaceDimension
public import UWCommons.KleeMinty.HypercubeGraph
import UWCommons.KleeMinty.Hull

/-!
# Faces of the deformed cube over the reals

For real polytopes, PaperLib identifies exposed faces with convex extreme
subsets. The affine dimension computation for the deformed cube then
identifies its facets and edges in PaperLib's terminology.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℝ} {F : Set (Fin n → ℝ)}

/-- The real feasible region is a convex polytope in PaperLib's sense. -/
theorem isPolytope_feasibleSet (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsPolytope (feasibleSet ε n) := by
  classical
  let h := finite_range (endpointPointOver ε (n := n))
  refine ⟨h.toFinset, ?_⟩
  rw [Finite.coe_toFinset, feasibleSet_eq_convexHull_endpointPoints hε₀ hε]

/-- The convex extreme subsets of the real feasible region are its exposed faces. -/
theorem paperLib_isFace_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsFace (feasibleSet ε n) F ↔ Convex ℝ F ∧ IsExtreme ℝ (feasibleSet ε n) F :=
  (isPolytope_feasibleSet hε₀ hε).isFace_iff_convex_and_isExtreme

/-- Identify the full real face order with PaperLib's exposed-face subtype,
as used in `PaperLib.Combinatorics.OrientedMatroid.ConeFacePoset`. -/
def paperLib_faceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ConvexFaceOf ℝ (feasibleSet ε n) ≃o {F : Set (Fin n → ℝ) // Convex.IsFace (feasibleSet ε n) F} where
  toEquiv := Equiv.subtypeEquivRight fun _ => (paperLib_isFace_iff hε₀ hε).symm
  map_rel_iff' := Iff.rfl

@[simp] theorem paperLib_faceOrderIso_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : ConvexFaceOf ℝ (feasibleSet ε n)) :
    (paperLib_faceOrderIso hε₀ hε F).val = F.val := by
  unfold paperLib_faceOrderIso
  rfl

/-- The real cube and its deformation have isomorphic exposed-face orders. -/
noncomputable def paperLib_unitCubeFaceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    {F : Set (Fin n → ℝ) // Convex.IsFace (Icc 0 1) F} ≃o
      {F : Set (Fin n → ℝ) // Convex.IsFace (feasibleSet ε n) F} :=
  let ordinary : {F : Set (Fin n → ℝ) // Convex.IsFace (Icc 0 1) F} ≃o
      ConvexFaceOf ℝ (Icc (0 : Fin n → ℝ) 1) :=
    { toEquiv := Equiv.subtypeEquivRight fun F => by
        rw [← feasibleSet_zero_eq_Icc]
        exact paperLib_isFace_iff (ε := 0) le_rfl (by norm_num)
      map_rel_iff' := Iff.rfl }
  ordinary.trans ((unitCubeFaceOrderIso hε₀ hε).trans (paperLib_faceOrderIso hε₀ hε))

/-- The segment-face graph over the reals is PaperLib's polytope 1-skeleton. -/
theorem vertexGraph_eq_polytopeGraph (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    vertexGraph ε n = Convex.polytopeGraph (feasibleSet ε n) := by
  ext x y
  rw [vertexGraph_adj, Convex.polytopeGraph_adj, paperLib_isFace_iff hε₀ hε]
  change (x.val ≠ y.val ∧ IsExtreme ℝ (feasibleSet ε n) (segment ℝ x.val y.val)) ↔ _
  simp only [convex_segment (𝕜 := ℝ) x.val y.val, true_and]

/-- The affine dimension of the feasible region is exactly its ambient dimension. -/
theorem affineDim_feasibleSet (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.affineDim (feasibleSet ε n) = n := by
  rw [Convex.affineDim_eq_finrank_direction_affineSpan,
    affineSpan_feasibleSet_eq_top hε₀ hε, AffineSubspace.direction_top, finrank_top]
  simp

/-- The maximal proper faces used for the ordered-field model are exactly
the exposed codimension-one faces in PaperLib's real polytope API. -/
theorem paperLib_isFacet_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsFacet (feasibleSet ε n) F ↔ IsFacet ε F := by
  rw [Convex.isFacet_iff, paperLib_isFace_iff hε₀ hε, affineDim_feasibleSet hε₀ hε,
    Convex.affineDim_eq_finrank_direction_affineSpan]
  refine ⟨fun ⟨hF, hne, _, hdim⟩ => ?_, fun h => ?_⟩
  · exact (isFacet_iff_finrank_direction_add_one hε₀ hε ⟨F, hne, hF⟩).mpr hdim
  · obtain ⟨hne, hconv, hext, hproper⟩ := h.1
    exact ⟨⟨hconv, hext⟩, hne, hproper,
      (isFacet_iff_finrank_direction_add_one hε₀ hε ⟨F, hne, hconv, hext⟩).mp h⟩

/-- The exposed one-dimensional faces of the real cube are precisely its edge segments. -/
theorem paperLib_isEdge_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsEdge (feasibleSet ε n) F ↔ ∃ x y, Adjacent ε x y ∧ F = segment ℝ x y := by
  rw [Convex.isEdge_def, Convex.isKFace_iff, paperLib_isFace_iff hε₀ hε,
    Convex.affineDim_eq_finrank_direction_affineSpan]
  refine ⟨fun ⟨hF, hne, hdim⟩ => ?_, ?_⟩
  · exact (exists_adjacent_segment_iff_finrank_eq_one hε₀ hε ⟨F, hne, hF⟩).mpr hdim
  · rintro ⟨x, y, hxy, rfl⟩
    have hne : (segment ℝ x y).Nonempty := ⟨x, left_mem_segment ℝ x y⟩
    have hconv := convex_segment (𝕜 := ℝ) x y
    exact ⟨⟨hconv, hxy.2⟩, hne,
      (exists_adjacent_segment_iff_finrank_eq_one hε₀ hε ⟨_, hne, hconv, hxy.2⟩).mp
        ⟨x, y, hxy, rfl⟩⟩

end UWCommons.KleeMinty.DeformedCube
