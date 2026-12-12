module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import UWCommons.KleeMinty.FaceDimension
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
