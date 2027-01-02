module

public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
public import PaperLib.Analysis.PolyhedralBanach.PolytopeSkeleton
public import PaperLib.Analysis.PolyhedralBanach.Skeleton

/-!
# Real segment adjacency

The generic `SegmentAdjacent` predicate is defined independently of PaperLib.
This real-specific bridge identifies it with PaperLib's vertex adjacency for a
finite-dimensional real polytope.

The endpoint-extremality argument in the generic module is adapted from
`Convex.left_mem_extremePoints_segment` in
`PaperLib/Analysis/PolyhedralBanach/Skeleton.lean`, FormalPapers revision
`e40841e338ca701766205118b02a9f4339ceef94`, under its Apache-2.0 license.
-/

public section

namespace UWCommons.ConvexGeometry

/-- Over a finite-dimensional real space, segment-face adjacency is PaperLib's
vertex adjacency. -/
theorem SegmentAdjacent.isAdjacentVertex_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {x y : E}
    (hP : Convex.IsPolytope P) :
    SegmentAdjacent ℝ P x y ↔ Convex.IsAdjacentVertex P x y := by
  rw [Convex.isAdjacentVertex_iff]
  constructor
  · intro h
    have hface : Convex.IsFace P (segment ℝ x y) :=
      (hP.isFace_iff_isExtreme (convex_segment x y)).mpr h.2
    exact ⟨h.mem_extremePoints.1, h.mem_extremePoints.2, h.1,
      Convex.isEdge_segment_iff.mpr ⟨h.1, hface⟩⟩
  · rintro ⟨hx, hy, hxy, hface⟩
    exact ⟨hxy, (hP.isFace_iff_isExtreme (convex_segment x y)).mp
      (Convex.isEdge_segment_iff.mp hface).2⟩

end UWCommons.ConvexGeometry
