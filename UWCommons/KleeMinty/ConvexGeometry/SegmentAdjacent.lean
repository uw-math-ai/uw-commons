module

public import Mathlib.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Extreme

/-! # Adjacency by segment faces -/

public section

namespace UWCommons.KleeMinty.ConvexGeometry

variable {K E : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]

/-- Two points are joined by an edge of `P` when their segment is a
nondegenerate face. Convexity of the segment is automatic. -/
@[expose] def SegmentAdjacent (K : Type*) [Field K] [LinearOrder K]
    [Module K E] (P : Set E) (x y : E) : Prop :=
  x ≠ y ∧ IsExtreme K P (segment K x y)

theorem SegmentAdjacent.symm {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    SegmentAdjacent K P y x :=
  ⟨h.1.symm, segment_symm K x y ▸ h.2⟩

variable [IsStrictOrderedRing K] in
private theorem left_mem_extremePoints_segment {x y : E} (hxy : x ≠ y) :
    x ∈ (segment K x y).extremePoints K := by
  have h := (affineIndependent_of_ne K hxy).isExtreme_convexHull ({0} : Set (Fin 2))
  rw [Matrix.range_cons_cons_empty, convexHull_pair, Set.image_singleton, Matrix.cons_val_zero,
    convexHull_singleton] at h
  exact isExtreme_singleton.mp h

variable [IsStrictOrderedRing K] in
/-- Both endpoints of a segment face are extreme points of the ambient set. -/
theorem SegmentAdjacent.mem_extremePoints {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    x ∈ P.extremePoints K ∧ y ∈ P.extremePoints K :=
  ⟨h.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1),
    h.symm.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1.symm)⟩

end UWCommons.KleeMinty.ConvexGeometry
