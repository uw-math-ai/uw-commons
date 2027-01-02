module

public import Mathlib.Analysis.Convex.Extreme
public import PaperLib.Analysis.PolyhedralBanach.PolytopeSkeleton
public import PaperLib.Analysis.PolyhedralBanach.Skeleton

/- `Convex.isEdge_segment_iff` from PaperLib's Skeleton module identifies
   the segment-face relation used by `SegmentAdjacent.isAdjacentVertex_iff`.
   The private endpoint-extremality argument below is adapted from
   `Convex.left_mem_extremePoints_segment` in
   `PaperLib/Analysis/PolyhedralBanach/Skeleton.lean`, FormalPapers revision
   `e40841e338ca701766205118b02a9f4339ceef94`, under its Apache-2.0 license. -/

/-! # Adjacency by segment faces -/

public section

namespace UWCommons.ConvexGeometry

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]

/-- Two points are joined by an edge of `P` when their segment is a
nondegenerate face. Convexity of the segment is automatic. -/
@[expose] def SegmentAdjacent (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Module K E] (P : Set E) (x y : E) : Prop :=
  x ≠ y ∧ IsExtreme K P (segment K x y)

theorem SegmentAdjacent.symm {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    SegmentAdjacent K P y x :=
  ⟨h.1.symm, segment_symm K x y ▸ h.2⟩

private theorem left_mem_extremePoints_segment {x y : E} (hxy : x ≠ y) :
    x ∈ (segment K x y).extremePoints K := by
  refine mem_extremePoints_iff_left.mpr ⟨left_mem_segment K x y, ?_⟩
  intro a ha b hb hx
  obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ := ha
  obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩ := hb
  obtain ⟨α, β, hα, hβ, hαβ, hmix⟩ := hx
  have hsum_s : α * s₁ + β * s₂ = 1 - (α * t₁ + β * t₂) := by
    nlinarith
  have hlin : α • (s₁ • x + t₁ • y) + β • (s₂ • x + t₂ • y) =
      x + (α * t₁ + β * t₂) • (y - x) := by
    calc
      α • (s₁ • x + t₁ • y) + β • (s₂ • x + t₂ • y) =
          (α * s₁ + β * s₂) • x + (α * t₁ + β * t₂) • y := by
            simp only [smul_add, smul_smul, add_smul]
            abel
      _ = (1 - (α * t₁ + β * t₂)) • x + (α * t₁ + β * t₂) • y := by
        rw [hsum_s]
      _ = x + (α * t₁ + β * t₂) • (y - x) := by
        simp only [sub_smul, smul_sub, one_smul]
        abel
  have hcomb : (α * t₁ + β * t₂) • (y - x) = 0 := by
    rw [hlin] at hmix
    simpa [add_eq_left] using hmix
  have hcoeff : α * t₁ + β * t₂ = 0 :=
    (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr (Ne.symm hxy))
  have ht₁0 : t₁ = 0 := by nlinarith
  have hs₁1 : s₁ = 1 := by linarith
  simp [ht₁0, hs₁1]

/-- Both endpoints of a segment face are extreme points of the ambient set. -/
theorem SegmentAdjacent.mem_extremePoints {P : Set E} {x y : E} (h : SegmentAdjacent K P x y) :
    x ∈ P.extremePoints K ∧ y ∈ P.extremePoints K :=
  ⟨h.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1),
    h.symm.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment h.1.symm)⟩

/-- Over a finite-dimensional real space, segment-face adjacency is PaperLib's vertex adjacency. -/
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
