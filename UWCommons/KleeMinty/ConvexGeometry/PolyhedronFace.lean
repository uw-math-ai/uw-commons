module

public import UWCommons.KleeMinty.Polyhedron

/-!
# Extrapolating in the active hyperplanes

Tau Ceti's local slack estimate gives a short feasible extrapolation away
from any point satisfying the constraints active at the starting point.
-/

public section

open Set

namespace UWCommons.KleeMinty.ConvexGeometry

/-- In a finite intersection of half-spaces, one can extrapolate a short distance from `x`
away from any point `y` satisfying all the equations active at `x`. -/
theorem exists_mem_openSegment_of_activeSet_subset
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x y : E}
    (hx : x ∈ TauCeti.polyhedron f c) (hactive : TauCeti.activeSet f c x ⊆ TauCeti.activeSet f c y) :
    ∃ z ∈ TauCeti.polyhedron f c, x ∈ openSegment 𝕜 y z := by
  obtain ⟨t, ht, hstep⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (x - y)
  have hz := hstep t (abs_of_pos ht).le fun j hj => by
    rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp (hactive hj),
      sub_self, mul_zero]
  have hden : 0 < t + 1 := add_pos ht zero_lt_one
  have hsum : t / (t + 1) + 1 / (t + 1) = 1 := by
    rw [← add_div, div_self hden.ne']
  refine ⟨x + t • (x - y), hz, mem_openSegment_iff_div.mpr ⟨t, 1, ht, zero_lt_one, ?_⟩⟩
  rw [smul_add, smul_smul, mul_comm (1 / (t + 1)) t, mul_one_div, smul_sub,
    ← add_sub_assoc, add_comm ((t / (t + 1)) • y), sub_add_cancel,
    ← add_smul, add_comm (1 / (t + 1)), hsum, one_smul]

/-- Every extreme subset containing a point contains the face cut out by the
constraints active at that point. -/
theorem tightFace_subset_of_mem_isExtreme
    {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] [Finite ι]
    {f : ι → Module.Dual K E} {c : ι → K} {F : Set E} {x : E}
    (hF : IsExtreme K (TauCeti.polyhedron f c) F) (hx : x ∈ F) :
    tightFace f c (TauCeti.activeSet f c x) ⊆ F := by
  intro y hy
  obtain ⟨z, hz, hxseg⟩ := exists_mem_openSegment_of_activeSet_subset (hF.subset hx) hy.2
  exact hF.left_mem_of_mem_openSegment hy.1 hz hx hxseg

end UWCommons.KleeMinty.ConvexGeometry
