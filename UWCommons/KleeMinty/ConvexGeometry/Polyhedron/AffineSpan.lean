module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import UWCommons.KleeMinty.ConvexGeometry.Polyhedron

/-!
# Affine span cut out by active constraints

The affine span of the smallest face containing a point has direction given by
the common kernel of the constraints active at that point. The ordered-field
proof uses Tau Ceti's local feasible-move estimate. For a real affine half-space
presentation, see Tau Ceti's `direction_affineSpan_setOf_forall_le` in
`TauCeti.Analysis.Convex.Polyhedron.Direction`.
-/

public section

open Set

namespace UWCommons.ConvexGeometry

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜}

/-- The directions parallel to the hyperplanes with indices in `A`. -/
def activeDirection (f : ι → Module.Dual 𝕜 E) (A : Set ι) : Submodule 𝕜 E :=
  ⨅ j : A, LinearMap.ker (f j.val)

theorem mem_activeDirection {A : Set ι} {v : E} :
    v ∈ activeDirection f A ↔ ∀ j ∈ A, f j v = 0 := by
  simp [activeDirection, Submodule.mem_iInf]

@[simp] theorem activeDirection_empty (f : ι → Module.Dual 𝕜 E) : activeDirection f ∅ = ⊤ := by
  ext v
  simp [mem_activeDirection]

/-- At a feasible point, the direction space of its smallest face is the
common kernel of the active normals. The short feasible move supplied by
Tau Ceti gives every direction in this kernel a nonzero representative in
the face. -/
theorem affineSpan_polyhedron_inter_activeSet [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Finite ι]
    {x : E}
    (hx : x ∈ TauCeti.polyhedron f c) :
    affineSpan 𝕜 (tightFace f c (TauCeti.activeSet f c x)) =
      AffineSubspace.mk' x (activeDirection f (TauCeti.activeSet f c x)) := by
  let F := tightFace f c (TauCeti.activeSet f c x)
  have hxF : x ∈ F := ⟨hx, Subset.rfl⟩
  refine le_antisymm (affineSpan_le.mpr ?_) ?_
  · intro y hy
    change y ∈ AffineSubspace.mk' x (activeDirection f (TauCeti.activeSet f c x))
    rw [AffineSubspace.mem_mk', mem_activeDirection]
    intro j hj
    change f j (y - x) = 0
    rw [map_sub, TauCeti.mem_activeSet.mp (hy.2 hj), TauCeti.mem_activeSet.mp hj, sub_self]
  · intro y hy
    have hv := mem_activeDirection.mp (AffineSubspace.mem_mk'.mp hy)
    change ∀ j ∈ TauCeti.activeSet f c x, f j (y - x) = 0 at hv
    obtain ⟨t, ht, hstep⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (y - x)
    have hz : x + t • (y - x) ∈ F := by
      refine ⟨hstep t (abs_of_pos ht).le (fun j hj => by rw [hv j hj, mul_zero]), ?_⟩
      intro j hj
      rw [TauCeti.mem_activeSet, map_add, map_smul, hv j hj, smul_zero, add_zero]
      exact TauCeti.mem_activeSet.mp hj
    have hspan := (affineSpan 𝕜 F).smul_vsub_vadd_mem t⁻¹
      (subset_affineSpan 𝕜 _ hz) (subset_affineSpan 𝕜 _ hxF) (subset_affineSpan 𝕜 _ hxF)
    change t⁻¹ • ((x + t • (y - x)) - x) + x ∈ affineSpan 𝕜 F at hspan
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel] at hspan

/-- A feasible point with no tight constraint gives a full-dimensional polyhedron. -/
theorem affineSpan_polyhedron_eq_top [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Finite ι] {x : E}
    (hx : x ∈ TauCeti.polyhedron f c) (hactive : TauCeti.activeSet f c x = ∅) :
    affineSpan 𝕜 (TauCeti.polyhedron f c) = ⊤ := by
  simpa only [hactive, tightFace_empty, activeDirection_empty, AffineSubspace.mk'_top] using
    affineSpan_polyhedron_inter_activeSet hx

end UWCommons.ConvexGeometry
