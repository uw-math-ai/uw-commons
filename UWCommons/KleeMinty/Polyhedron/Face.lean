module

public import UWCommons.KleeMinty.Polyhedron
import Mathlib.Order.Minimal
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronFace

/-!
# Faces of finite polyhedra over ordered fields

For the corresponding characterization over the reals, see
Tau Ceti's `IsExtreme.eq_setOf_active`.
-/

public section

open Set

namespace UWCommons.KleeMinty.ConvexGeometry

/-- A nonempty convex face of a finite polyhedron is defined by the constraints
active at one of its points. This ordered-field version uses Tau Ceti's
local slack estimate and a point with minimal active set in the face. -/
theorem exists_eq_polyhedron_inter_activeSet
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {F : Set E}
    (hF : F.Nonempty) (hc : Convex 𝕜 F) (he : IsExtreme 𝕜 (TauCeti.polyhedron f c) F) :
    ∃ x ∈ F, F = tightFace f c (TauCeti.activeSet f c x) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let active (x : E) : Finset ι :=
    Finset.univ.filter fun j => j ∈ TauCeti.activeSet f c x
  have hactive {x : E} {j : ι} : j ∈ active x ↔ j ∈ TauCeti.activeSet f c x := by
    simp [active]
  obtain ⟨x, hx⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ F) active hF
  refine ⟨x, hx.1, Subset.antisymm ?_ (tightFace_subset_of_mem_isExtreme he hx.1)⟩
  intro y hy
  let : Invertible (2 : 𝕜) := invertibleOfNonzero two_ne_zero
  let m := midpoint 𝕜 x y
  have hm : m ∈ F := hc.midpoint_mem hx.1 hy
  have hseg : m ∈ openSegment 𝕜 x y := midpoint_mem_openSegment x y
  have hsub (j : ι) (hj : j ∈ active m) : j ∈ active x ∧ j ∈ active y := by
    obtain ⟨hl, hr⟩ := TauCeti.mem_activeSet_of_mem_openSegment (he.subset hx.1)
      (he.subset hy) hseg (hactive.mp hj)
    exact ⟨hactive.mpr hl, hactive.mpr hr⟩
  have hmin := hx.le_of_le hm (show active m ⊆ active x from fun j hj => (hsub j hj).1)
  exact ⟨he.subset hy, fun j hj => hactive.mp (hsub j (hmin (hactive.mpr hj))).2⟩

end UWCommons.KleeMinty.ConvexGeometry
