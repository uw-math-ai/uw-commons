module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.Order.Minimal

/-!
# Active constraints of a finite polyhedron

Tau Ceti's local slack estimate gives a short extrapolation along the active
hyperplanes. Over an ordered field this characterizes each nonempty convex face
by the constraints active at a suitable point of the face. For real affine
halfspaces, see Tau Ceti's `IsExtreme.eq_setOf_active` in
`TauCeti.Analysis.Convex.Polyhedron.Face`.
-/

public section

open Set

namespace UWCommons.Polyhedron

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
  have hden : 0 < 1 + t := add_pos zero_lt_one ht
  have hsum : t / (1 + t) + 1 / (1 + t) = 1 := by
    rw [← add_div, add_comm t 1, div_self hden.ne']
  refine ⟨x + t • (x - y), hz, t / (1 + t), 1 / (1 + t), div_pos ht hden,
    div_pos zero_lt_one hden, hsum, ?_⟩
  rw [smul_add, smul_smul, mul_comm (1 / (1 + t)) t, mul_one_div, smul_sub]
  rw [← add_sub_assoc, add_comm ((t / (1 + t)) • y), sub_add_cancel,
    ← add_smul, add_comm (1 / (1 + t)), hsum, one_smul]

/-- A nonempty convex face of a finite polyhedron is defined by the constraints
active at one of its points. This ordered-field version uses Tau Ceti's
local slack estimate and a point with minimal active set in the face. -/
theorem exists_eq_polyhedron_inter_activeSet
    {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {F : Set E}
    (hF : F.Nonempty) (hc : Convex 𝕜 F) (he : IsExtreme 𝕜 (TauCeti.polyhedron f c) F) :
    ∃ x ∈ F, F = {y ∈ TauCeti.polyhedron f c | TauCeti.activeSet f c x ⊆
      TauCeti.activeSet f c y} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let active (x : E) : Finset ι :=
    Finset.univ.filter fun j => j ∈ TauCeti.activeSet f c x
  have hactive {x : E} {j : ι} : j ∈ active x ↔ j ∈ TauCeti.activeSet f c x := by
    simp [active]
  obtain ⟨x, hx⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ F) active hF
  refine ⟨x, hx.1, Subset.antisymm ?_ ?_⟩
  · intro y hy
    let : Invertible (2 : 𝕜) := invertibleOfNonzero (two_ne_zero)
    let m := midpoint 𝕜 x y
    have hm : m ∈ F := hc.midpoint_mem hx.1 hy
    have hseg : m ∈ openSegment 𝕜 x y := midpoint_mem_openSegment x y
    have hsub (j : ι) (hj : j ∈ active m) : j ∈ active x ∧ j ∈ active y := by
      obtain ⟨hl, hr⟩ := TauCeti.mem_activeSet_of_mem_openSegment (he.subset hx.1)
        (he.subset hy) hseg (hactive.mp hj)
      exact ⟨hactive.mpr hl, hactive.mpr hr⟩
    have hmin := hx.le_of_le hm (show active m ⊆ active x from fun j hj => (hsub j hj).1)
    exact ⟨he.subset hy, fun j hj => hactive.mp (hsub j (hmin (hactive.mpr hj))).2⟩
  · intro y hy
    obtain ⟨z, hz, hxseg⟩ := exists_mem_openSegment_of_activeSet_subset (he.subset hx.1) hy.2
    exact he.left_mem_of_mem_openSegment hy.1 hz hx.1 hxseg

end UWCommons.Polyhedron
