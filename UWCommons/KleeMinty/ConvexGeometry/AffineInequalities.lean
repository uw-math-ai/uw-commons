module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.ConvexGeometry.PolyhedronFace

/-! # Regions defined by affine inequalities -/

public section

namespace UWCommons.ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {P : Set E} {facetVar : ι → E →ᵃ[K] K}

private theorem mem_affine_polyhedron_iff (z : E) :
    z ∈ TauCeti.polyhedron (fun u => (facetVar u).linear) (fun u => -facetVar u 0) ↔
      ∀ u, 0 ≤ facetVar u z := by
  rw [TauCeti.mem_polyhedron]
  refine forall_congr' fun u => ?_
  rw [show (facetVar u).linear z = facetVar u z - facetVar u 0 by
    simpa only [vsub_eq_sub, sub_zero] using (facetVar u).linear_apply_vsub z 0,
    le_sub_iff_add_le, neg_add_cancel]

/-- Express affine nonnegativity constraints as linear half-spaces. -/
theorem eq_affine_polyhedron
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    P = TauCeti.polyhedron (fun u => (facetVar u).linear) (fun u => -facetVar u 0) :=
  Set.ext fun z => (hP z).trans (mem_affine_polyhedron_iff z).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An affine inequality is active exactly when its variable vanishes. -/
theorem mem_affine_activeSet_iff {z : E} {u : ι} :
    u ∈ TauCeti.activeSet (fun u => (facetVar u).linear) (fun u => -facetVar u 0) z ↔
      facetVar u z = 0 := by
  rw [TauCeti.mem_activeSet, show (facetVar u).linear z = facetVar u z - facetVar u 0 by
    simpa only [vsub_eq_sub, sub_zero] using (facetVar u).linear_apply_vsub z 0,
    sub_eq_iff_eq_add, neg_add_cancel]

/-- The vanishing inequalities at a vertex determine that vertex. If another
feasible point satisfies the same equalities, a short extrapolation would put
the vertex strictly between two feasible points. -/
theorem eq_of_extreme_of_vanishing_subset [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {x y : E} (hx : x ∈ P.extremePoints K) (hy : y ∈ P)
    (hxy : ∀ u, facetVar u x = 0 → facetVar u y = 0) : y = x := by
  have hregion := eq_affine_polyhedron hP
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_activeSet_subset
    (hregion ▸ hx.1) (fun u hu => mem_affine_activeSet_iff.mpr (hxy u (mem_affine_activeSet_iff.mp hu)))
  exact hx.2 hy (hregion.symm ▸ hz) hseg

/-- The set of vanishing affine inequalities identifies a vertex of a finitely
presented region. -/
theorem injOn_vanishingSets [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    Set.InjOn (fun x => {u | facetVar u x = 0}) (P.extremePoints K) := by
  intro x hx y hy hxy
  symm
  apply eq_of_extreme_of_vanishing_subset hP hx hy.1
  intro u hu
  change {v | facetVar v x = 0} = {v | facetVar v y = 0} at hxy
  change u ∈ {v | facetVar v y = 0}
  rw [← hxy]
  exact hu

end UWCommons.ConvexGeometry
