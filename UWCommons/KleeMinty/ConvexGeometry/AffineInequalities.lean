module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.LinearAlgebra.Pi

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
  rw [show (facetVar u).linear z = facetVar u z - facetVar u 0 from
    congrFun (facetVar u).decomp' z,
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
  rw [TauCeti.mem_activeSet, show (facetVar u).linear z = facetVar u z - facetVar u 0 from
    congrFun (facetVar u).decomp' z,
    sub_eq_iff_eq_add, neg_add_cancel]

/-- At a vertex, the linear parts of the vanishing inequalities have trivial
common kernel, so evaluating them gives an injective linear map. -/
theorem activeLinear_injective [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {x : E} (hx : x ∈ P.extremePoints K) :
    Function.Injective (LinearMap.pi fun u : {u : ι // facetVar u x = 0} => (facetVar u).linear) := by
  rw [eq_affine_polyhedron hP, TauCeti.mem_extremePoints_polyhedron_iff] at hx
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro w hw
  exact hx.2 w fun u hu => congrFun (LinearMap.mem_ker.mp hw) ⟨u, mem_affine_activeSet_iff.mp hu⟩

/-- The vanishing inequalities at a vertex determine that vertex in the
whole ambient space. -/
theorem eq_of_extreme_of_vanishing_subset [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {x y : E} (hx : x ∈ P.extremePoints K)
    (hxy : ∀ u, facetVar u x = 0 → facetVar u y = 0) : y = x := by
  apply sub_eq_zero.mp
  apply activeLinear_injective hP hx
  funext u
  simpa only [LinearMap.pi_apply, map_zero, vsub_eq_sub, u.property, hxy u.val u.property, sub_zero] using
    (facetVar u.val).linear_apply_vsub y x

/-- The set of vanishing affine inequalities identifies a vertex of a finitely
presented region. -/
theorem injOn_vanishingSets [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    Set.InjOn (fun x => {u | facetVar u x = 0}) (P.extremePoints K) := by
  intro x hx y _ hxy
  symm
  apply eq_of_extreme_of_vanishing_subset hP hx
  intro u hu
  change {v | facetVar v x = 0} = {v | facetVar v y = 0} at hxy
  change u ∈ {v | facetVar v y = 0}
  rw [← hxy]
  exact hu

end UWCommons.ConvexGeometry
