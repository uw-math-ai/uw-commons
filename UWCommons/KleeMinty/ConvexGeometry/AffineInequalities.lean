module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-! # Regions defined by affine inequalities -/

public section

namespace UWCommons.ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {P : Set E} {facetVar : ι → E →ᵃ[K] K}

omit [IsStrictOrderedRing K] in
/-- Evaluating the affine inequalities identifies their feasible image with
the part of the affine range in the nonnegative orthant. -/
theorem affineMap_pi_image_eq_nonnegative
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    let lift := AffineMap.pi facetVar
    lift '' P = {p ∈ lift.range | 0 ≤ p} := by
  let lift := AffineMap.pi facetVar
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨lift.mem_range_self x, (hP x).mp hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, (hP x).mpr hx, rfl⟩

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

/-- For a region defined by finitely many affine inequalities, the existence of
an extreme point makes the tuple of inequality variables an affine embedding.
The feasible image is the nonnegative part of its affine range. -/
theorem affineMap_pi_standardForm [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {a : E} (ha : a ∈ P.extremePoints K) :
    let lift := AffineMap.pi facetVar
    Function.Injective lift ∧ Module.finrank K lift.range.direction = Module.finrank K E ∧
      lift '' P = {p ∈ lift.range | 0 ≤ p} := by
  let lift := AffineMap.pi facetVar
  have hlinear : Function.Injective lift.linear := by
    intro x y hxy
    apply activeLinear_injective hP ha
    exact funext fun u => congr_fun hxy u.val
  refine ⟨lift.linear_injective_iff.mp hlinear, ?_, affineMap_pi_image_eq_nonnegative hP⟩
  rw [lift.direction_range_eq_range_linear, LinearMap.finrank_range_of_inj hlinear]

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
