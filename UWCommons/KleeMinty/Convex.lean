module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.Bounds
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronFace

/-!
# Half-space description of the Klee–Minty deformed cube

The uniform interval constraints in `Bounds` are affine inequalities. This module
gives their finite half-space presentation and proves convexity of the feasible set.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- The normal of the lower (`false`) or upper (`true`) bound of a coordinate. -/
def constraintNormal (ε : K) (j : Fin n × Bool) : Module.Dual K (Fin n → K) :=
  if j.2 then -(LinearMap.proj j.1 + lowerBound ε j.1)
  else LinearMap.proj j.1 - lowerBound ε j.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem constraintNormal_false_apply (i : Fin n) (x : Fin n → K) :
    constraintNormal ε (i, false) x = x i - lowerBound ε i x := by
  simp [constraintNormal]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem constraintNormal_true_apply (i : Fin n) (x : Fin n → K) :
    constraintNormal ε (i, true) x = -(x i + lowerBound ε i x) := by
  simp [constraintNormal]

/-- The right-hand side when the normal is oriented so that feasible values lie above it. -/
def constraintThreshold (j : Fin n × Bool) : K := if j.2 then -1 else 0

/-- The signed slack of an interval inequality, oriented to be nonnegative on the cube. -/
def constraintSlack (ε : K) (j : Fin n × Bool) : (Fin n → K) →ᵃ[K] K :=
  (constraintNormal ε j).toAffineMap - AffineMap.const K (Fin n → K) (constraintThreshold j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem constraintSlack_apply (j : Fin n × Bool) (x : Fin n → K) :
    constraintSlack ε j x = constraintNormal ε j x - (if j.2 then -1 else 0) := by
  unfold constraintSlack constraintThreshold
  rfl

/-- An oriented slack is nonnegative exactly on its defining half-space. -/
theorem constraintSlack_nonneg_iff (j : Fin n × Bool) (x : Fin n → K) :
    0 ≤ constraintSlack ε j x ↔ constraintThreshold j ≤ constraintNormal ε j x := by
  rw [constraintSlack_apply, constraintThreshold, sub_nonneg]

/-- The interval constraints are the intersection of two half-spaces per coordinate. -/
theorem feasibleSet_eq_polyhedron :
    feasibleSet ε n = TauCeti.polyhedron (constraintNormal ε) constraintThreshold := by
  ext x
  rw [mem_feasibleSet, feasible_iff_bounds, TauCeti.mem_polyhedron, Prod.forall]
  simp [Bool.forall_bool, mem_Icc, constraintNormal, constraintThreshold, le_sub_iff_add_le]

/-- A feasible point can be extended away from any point satisfying its active bounds.
This places it in the open segment from that point to a feasible point. -/
theorem exists_mem_openSegment_of_activeBounds_subset {x y : Fin n → K}
    (hx : x ∈ feasibleSet ε n)
    (hy : TauCeti.activeSet (constraintNormal ε) constraintThreshold x ⊆
      TauCeti.activeSet (constraintNormal ε) constraintThreshold y) :
    ∃ z ∈ feasibleSet ε n, x ∈ openSegment K y z := by
  rw [feasibleSet_eq_polyhedron] at hx ⊢
  exact UWCommons.ConvexGeometry.exists_mem_openSegment_of_activeSet_subset hx hy

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An active constraint means the coordinate equals its selected endpoint. -/
theorem mem_activeSet_iff_bound {x : Fin n → K} {i : Fin n} {c : Bool} :
    (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ↔
      x i = if c then 1 - lowerBound ε i x else lowerBound ε i x := by
  cases c with
  | false => simp [TauCeti.mem_activeSet, constraintNormal, constraintThreshold, sub_eq_zero]
  | true =>
    rw [TauCeti.mem_activeSet]
    change (-(LinearMap.proj i + lowerBound ε i) : Module.Dual K _) x = -1 ↔
      x i = 1 - lowerBound ε i x
    rw [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.proj_apply, neg_inj,
      eq_sub_iff_add_eq]

/-- The deformed cube is convex for every value of the deformation parameter. -/
theorem convex_feasibleSet (ε : K) (n : ℕ) : Convex K (feasibleSet ε n) := by
  rw [feasibleSet_eq_polyhedron]
  exact TauCeti.convex_polyhedron

end UWCommons.KleeMinty.DeformedCube
