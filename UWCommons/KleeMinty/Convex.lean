module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import UWCommons.KleeMinty.DeformedCube

/-!
# Half-space description of the Klee–Minty deformed cube

The interval constraints in `DeformedCube` are affine inequalities. This module
gives their finite half-space presentation and proves convexity of the feasible set.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- The lower endpoint at a coordinate, as a linear functional of the point. -/
def lowerBound (ε : ℚ) : {n : ℕ} → Fin n → Module.Dual ℚ (Fin n → ℚ)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases 0 (fun j => ε • LinearMap.proj j.castSucc) i

/-- The first coordinate has lower endpoint zero. -/
@[simp] theorem lowerBound_zero (x : Fin (n + 1) → ℚ) : lowerBound ε 0 x = 0 := by
  simp only [lowerBound, Fin.cases_zero, LinearMap.zero_apply]

/-- The lower endpoint at a successor depends on its predecessor. -/
@[simp] theorem lowerBound_succ (x : Fin (n + 1) → ℚ) (i : Fin n) :
    lowerBound ε i.succ x = lowerEndpoint ε (x i.castSucc) := by
  simp only [lowerBound, Fin.cases_succ, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    lowerEndpoint]

/-- The interval characterization, with the same form for every coordinate. -/
theorem feasible_iff_bounds {x : Fin n → ℚ} :
    Feasible ε x ↔ ∀ i, x i ∈ Icc (lowerBound ε i x) (1 - lowerBound ε i x) := by
  cases n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => feasible_zero ε x⟩
  | succ n =>
    simp only [Fin.forall_fin_succ, feasible_succ_iff, lowerBound_zero, lowerBound_succ,
      sub_zero, upperEndpoint]

/-- The normal of the lower (`false`) or upper (`true`) bound of a coordinate. -/
def constraintNormal (ε : ℚ) (j : Fin n × Bool) : Module.Dual ℚ (Fin n → ℚ) :=
  if j.2 then -(LinearMap.proj j.1 + lowerBound ε j.1)
  else LinearMap.proj j.1 - lowerBound ε j.1

/-- The right-hand side when the normal is oriented so that feasible values lie above it. -/
def constraintThreshold (j : Fin n × Bool) : ℚ := if j.2 then -1 else 0

/-- The interval constraints are the intersection of two half-spaces per coordinate. -/
theorem feasibleSet_eq_polyhedron :
    feasibleSet ε n = TauCeti.polyhedron (constraintNormal ε) constraintThreshold := by
  ext x
  rw [mem_feasibleSet, feasible_iff_bounds, TauCeti.mem_polyhedron, Prod.forall]
  simp [Bool.forall_bool, mem_Icc, constraintNormal, constraintThreshold, le_sub_iff_add_le]

/-- An active constraint means the coordinate equals its selected endpoint. -/
theorem mem_activeSet_iff_bound {x : Fin n → ℚ} {i : Fin n} {c : Bool} :
    (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x ↔
      x i = if c then 1 - lowerBound ε i x else lowerBound ε i x := by
  cases c with
  | false => simp [TauCeti.mem_activeSet, constraintNormal, constraintThreshold, sub_eq_zero]
  | true =>
    rw [TauCeti.mem_activeSet]
    change (-(LinearMap.proj i + lowerBound ε i) : Module.Dual ℚ _) x = -1 ↔
      x i = 1 - lowerBound ε i x
    rw [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.proj_apply, neg_inj,
      eq_sub_iff_add_eq]

/-- The deformed cube is convex for every value of the deformation parameter. -/
theorem convex_feasibleSet (ε : ℚ) (n : ℕ) : Convex ℚ (feasibleSet ε n) := by
  rw [feasibleSet_eq_polyhedron]
  exact TauCeti.convex_polyhedron

end UWCommons.KleeMinty.DeformedCube
