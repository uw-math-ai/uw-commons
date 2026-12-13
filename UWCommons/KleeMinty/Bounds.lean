module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
public import UWCommons.KleeMinty.DeformedCube
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Uniform coordinate bounds for the Klee–Minty deformed cube

The first lower bound is zero, and each subsequent lower bound is a linear
functional of the preceding coordinate. This gives a uniform interval
description of feasibility in every dimension.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- The lower endpoint at a coordinate, as a linear functional of the point. -/
def lowerBound (ε : K) : {n : ℕ} → Fin n → Module.Dual K (Fin n → K)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases 0 (fun j => ε • LinearMap.proj j.castSucc) i

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The first coordinate has lower endpoint zero. -/
@[simp] theorem lowerBound_zero (x : Fin (n + 1) → K) : lowerBound ε 0 x = 0 := by
  simp only [lowerBound, Fin.cases_zero, LinearMap.zero_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The lower endpoint at a successor depends on its predecessor. -/
@[simp] theorem lowerBound_succ (x : Fin (n + 1) → K) (i : Fin n) :
    lowerBound ε i.succ x = lowerEndpointOver ε (x i.castSucc) := by
  simp only [lowerBound, Fin.cases_succ, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    lowerEndpointOver]

omit [IsStrictOrderedRing K] in
/-- The interval characterization, with the same form for every coordinate. -/
theorem feasible_iff_bounds {x : Fin n → K} :
    FeasibleOver ε x ↔ ∀ i, x i ∈ Icc (lowerBound ε i x) (1 - lowerBound ε i x) := by
  cases n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => feasibleOver_zero ε x⟩
  | succ n =>
    simp only [Fin.forall_fin_succ, feasibleOver_succ_iff, lowerBound_zero, lowerBound_succ,
      sub_zero, upperEndpointOver]

omit [IsStrictOrderedRing K] in
/-- At zero deformation, the feasible region is the ordinary unit cube. -/
theorem feasibleSet_zero_eq_Icc (n : ℕ) :
    feasibleSet (0 : K) n = Icc 0 1 := by
  ext x
  rw [mem_feasibleSet, feasible_iff_bounds]
  have hlo (i : Fin n) : lowerBound (0 : K) i x = 0 := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      cases i using Fin.cases with
      | zero => rw [lowerBound_zero]
      | succ i => rw [lowerBound_succ, lowerEndpointOver, zero_mul]
  simp only [hlo, sub_zero, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The bounds on coordinates in the prefix agree with those in the larger cube. -/
theorem lowerBound_castSucc (x : Fin (n + 1) → K) (i : Fin n) :
    lowerBound ε i.castSucc x = lowerBound ε i (Fin.init x) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, lowerBound_zero, lowerBound_zero]
    | succ i => rw [Fin.castSucc_succ, lowerBound_succ, lowerBound_succ, Fin.init]

omit [IsStrictOrderedRing K] in
/-- Removing the final coordinate preserves feasibility. -/
theorem FeasibleOver.init {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) : FeasibleOver ε (Fin.init x) := by
  rw [feasible_iff_bounds] at hx ⊢
  intro i
  simpa only [← lowerBound_castSucc, Fin.init] using hx i.castSucc

/-- Each feasible coordinate has distinct lower and upper bounds. -/
theorem lowerBound_lt_upperBound (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → K} (hx : FeasibleOver ε x) (i : Fin n) :
    lowerBound ε i x < 1 - lowerBound ε i x := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp only [lowerBound_zero, sub_zero, zero_lt_one]
    | succ j =>
      simpa only [lowerBound_succ, upperEndpointOver] using
        lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε
          (hx.mem_unitInterval_of_nonneg hε₀ j.castSucc)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each endpoint point satisfies the bound selected at each coordinate. -/
theorem endpointPoint_eq_bound (choices : Fin n → Bool) (i : Fin n) :
    endpointPointOver ε choices i =
      if choices i then 1 - lowerBound ε i (endpointPointOver ε choices)
      else lowerBound ε i (endpointPointOver ε choices) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp only [endpointPointOver_zero, lowerBound_zero, sub_zero]
    | succ i => simp only [endpointPointOver_succ, lowerBound_succ, upperEndpointOver]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Tightness at all the selected bounds determines the endpoint point. -/
theorem eq_endpointPoint_of_eq_bound {x : Fin n → K} (choices : Fin n → Bool)
    (h : ∀ i, x i = if choices i then 1 - lowerBound ε i x else lowerBound ε i x) :
    x = endpointPointOver ε choices := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => rw [h 0, endpointPoint_eq_bound, lowerBound_zero, lowerBound_zero]
    | succ i ih => rw [h i.succ, endpointPoint_eq_bound, lowerBound_succ, lowerBound_succ, ih]

end UWCommons.KleeMinty.DeformedCube
