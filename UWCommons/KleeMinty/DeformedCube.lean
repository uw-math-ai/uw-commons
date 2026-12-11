module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Interval.Set.Defs

/-!
# Feasible endpoint points of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970). [Original technical report scan][KleeMinty].
The proceedings version appeared in *Inequalities III* (1972), pp. 159–175.

This formalizes UW Commons milestone **1. Feasible endpoint points** in
`roadmaps/KleeMinty.md`, using its normalized rational model with
`ε = 1 / 4`. The first coordinate lies in `[0, 1]`. Each subsequent
coordinate lies in `[ε * x, 1 - ε * x]`, where `x` is the preceding
coordinate. Each sequence of lower or upper endpoint choices gives a
feasible point, and distinct sequences give distinct points. The definitions
and their coordinate equations in `DeformedCube` take the deformation
parameter `ε` explicitly.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

namespace UWCommons.KleeMinty

namespace DeformedCube

/-- The lower endpoint of the interval following coordinate `x`. -/
@[expose] def lowerEndpoint (ε x : ℚ) : ℚ := ε * x

/-- The upper endpoint of the interval following coordinate `x`. -/
@[expose] def upperEndpoint (ε x : ℚ) : ℚ := 1 - lowerEndpoint ε x

/-- The initial coordinate lies in `[0, 1]` and each subsequent coordinate lies in
`[ε * x, 1 - ε * x]`, where `x` is its predecessor. The empty tuple is feasible. -/
@[expose] def Feasible (ε : ℚ) : {n : ℕ} → (Fin n → ℚ) → Prop
  | 0, _ => True
  | n + 1, x =>
    x 0 ∈ Set.Icc 0 1 ∧
      ∀ i : Fin n, x i.succ ∈
        Set.Icc (lowerEndpoint ε (x i.castSucc)) (upperEndpoint ε (x i.castSucc))

/-- Follow the chosen endpoints from the first coordinate onward. A choice of `false`
selects the lower endpoint and `true` selects the upper endpoint. -/
@[expose] def endpointPoint (ε : ℚ) : {n : ℕ} → (Fin n → Bool) → (Fin n → ℚ)
  | 0, _ => Fin.elim0
  | _ + 1, choices =>
    Fin.induction (if choices 0 then 1 else 0) fun i x =>
      if choices i.succ then upperEndpoint ε x else lowerEndpoint ε x

/-- In dimension zero there are no interval constraints. -/
theorem feasible_zero (ε : ℚ) (x : Fin 0 → ℚ) : Feasible ε x := trivial

/-- In positive dimension feasibility consists of the initial and successive interval bounds. -/
theorem feasible_succ_iff (ε : ℚ) {n : ℕ} {x : Fin (n + 1) → ℚ} :
    Feasible ε x ↔
      x 0 ∈ Set.Icc 0 1 ∧
        ∀ i : Fin n, x i.succ ∈
          Set.Icc (lowerEndpoint ε (x i.castSucc)) (upperEndpoint ε (x i.castSucc)) :=
  Iff.rfl

/-- At the first coordinate the choices give zero and one. -/
@[simp] theorem endpointPoint_zero (ε : ℚ) {n : ℕ} (choices : Fin (n + 1) → Bool) :
    endpointPoint ε choices 0 = if choices 0 then 1 else 0 :=
  rfl

/-- Each subsequent coordinate selects an endpoint of the interval given by its predecessor. -/
@[simp] theorem endpointPoint_succ (ε : ℚ) {n : ℕ} (choices : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPoint ε choices i.succ =
      if choices i.succ then upperEndpoint ε (endpointPoint ε choices i.castSucc)
      else lowerEndpoint ε (endpointPoint ε choices i.castSucc) :=
  rfl

private theorem mem_unitInterval_of_succ_bounds {ε : ℚ} {n : ℕ} {x : Fin (n + 1) → ℚ}
    (hsubset : ∀ y ∈ Set.Icc 0 1,
      Set.Icc (lowerEndpoint ε y) (upperEndpoint ε y) ⊆ Set.Icc 0 1)
    (hzero : x 0 ∈ Set.Icc 0 1)
    (hsucc : ∀ i : Fin n, x i.castSucc ∈ Set.Icc 0 1 →
      x i.succ ∈ Set.Icc (lowerEndpoint ε (x i.castSucc)) (upperEndpoint ε (x i.castSucc)))
    (i : Fin (n + 1)) : x i ∈ Set.Icc 0 1 := by
  induction i using Fin.induction with
  | zero => exact hzero
  | succ i ih => exact hsubset _ ih (hsucc i ih)

end DeformedCube

/-- The lower endpoint of the interval following coordinate `x` at `ε = 1 / 4`. -/
@[expose] def lowerEndpoint (x : ℚ) : ℚ := DeformedCube.lowerEndpoint (1 / 4) x

/-- The upper endpoint of the interval following coordinate `x` at `ε = 1 / 4`. -/
@[expose] def upperEndpoint (x : ℚ) : ℚ := DeformedCube.upperEndpoint (1 / 4) x

/-- Feasibility in the normalized deformed cube at `ε = 1 / 4`. -/
@[expose] def Feasible {n : ℕ} (x : Fin n → ℚ) : Prop :=
  DeformedCube.Feasible (1 / 4) x

/-- In dimension zero there are no interval constraints. -/
theorem feasible_zero (x : Fin 0 → ℚ) : Feasible x :=
  DeformedCube.feasible_zero (1 / 4) x

/-- In positive dimension feasibility consists of the initial and successive interval bounds. -/
theorem feasible_succ_iff {n : ℕ} {x : Fin (n + 1) → ℚ} :
    Feasible x ↔
      x 0 ∈ Set.Icc 0 1 ∧
        ∀ i : Fin n, x i.succ ∈
          Set.Icc (lowerEndpoint (x i.castSucc)) (upperEndpoint (x i.castSucc)) :=
  DeformedCube.feasible_succ_iff (1 / 4)

private theorem endpoint_bounds {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ lowerEndpoint x ∧ lowerEndpoint x < upperEndpoint x ∧ upperEndpoint x ≤ 1 := by
  have hquarter : (0 : ℚ) ≤ 1 / 4 := by decide +kernel
  have hlower : 0 ≤ lowerEndpoint x := mul_nonneg hquarter hx.1
  refine ⟨hlower, ?_, sub_le_self 1 hlower⟩
  have hle : lowerEndpoint x ≤ 1 / 4 := by
    simpa only [lowerEndpoint, DeformedCube.lowerEndpoint, mul_one] using
      mul_le_mul_of_nonneg_left hx.2 hquarter
  calc
    lowerEndpoint x ≤ 1 / 4 := hle
    _ < 1 - 1 / 4 := by decide +kernel
    _ ≤ upperEndpoint x := sub_le_sub_left hle 1

/-- For a predecessor in `[0, 1]`, the lower endpoint is strictly below the upper endpoint. -/
theorem lowerEndpoint_lt_upperEndpoint {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    lowerEndpoint x < upperEndpoint x :=
  (endpoint_bounds hx).2.1

private theorem succ_interval_subset_unitInterval (x : ℚ) (hx : x ∈ Set.Icc 0 1) :
    Set.Icc (lowerEndpoint x) (upperEndpoint x) ⊆ Set.Icc 0 1 := by
  obtain ⟨hlower, _, hupper⟩ := endpoint_bounds hx
  intro y hy
  exact ⟨hlower.trans hy.1, hy.2.trans hupper⟩

/-- Every coordinate of a feasible point lies in `[0, 1]`. -/
theorem Feasible.mem_unitInterval {n : ℕ} {x : Fin n → ℚ} (hx : Feasible x) (i : Fin n) :
    x i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨hzero, hsucc⟩ := feasible_succ_iff.mp hx
    exact DeformedCube.mem_unitInterval_of_succ_bounds (ε := 1 / 4)
      succ_interval_subset_unitInterval hzero (fun j _ => hsucc j) i

/-- The point given by `choices` in the normalized deformed cube at `ε = 1 / 4`.
A choice of `false` selects the lower endpoint and `true` selects the upper endpoint. -/
@[expose] def endpointPoint {n : ℕ} (choices : Fin n → Bool) : Fin n → ℚ :=
  DeformedCube.endpointPoint (1 / 4) choices

/-- At the first coordinate the choices give zero and one. -/
@[simp] theorem endpointPoint_zero {n : ℕ} (choices : Fin (n + 1) → Bool) :
    endpointPoint choices 0 = if choices 0 then 1 else 0 :=
  DeformedCube.endpointPoint_zero (1 / 4) choices

/-- Each subsequent coordinate selects an endpoint of the interval given by its predecessor. -/
@[simp] theorem endpointPoint_succ {n : ℕ} (choices : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPoint choices i.succ =
      if choices i.succ then upperEndpoint (endpointPoint choices i.castSucc)
      else lowerEndpoint (endpointPoint choices i.castSucc) :=
  DeformedCube.endpointPoint_succ (1 / 4) choices i

private theorem endpointPoint_mem_succ_interval {n : ℕ} (choices : Fin (n + 1) → Bool)
    (i : Fin n) (h : endpointPoint choices i.castSucc ∈ Set.Icc 0 1) :
    endpointPoint choices i.succ ∈ Set.Icc (lowerEndpoint (endpointPoint choices i.castSucc))
      (upperEndpoint (endpointPoint choices i.castSucc)) := by
  have hle := (lowerEndpoint_lt_upperEndpoint h).le
  rw [endpointPoint_succ]
  cases choices i.succ with
  | false => exact ⟨le_rfl, hle⟩
  | true => exact ⟨hle, le_rfl⟩

/-- Every coordinate of an endpoint point lies in the unit interval. -/
theorem endpointPoint_mem_unitInterval {n : ℕ} (choices : Fin n → Bool) (i : Fin n) :
    endpointPoint choices i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine DeformedCube.mem_unitInterval_of_succ_bounds (ε := 1 / 4)
      succ_interval_subset_unitInterval ?_ (endpointPoint_mem_succ_interval choices) i
    rw [endpointPoint_zero]
    cases choices 0 <;> simp

/-- Every endpoint-choice sequence gives a feasible point. -/
theorem endpointPoint_feasible {n : ℕ} (choices : Fin n → Bool) :
    Feasible (endpointPoint choices) := by
  cases n with
  | zero => exact feasible_zero _
  | succ n =>
    exact feasible_succ_iff.mpr
      ⟨endpointPoint_mem_unitInterval choices 0,
        fun i => endpointPoint_mem_succ_interval choices i
          (endpointPoint_mem_unitInterval choices i.castSucc)⟩

private theorem endpoint_choice_injective {lower upper : ℚ} (h : lower < upper) :
    Function.Injective (fun b : Bool => if b then upper else lower) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (h.ne hab).elim
  · exact (h.ne' hab).elim
  · rfl

/-- Equal endpoint points determine equal choices, coordinate by coordinate. -/
theorem endpointPoint_injective (n : ℕ) :
    Function.Injective (endpointPoint (n := n)) := by
  intro a b h
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      apply endpoint_choice_injective (by decide : (0 : ℚ) < 1)
      simpa only [endpointPoint_zero] using congrFun h 0
    | succ i =>
      have hprev := congrFun h i.castSucc
      have hnext := congrFun h i.succ
      rw [endpointPoint_succ, endpointPoint_succ, ← hprev] at hnext
      have hlt := lowerEndpoint_lt_upperEndpoint (endpointPoint_mem_unitInterval a i.castSucc)
      exact endpoint_choice_injective hlt hnext

/-- Upper, lower, upper choices in dimension three give `(1, 1/4, 15/16)`. -/
example :
    let x := endpointPoint (fun i : Fin 3 => i != 1)
    Feasible x ∧ x 0 = 1 ∧ x 1 = 1 / 4 ∧ x 2 = 15 / 16 :=
  ⟨endpointPoint_feasible _, by decide, by decide +kernel, by decide +kernel⟩

end UWCommons.KleeMinty
