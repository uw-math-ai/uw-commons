module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Interval.Set.Defs

/-!
# Feasible endpoint points of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970). [Original technical report scan][KleeMinty].
The proceedings version appeared in *Inequalities III* (1972), pp. 159–175.

This formalizes UW Commons milestone **1. Feasible endpoint points** in
`roadmaps/KleeMinty.md`. In the normalized rational model, feasibility is
defined by the first interval `[0, 1]` and each subsequent interval
`[ε * x, 1 - ε * x]`, where `x` is the preceding coordinate. At
`ε = 1 / 4`, each sequence of lower or upper endpoint choices gives a
feasible point, and distinct sequences give distinct points. The definitions
and coordinate equations take the deformation parameter `ε` explicitly.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

namespace UWCommons.KleeMinty.DeformedCube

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

private theorem endpoint_bounds {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ lowerEndpoint (1 / 4) x ∧ lowerEndpoint (1 / 4) x < upperEndpoint (1 / 4) x ∧
      upperEndpoint (1 / 4) x ≤ 1 := by
  have hquarter : (0 : ℚ) ≤ 1 / 4 := by decide +kernel
  have hlower : 0 ≤ lowerEndpoint (1 / 4) x := mul_nonneg hquarter hx.1
  refine ⟨hlower, ?_, sub_le_self 1 hlower⟩
  have hle : lowerEndpoint (1 / 4) x ≤ 1 / 4 := by
    simpa only [lowerEndpoint, mul_one] using
      mul_le_mul_of_nonneg_left hx.2 hquarter
  calc
    lowerEndpoint (1 / 4) x ≤ 1 / 4 := hle
    _ < 1 - 1 / 4 := by decide +kernel
    _ ≤ upperEndpoint (1 / 4) x := sub_le_sub_left hle 1

/-- At `ε = 1 / 4`, the lower endpoint is strictly below the upper endpoint whenever the
predecessor lies in `[0, 1]`. -/
theorem lowerEndpoint_lt_upperEndpoint {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    lowerEndpoint (1 / 4) x < upperEndpoint (1 / 4) x :=
  (endpoint_bounds hx).2.1

private theorem succ_interval_subset_unitInterval {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    Set.Icc (lowerEndpoint (1 / 4) x) (upperEndpoint (1 / 4) x) ⊆ Set.Icc 0 1 := by
  obtain ⟨hlower, _, hupper⟩ := endpoint_bounds hx
  intro y hy
  exact ⟨hlower.trans hy.1, hy.2.trans hupper⟩

private theorem mem_unitInterval_of_succ_bounds {n : ℕ} {x : Fin (n + 1) → ℚ}
    (hzero : x 0 ∈ Set.Icc 0 1)
    (hsucc : ∀ i : Fin n, x i.castSucc ∈ Set.Icc 0 1 → x i.succ ∈
      Set.Icc (lowerEndpoint (1 / 4) (x i.castSucc)) (upperEndpoint (1 / 4) (x i.castSucc)))
    (i : Fin (n + 1)) : x i ∈ Set.Icc 0 1 := by
  induction i using Fin.induction with
  | zero => exact hzero
  | succ i ih => exact succ_interval_subset_unitInterval ih (hsucc i ih)

/-- Every coordinate of a feasible point at `ε = 1 / 4` lies in `[0, 1]`. -/
theorem Feasible.mem_unitInterval {n : ℕ} {x : Fin n → ℚ} (hx : Feasible (1 / 4) x) (i : Fin n) :
    x i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨hzero, hsucc⟩ := (feasible_succ_iff (1 / 4)).mp hx
    exact mem_unitInterval_of_succ_bounds hzero (fun j _ => hsucc j) i

private theorem endpointPoint_mem_succ_interval {n : ℕ} (choices : Fin (n + 1) → Bool)
    (i : Fin n) (h : endpointPoint (1 / 4) choices i.castSucc ∈ Set.Icc 0 1) :
    endpointPoint (1 / 4) choices i.succ ∈
      Set.Icc (lowerEndpoint (1 / 4) (endpointPoint (1 / 4) choices i.castSucc))
        (upperEndpoint (1 / 4) (endpointPoint (1 / 4) choices i.castSucc)) := by
  have hle := (lowerEndpoint_lt_upperEndpoint h).le
  rw [endpointPoint_succ]
  cases choices i.succ with
  | false => exact ⟨le_rfl, hle⟩
  | true => exact ⟨hle, le_rfl⟩

/-- Every coordinate of an endpoint point at `ε = 1 / 4` lies in the unit interval. -/
theorem endpointPoint_mem_unitInterval {n : ℕ} (choices : Fin n → Bool) (i : Fin n) :
    endpointPoint (1 / 4) choices i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine mem_unitInterval_of_succ_bounds ?_ (endpointPoint_mem_succ_interval choices) i
    rw [endpointPoint_zero]
    cases choices 0 <;> simp

/-- Every endpoint-choice sequence gives a feasible point at `ε = 1 / 4`. -/
theorem endpointPoint_feasible {n : ℕ} (choices : Fin n → Bool) :
    Feasible (1 / 4) (endpointPoint (1 / 4) choices) := by
  cases n with
  | zero => exact feasible_zero (1 / 4) _
  | succ n =>
    exact (feasible_succ_iff (1 / 4)).mpr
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

/-- At `ε = 1 / 4`, equal endpoint points determine equal choices, coordinate by coordinate. -/
theorem endpointPoint_injective (n : ℕ) :
    Function.Injective (endpointPoint (1 / 4) (n := n)) := by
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
    let x := endpointPoint (1 / 4) (fun i : Fin 3 => i != 1)
    Feasible (1 / 4) x ∧ x 0 = 1 ∧ x 1 = 1 / 4 ∧ x 2 = 15 / 16 :=
  ⟨endpointPoint_feasible _, by decide, by decide +kernel, by decide +kernel⟩

end UWCommons.KleeMinty.DeformedCube
