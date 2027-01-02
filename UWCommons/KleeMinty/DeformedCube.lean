module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Fin.Basic

/-!
# Feasible endpoint points of the Klee–Minty deformed cube

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics Technical Report 22 (1970), published in *Inequalities III*
(1972), pp. 159–175 ([source scan][KleeMinty]).

This formalizes UW Commons milestone **1. Feasible endpoint points** in
`roadmaps/KleeMinty.md`. In the normalized rational model, feasibility is
defined by the first interval `[0, 1]` and each subsequent interval
`[ε * x, 1 - ε * x]`, where `x` is the preceding coordinate. At
`ε = 1 / 4`, each sequence of lower or upper endpoint choices gives a
feasible point, and distinct sequences give distinct points. The definitions
and coordinate equations take the deformation parameter `ε` explicitly.

The `*Over` definitions are the canonical APIs over a ring, with feasibility
using a partially ordered ring. The rational names below are explicit
compatibility aliases for the original normalized milestone statements.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*}

section Endpoints

variable [Ring K]

/-- The lower endpoint of the interval following coordinate `x`. -/
@[expose] def lowerEndpointOver (ε x : K) : K := ε * x

/-- The upper endpoint of the interval following coordinate `x`. -/
@[expose] def upperEndpointOver (ε x : K) : K := 1 - lowerEndpointOver ε x

/-- Follow the chosen endpoints from the first coordinate onward. A choice of `false`
selects the lower endpoint and `true` selects the upper endpoint. -/
@[expose] def endpointPointOver (ε : K) : {n : ℕ} → (Fin n → Bool) → (Fin n → K)
  | 0, _ => Fin.elim0
  | _ + 1, choices =>
    Fin.induction (if choices 0 then 1 else 0) fun i x =>
      if choices i.succ then upperEndpointOver ε x else lowerEndpointOver ε x

/-- At the first coordinate the choices give zero and one. -/
@[simp] theorem endpointPointOver_zero (ε : K) {n : ℕ} (choices : Fin (n + 1) → Bool) :
    endpointPointOver ε choices 0 = if choices 0 then 1 else 0 :=
  rfl

/-- Each subsequent coordinate selects an endpoint of the interval given by its predecessor. -/
@[simp] theorem endpointPointOver_succ (ε : K) {n : ℕ} (choices : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPointOver ε choices i.succ =
      if choices i.succ then upperEndpointOver ε (endpointPointOver ε choices i.castSucc)
      else lowerEndpointOver ε (endpointPointOver ε choices i.castSucc) :=
  rfl

/-- The endpoint construction on a prefix depends only on the prefix choices. -/
theorem endpointPoint_castSucc {ε : K} {n : ℕ} (a : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPointOver ε a i.castSucc = endpointPointOver ε (a ∘ Fin.castSucc) i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, endpointPointOver_zero, endpointPointOver_zero]
      rfl
    | succ i ih =>
      rw [Fin.castSucc_succ, endpointPointOver_succ, endpointPointOver_succ]
      simp only [Function.comp_apply, Fin.castSucc_succ, ih]

/-- The value at a coordinate depends only on the choices through that coordinate. -/
theorem endpointPoint_eq_of_choices_agree {ε : K} {n : ℕ} {a b : Fin n → Bool} {i : Fin n}
    (h : ∀ j ≤ i, a j = b j) : endpointPointOver ε a i = endpointPointOver ε b i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => rw [endpointPointOver_zero, endpointPointOver_zero, h 0 le_rfl]
    | succ j ih =>
      rw [endpointPointOver_succ, endpointPointOver_succ, h j.succ le_rfl,
        ih (fun k hk => h k (hk.trans Fin.castSucc_lt_succ.le))]

end Endpoints

section Feasibility

variable [Ring K] [PartialOrder K]

/-- The initial coordinate lies in `[0, 1]` and each subsequent coordinate lies in
`[ε * x, 1 - ε * x]`, where `x` is its predecessor. The empty tuple is feasible. -/
@[expose] def FeasibleOver (ε : K) : {n : ℕ} → (Fin n → K) → Prop
  | 0, _ => True
  | n + 1, x =>
    x 0 ∈ Set.Icc 0 1 ∧
      ∀ i : Fin n, x i.succ ∈
        Set.Icc (lowerEndpointOver ε (x i.castSucc)) (upperEndpointOver ε (x i.castSucc))

/-- The set of feasible points of the normalized deformed cube. -/
@[expose] def feasibleSet (ε : K) (n : ℕ) : Set (Fin n → K) := {x | FeasibleOver ε x}

@[simp] theorem mem_feasibleSet {ε : K} {n : ℕ} {x : Fin n → K} :
    x ∈ feasibleSet ε n ↔ FeasibleOver ε x :=
  Iff.rfl

/-- In dimension zero there are no interval constraints. -/
theorem feasibleOver_zero (ε : K) (x : Fin 0 → K) : FeasibleOver ε x := trivial

/-- In positive dimension feasibility consists of the initial and successive interval bounds. -/
theorem feasibleOver_succ_iff (ε : K) {n : ℕ} {x : Fin (n + 1) → K} :
    FeasibleOver ε x ↔
      x 0 ∈ Set.Icc 0 1 ∧
        ∀ i : Fin n, x i.succ ∈
          Set.Icc (lowerEndpointOver ε (x i.castSucc)) (upperEndpointOver ε (x i.castSucc)) :=
  Iff.rfl

variable [IsOrderedRing K]

/-- Successive interval bounds keep a point in the unit cube, even when each bound
has only been proved for predecessors in the unit interval. -/
theorem mem_unitInterval_of_succ_bounds {ε : K} (hε₀ : 0 ≤ ε)
    {n : ℕ} {x : Fin (n + 1) → K} (hzero : x 0 ∈ Set.Icc 0 1)
    (hsucc : ∀ i : Fin n, x i.castSucc ∈ Set.Icc 0 1 → x i.succ ∈
      Set.Icc (lowerEndpointOver ε (x i.castSucc)) (upperEndpointOver ε (x i.castSucc)))
    (i : Fin (n + 1)) : x i ∈ Set.Icc 0 1 := by
  induction i using Fin.induction with
  | zero => exact hzero
  | succ i ih =>
    have hlower : 0 ≤ lowerEndpointOver ε (x i.castSucc) := mul_nonneg hε₀ ih.1
    obtain ⟨hlo, hhi⟩ := hsucc i ih
    exact ⟨hlower.trans hlo, hhi.trans (sub_le_self 1 hlower)⟩

/-- Every feasible coordinate lies in the unit interval when the deformation parameter is
nonnegative. -/
theorem FeasibleOver.mem_unitInterval_of_nonneg {ε : K} (hε₀ : 0 ≤ ε)
    {n : ℕ} {x : Fin n → K} (hx : FeasibleOver ε x) (i : Fin n) : x i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨hzero, hsucc⟩ := (feasibleOver_succ_iff ε).mp hx
    exact mem_unitInterval_of_succ_bounds hε₀ hzero (fun j _ => hsucc j) i

end Feasibility

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem lowerEndpoint_le_parameter {ε x : K} (hε₀ : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1) :
    lowerEndpointOver ε x ≤ ε := by
  simpa only [lowerEndpointOver, mul_one] using mul_le_mul_of_nonneg_left hx.2 hε₀

/-- The successive interval is nonempty also at the limiting parameter `1 / 2`. -/
theorem lowerEndpoint_le_upperEndpoint_of_le_half {ε x : K} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hx : x ∈ Set.Icc 0 1) : lowerEndpointOver ε x ≤ upperEndpointOver ε x := by
  have hle := lowerEndpoint_le_parameter hε₀ hx
  have hhalf : ε ≤ 1 - ε := by
    apply le_sub_iff_add_le.mpr
    simpa only [mul_two] using (le_div_iff₀ (zero_lt_two : (0 : K) < 2)).mp hε
  exact hle.trans (hhalf.trans (sub_le_sub_left hle 1))

/-- The successive interval has distinct endpoints for a predecessor in the unit interval. -/
theorem lowerEndpoint_lt_upperEndpoint_of_lt_half {ε x : K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hx : x ∈ Set.Icc 0 1) : lowerEndpointOver ε x < upperEndpointOver ε x := by
  have hle := lowerEndpoint_le_parameter hε₀ hx
  have hhalf : ε < 1 - ε := by
    apply lt_sub_iff_add_lt.mpr
    simpa only [mul_two] using (lt_div_iff₀ (zero_lt_two : (0 : K) < 2)).mp hε
  exact (hle.trans_lt hhalf).trans_le (sub_le_sub_left hle 1)

private theorem endpointPoint_mem_succ_interval {ε : K} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    {n : ℕ} (choices : Fin (n + 1) → Bool) (i : Fin n)
    (h : endpointPointOver ε choices i.castSucc ∈ Set.Icc 0 1) :
    endpointPointOver ε choices i.succ ∈
      Set.Icc (lowerEndpointOver ε (endpointPointOver ε choices i.castSucc))
        (upperEndpointOver ε (endpointPointOver ε choices i.castSucc)) := by
  have hle := lowerEndpoint_le_upperEndpoint_of_le_half hε₀ hε h
  rw [endpointPointOver_succ]
  cases choices i.succ with
  | false => exact ⟨le_rfl, hle⟩
  | true => exact ⟨hle, le_rfl⟩

/-- Every endpoint coordinate lies in the unit interval when `0 ≤ ε ≤ 1 / 2`. -/
theorem endpointPoint_mem_unitInterval_of_le_half {ε : K} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    {n : ℕ} (choices : Fin n → Bool) (i : Fin n) : endpointPointOver ε choices i ∈ Set.Icc 0 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine mem_unitInterval_of_succ_bounds hε₀ ?_
      (endpointPoint_mem_succ_interval hε₀ hε choices) i
    rw [endpointPointOver_zero]
    cases choices 0 <;> simp

/-- Every endpoint-choice sequence is feasible when `0 ≤ ε ≤ 1 / 2`. -/
theorem endpointPoint_feasible_of_le_half {ε : K} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    {n : ℕ} (choices : Fin n → Bool) : FeasibleOver ε (endpointPointOver ε choices) := by
  cases n with
  | zero => exact feasibleOver_zero ε _
  | succ n =>
    exact (feasibleOver_succ_iff ε).mpr
      ⟨endpointPoint_mem_unitInterval_of_le_half hε₀ hε choices 0,
        fun i => endpointPoint_mem_succ_interval hε₀ hε choices i
          (endpointPoint_mem_unitInterval_of_le_half hε₀ hε choices i.castSucc)⟩

/-- The unit-interval bound specialized to a strictly separated parameter. -/
theorem endpointPoint_mem_unitInterval_of_lt_half {ε : K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {n : ℕ} (choices : Fin n → Bool) (i : Fin n) : endpointPointOver ε choices i ∈ Set.Icc 0 1 :=
  endpointPoint_mem_unitInterval_of_le_half hε₀ hε.le choices i

/-- Endpoint feasibility specialized to a strictly separated parameter. -/
theorem endpointPoint_feasible_of_lt_half {ε : K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {n : ℕ} (choices : Fin n → Bool) : FeasibleOver ε (endpointPointOver ε choices) :=
  endpointPoint_feasible_of_le_half hε₀ hε.le choices

omit [Field K] [IsStrictOrderedRing K] in
private theorem endpoint_choice_injective {lower upper : K} (h : lower < upper) :
    Function.Injective (fun b : Bool => if b then upper else lower) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (h.ne hab).elim
  · exact (h.ne' hab).elim
  · rfl

/-- Each endpoint point determines its choices when the deformation parameter is nonnegative
and below one half. -/
theorem endpointPoint_injective_of_lt_half {ε : K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Function.Injective (endpointPointOver ε (n := n)) := by
  intro a b h
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      apply endpoint_choice_injective (zero_lt_one : (0 : K) < 1)
      simpa only [endpointPointOver_zero] using congrFun h 0
    | succ i =>
      have hprev := congrFun h i.castSucc
      have hnext := congrFun h i.succ
      rw [endpointPointOver_succ, endpointPointOver_succ, ← hprev] at hnext
      have hx := endpointPoint_mem_unitInterval_of_le_half hε₀ hε.le a i.castSucc
      exact endpoint_choice_injective (lowerEndpoint_lt_upperEndpoint_of_lt_half hε₀ hε hx) hnext

/-- Compatibility alias for `lowerEndpointOver` at rational coordinates. -/
@[expose] def lowerEndpoint (ε x : ℚ) : ℚ := lowerEndpointOver ε x

/-- Compatibility alias for `upperEndpointOver` at rational coordinates. -/
@[expose] def upperEndpoint (ε x : ℚ) : ℚ := 1 - lowerEndpoint ε x

/-- Compatibility alias for `FeasibleOver` at rational coordinates. -/
@[expose] def Feasible (ε : ℚ) : {n : ℕ} → (Fin n → ℚ) → Prop := FeasibleOver ε

/-- The empty rational tuple is feasible. -/
theorem feasible_zero (ε : ℚ) (x : Fin 0 → ℚ) : Feasible ε x := feasibleOver_zero ε x

/-- The initial and successive interval bounds for a rational point. -/
theorem feasible_succ_iff (ε : ℚ) {n : ℕ} {x : Fin (n + 1) → ℚ} :
    Feasible ε x ↔
      x 0 ∈ Set.Icc 0 1 ∧
        ∀ i : Fin n, x i.succ ∈
          Set.Icc (lowerEndpoint ε (x i.castSucc)) (upperEndpoint ε (x i.castSucc)) :=
  feasibleOver_succ_iff ε

/-- Compatibility alias for `endpointPointOver` at rational coordinates. -/
@[expose] def endpointPoint (ε : ℚ) : {n : ℕ} → (Fin n → Bool) → (Fin n → ℚ) :=
  endpointPointOver ε

/-- At the first coordinate the rational endpoint choices give zero and one. -/
@[simp] theorem endpointPoint_zero (ε : ℚ) {n : ℕ} (choices : Fin (n + 1) → Bool) :
    endpointPoint ε choices 0 = if choices 0 then 1 else 0 :=
  endpointPointOver_zero ε choices

/-- Each subsequent rational coordinate selects an endpoint of the interval given by its
predecessor. -/
@[simp high] theorem endpointPoint_succ (ε : ℚ) {n : ℕ} (choices : Fin (n + 1) → Bool) (i : Fin n) :
    endpointPoint ε choices i.succ =
      if choices i.succ then upperEndpoint ε (endpointPoint ε choices i.castSucc)
      else lowerEndpoint ε (endpointPoint ε choices i.castSucc) :=
  endpointPointOver_succ ε choices i

/-- At `ε = 1 / 4`, the successive interval has distinct endpoints. -/
theorem lowerEndpoint_lt_upperEndpoint {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    lowerEndpoint (1 / 4) x < upperEndpoint (1 / 4) x :=
  lowerEndpoint_lt_upperEndpoint_of_lt_half (by decide +kernel) (by decide +kernel) hx

/-- Every coordinate of a feasible point at `ε = 1 / 4` lies in the unit interval. -/
theorem Feasible.mem_unitInterval {n : ℕ} {x : Fin n → ℚ} (hx : Feasible (1 / 4) x) (i : Fin n) :
    x i ∈ Set.Icc 0 1 :=
  FeasibleOver.mem_unitInterval_of_nonneg (x := x) (by decide +kernel) hx i

/-- Every coordinate of an endpoint point at `ε = 1 / 4` lies in the unit interval. -/
theorem endpointPoint_mem_unitInterval {n : ℕ} (choices : Fin n → Bool) (i : Fin n) :
    endpointPoint (1 / 4) choices i ∈ Set.Icc 0 1 :=
  endpointPoint_mem_unitInterval_of_le_half (by decide +kernel) (by decide +kernel) choices i

/-- Every endpoint-choice sequence gives a feasible point at `ε = 1 / 4`. -/
theorem endpointPoint_feasible {n : ℕ} (choices : Fin n → Bool) :
    Feasible (1 / 4) (endpointPoint (1 / 4) choices) :=
  endpointPoint_feasible_of_le_half (by decide +kernel) (by decide +kernel) choices

/-- At `ε = 1 / 4`, equal endpoint points determine equal choices. -/
theorem endpointPoint_injective (n : ℕ) : Function.Injective (endpointPoint (1 / 4) (n := n)) :=
  endpointPoint_injective_of_lt_half (by decide +kernel) (by decide +kernel) n

/-- Upper, lower, upper choices in dimension three give `(1, 1/4, 15/16)`. -/
example :
    let x := endpointPoint (1 / 4) (fun i : Fin 3 => i != 1)
    Feasible (1 / 4) x ∧ x 0 = 1 ∧ x 1 = 1 / 4 ∧ x 2 = 15 / 16 :=
  ⟨endpointPoint_feasible _, by decide, by decide +kernel, by decide +kernel⟩

end UWCommons.KleeMinty.DeformedCube
