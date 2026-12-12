module

public import UWCommons.KleeMinty.EndpointChoices
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! # Coordinate changes under a flip of one endpoint choice -/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ε : K} {n : ℕ}

/-- Beyond the flipped coordinate, each successive interval multiplies the
absolute change by the deformation parameter. -/
theorem abs_sub_endpointPoint_flipChoice (hε : 0 ≤ ε) (a : Fin (n + 1) → Bool) (i j : Fin (n + 1))
    (hij : i ≤ j) :
    |endpointPointOver ε (Function.update a i (!a i)) j - endpointPointOver ε a j| =
      ε ^ ((j : ℕ) - i) *
        |endpointPointOver ε (Function.update a i (!a i)) i - endpointPointOver ε a i| := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε (Function.update a i (!a i))
  change |y j - x j| = _ * |y i - x i|
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hij' : i ≤ j.castSucc := by
        have hj : (i : ℕ) < j.succ := hlt
        exact show (i : ℕ) ≤ j.castSucc from by simpa using Nat.lt_succ_iff.mp hj
      have hstep : |y j.succ - x j.succ| = ε * |y j.castSucc - x j.castSucc| := by
        have hx := endpointPoint_eq_bound (ε := ε) a j.succ
        have hy := endpointPoint_eq_bound (ε := ε) (Function.update a i (!a i)) j.succ
        rw [Function.update_of_ne hlt.ne' _ _, lowerBound_succ] at hy
        rw [lowerBound_succ] at hx
        change x j.succ = if a j.succ then 1 - ε * x j.castSucc
          else ε * x j.castSucc at hx
        change y j.succ = if a j.succ then 1 - ε * y j.castSucc
          else ε * y j.castSucc at hy
        rw [hx, hy]
        cases a j.succ
        · simp only [Bool.false_eq_true, ite_false, ← mul_sub, abs_mul]
          rw [abs_of_nonneg hε]
        · simp only [ite_true]
          rw [show 1 - ε * y j.castSucc - (1 - ε * x j.castSucc) =
            ε * (x j.castSucc - y j.castSucc) by ring, abs_mul, abs_sub_comm,
            abs_of_nonneg hε]
      rw [hstep, ih hij', show (j.succ : ℕ) - i = (j.castSucc : ℕ) - i + 1 by
        have hj : (i : ℕ) ≤ j.castSucc := hij'
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega, pow_succ', mul_assoc]

end UWCommons.KleeMinty.DeformedCube

namespace UWCommons.KleeMinty

open DeformedCube

variable {K : Type*} {n : ℕ}

section CoordinateReflection

variable [One K] [Sub K]

/-- Reflect the last coordinate in its interval's midpoint, leaving the prefix fixed. -/
@[expose] def reflectLast (x : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.lastCases (1 - x (Fin.last n)) (x ∘ Fin.castSucc)

@[simp] theorem reflectLast_last (x : Fin (n + 1) → K) :
    reflectLast x (Fin.last n) = 1 - x (Fin.last n) := Fin.lastCases_last ..

@[simp] theorem reflectLast_castSucc (x : Fin (n + 1) → K) (i : Fin n) :
    reflectLast x i.castSucc = x i.castSucc := Fin.lastCases_castSucc ..

theorem reflectLast_apply_of_ne (x : Fin (n + 1) → K) {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) : reflectLast x i = x i := by
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j => exact reflectLast_castSucc x j

end CoordinateReflection

theorem reflectLast_involutive [AddCommGroup K] [One K] (n : ℕ) :
    Function.Involutive (reflectLast (K := K) (n := n)) := by
  intro x
  funext i
  induction i using Fin.lastCases <;> simp

variable [Field K] {ε : K}

@[simp] theorem lowerBound_reflectLast (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    lowerBound ε i (reflectLast x) = lowerBound ε i x := by
  induction i using Fin.cases <;> simp

/-- Reflecting the last coordinate interchanges the last two endpoints. -/
theorem reflectLast_endpointPoint (a : Fin (n + 1) → Bool) :
    reflectLast (endpointPointOver ε a) = endpointPointOver ε (Function.update a (Fin.last n) (!a (Fin.last n))) := by
  apply eq_endpointPoint_of_eq_bound
  intro i
  rw [lowerBound_reflectLast]
  have h := endpointPoint_eq_bound (ε := ε) a i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [reflectLast_last, Function.update_self, h]
    cases a (Fin.last n) <;> simp
  · rw [reflectLast_apply_of_ne _ hi, Function.update_of_ne hi _ _, h]

end UWCommons.KleeMinty
