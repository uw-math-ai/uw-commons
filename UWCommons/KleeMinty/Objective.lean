module

public import UWCommons.KleeMinty.DeformedCube
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-! This module is part of the source mapping for Klee and Minty, *How Good Is
the Simplex Algorithm?*, §4, pp. 162–164 ([source scan][KleeMinty]).

# The final-coordinate objective

For every positive deformation less than one half, the minimum of the last
coordinate is attained only at the origin. Its maximum is attained only at the
last unit vector. These statements concern the feasible region itself and are
independent of the simplex rule.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

private theorem eq_zero_at_predecessor (hε : 0 < ε)
    {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) (i : Fin n)
    (hi : x i.succ = 0 ∨ x i.succ = 1) : x i.castSucc = 0 := by
  have hnonneg := (hx.mem_unitInterval_of_nonneg hε.le i.castSucc).1
  obtain ⟨hlo, hhi⟩ := ((feasibleOver_succ_iff ε).mp hx).2 i
  have hmul : ε * x i.castSucc ≤ 0 := by
    rcases hi with hzero | hone
    · exact hzero ▸ hlo
    · change x i.succ ≤ 1 - ε * x i.castSucc at hhi
      rw [hone] at hhi
      linarith
  exact hnonneg.antisymm' (nonpos_of_mul_nonpos_right hmul hε)

/-- A zero coordinate forces that coordinate and all preceding coordinates to vanish. -/
theorem eq_zero_of_le_of_coordinate_eq_zero (hε : 0 < ε)
    {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) {i : Fin (n + 1)}
    (hi : x i = 0) : ∀ j ≤ i, x j = 0 := by
  induction i using Fin.induction with
  | zero =>
    intro j hj
    rwa [Fin.le_zero_iff.mp hj]
  | succ i ih =>
    intro j hj
    obtain rfl | hji := eq_or_lt_of_le hj
    · exact hi
    · apply ih (eq_zero_at_predecessor hε hx i (Or.inl hi))
      exact Fin.le_castSucc_iff.mpr hji

/-- The origin is feasible in any dimension. -/
theorem feasible_origin (ε : K) (n : ℕ) : FeasibleOver ε (0 : Fin n → K) := by
  cases n with
  | zero => exact feasibleOver_zero _ _
  | succ n => simp [feasibleOver_succ_iff, lowerEndpointOver, upperEndpointOver]

/-- A point at the minimum of the last coordinate is the origin. -/
theorem last_eq_zero_iff (hε : 0 < ε) {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) :
    x (Fin.last n) = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩
  exact eq_zero_of_le_of_coordinate_eq_zero hε hx h j (Fin.le_last j)

/-- The maximizer of the last coordinate is the unit vector at that coordinate. -/
def lastUnit (n : ℕ) : Fin (n + 1) → K := Pi.single (Fin.last n) 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem lastUnit_last (n : ℕ) : lastUnit (K := K) n (Fin.last n) = 1 := by
  simp [lastUnit]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lastUnit_eq_zero_of_ne_last {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    lastUnit (K := K) n i = 0 := by
  simp [lastUnit, Pi.single_eq_of_ne hi]

/-- The last unit vector is feasible, since all predecessor coordinates vanish. -/
theorem feasible_lastUnit (ε : K) (n : ℕ) : FeasibleOver ε (lastUnit n) := by
  have h (i : Fin (n + 1)) : lastUnit (K := K) n i ∈ Icc 0 1 := by
    obtain rfl | hi := eq_or_ne i (Fin.last n)
    · simp
    · simp [lastUnit_eq_zero_of_ne_last hi]
  refine (feasibleOver_succ_iff ε).mpr ⟨h 0, fun i => ?_⟩
  simpa only [lastUnit_eq_zero_of_ne_last i.castSucc_ne_last,
    lowerEndpointOver, mul_zero, upperEndpointOver, sub_zero] using h i.succ

/-- A feasible point attains the maximal last coordinate precisely at the last unit vector. -/
theorem last_eq_one_iff (hε : 0 < ε) {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) :
    x (Fin.last n) = 1 ↔ x = lastUnit n := by
  constructor
  · intro hlast
    funext j
    obtain rfl | hj := eq_or_ne j (Fin.last n)
    · rw [lastUnit_last, hlast]
    · rw [lastUnit_eq_zero_of_ne_last hj]
      cases n with
      | zero => exact (hj (Fin.fin_one_eq_zero j)).elim
      | succ n =>
        have hprev := eq_zero_at_predecessor hε hx (Fin.last n)
          (Or.inr (by simpa only [Fin.succ_last] using hlast))
        apply eq_zero_of_le_of_coordinate_eq_zero hε hx hprev j
        have hlt := lt_of_le_of_ne (Fin.le_last j) hj
        exact Fin.le_castSucc_iff.mpr (by simpa only [Fin.succ_last] using hlt)
  · intro h
    rw [h, lastUnit_last]

/-- Over the entire feasible region, unit last coordinate is attained at a unique point. -/
theorem existsUnique_feasible_last_eq_one (hε : 0 < ε) (n : ℕ) :
    ∃! x : Fin (n + 1) → K, FeasibleOver ε x ∧ x (Fin.last n) = 1 :=
  ⟨lastUnit n, ⟨feasible_lastUnit ε n, lastUnit_last n⟩,
    fun _ hx => (last_eq_one_iff hε hx.1).mp hx.2⟩

end UWCommons.KleeMinty.DeformedCube
