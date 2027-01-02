module

public import Mathlib.Analysis.Convex.Extreme
public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith
import UWCommons.KleeMinty.Convex

/-! This module is part of the source mapping for Klee and Minty,
*How Good Is the Simplex Algorithm?*, §7, pp. 171–172 ([source scan][KleeMinty]).

# Transporting a Dantzig pivot to a normalized edge segment

The dictionary chooses the entering variable and the leaving row. Normalization
takes its ray to a direction in the deformed cube. Exactly the step lengths
between zero and the minimum ratio are feasible on this line. The result
describes the entire pivot segment, including zero-length steps for general
equivalent dictionaries.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Chvatal

open DeformedCube

variable {n : ℕ} {D : ChvatalDictionary (Fin (n + n)) K} {r s : Fin (n + n)}

/-- Move by `t` in the normalized direction associated with a nonbasic variable. -/
def dictionaryRayPoint (D : ChvatalDictionary (Fin (n + n)) K) (s : Fin (n + n)) (t : K) :
    Fin n → K :=
  dictionaryPoint D + t • projectDictionary n (D.ray s)

@[simp] theorem dictionaryRayPoint_zero (D : ChvatalDictionary (Fin (n + n)) K) (s : Fin (n + n)) :
    dictionaryRayPoint D s 0 = dictionaryPoint D := by
  simp [dictionaryRayPoint]

private theorem project_along_dictionaryRay (D : ChvatalDictionary (Fin (n + n)) K)
    (s : Fin (n + n)) (t : K) :
    projectDictionary n (D.basicSolution + t • D.ray s) = dictionaryRayPoint D s t := by
  rw [map_add, map_smul, dictionaryRayPoint, dictionaryPoint]

/-- The ratio step gives exactly the projected basic solution after pivoting. -/
theorem dictionaryPoint_pivot (hr : r ∈ dictionaryBasis D) (hs : s ∉ dictionaryBasis D)
    (hc : dictionaryCoefficient D r s ≠ 0) :
    dictionaryPoint (dictionaryPivot D r s) = dictionaryRayPoint D s (dictionaryRatio D s r) := by
  change dictionaryPoint (D.pivot r s) = dictionaryRayPoint D s (D.ratio s r)
  rw [dictionaryPoint, D.basicSolution_pivot hr hs hc, project_along_dictionaryRay]

/-- Parametrize the segment of a projected dictionary ray by its step length. -/
theorem segment_dictionaryRayPoint {t : K} (ht : 0 ≤ t) :
    segment K (dictionaryPoint D) (dictionaryRayPoint D s t) =
      dictionaryRayPoint D s '' Icc 0 t := by
  rw [segment_eq_image']
  simp only [dictionaryRayPoint, add_sub_cancel_left, smul_smul]
  calc
    _ = dictionaryRayPoint D s '' ((fun a : K => a * t) '' Icc 0 1) :=
      (image_image _ _ _).symm
    _ = _ := by rw [image_mul_right_Icc zero_le_one ht, zero_mul, one_mul]

/-- The segment from a feasible dictionary's basic point to its pivot point is
parametrized by the entering variable, up to the ratio of the leaving row. -/
theorem segment_dictionaryPoint_pivot (hD : D.Feasible) (hr : r ∈ dictionaryBasis D)
    (hs : s ∉ dictionaryBasis D) (hc : dictionaryCoefficient D r s < 0) :
    segment K (dictionaryPoint D) (dictionaryPoint (dictionaryPivot D r s)) =
      dictionaryRayPoint D s '' Icc 0 (dictionaryRatio D s r) := by
  change segment K (dictionaryPoint D) (dictionaryPoint (D.pivot r s)) =
    dictionaryRayPoint D s '' Icc 0 (D.ratio s r)
  rw [show dictionaryPoint (D.pivot r s) = dictionaryRayPoint D s (D.ratio s r) from
    dictionaryPoint_pivot hr hs hc.ne]
  exact segment_dictionaryRayPoint (D.ratio_nonneg hD hr hc)

/-- The selected Dantzig pivot realizes the segment up to its minimum-ratio step. -/
theorem segment_dictionaryPoint_dantzigPivot (hD : D.Feasible)
    (hstep : dictionaryDantzigStep D = .pivot r s) :
    segment K (dictionaryPoint D) (dictionaryPoint (dictionaryPivot D r s)) =
      dictionaryRayPoint D s '' Icc 0 (dictionaryRatio D s r) := by
  change segment K (dictionaryPoint D) (dictionaryPoint (D.pivot r s)) =
    dictionaryRayPoint D s '' Icc 0 (D.ratio s r)
  obtain ⟨he, hl⟩ := D.dantzigStep_eq_pivot_iff.mp hstep
  have hs := (D.dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hr, hc, _, _⟩ := D.blandLeaving_eq_some_iff.mp hl
  exact segment_dictionaryPoint_pivot hD hr hs hc

/-- Lift the normalized line back to the dictionary. The entering variable has value
`t`, and the other nonbasic variables retain their value zero. -/
theorem liftDictionary_dictionaryRayPoint (hD : ChvatalEquivalent (initialDictionary n) D)
    (hs : s ∉ dictionaryBasis D) (t : K) :
    liftDictionary (dictionaryRayPoint D s t) = D.basicSolution + t • D.ray s := by
  rw [← project_along_dictionaryRay]
  exact liftDictionary_projectDictionary hD (D.isSolution_add_smul_ray hs D.isSolution_basicSolution t)

/-- The signed parameter `t` is the value of the entering variable in the
original dictionary units, including on the extension of the line outside the
feasible region. -/
theorem liftDictionary_dictionaryRayPoint_self (hD : ChvatalEquivalent (initialDictionary n) D)
    (hs : s ∉ dictionaryBasis D) (t : K) : liftDictionary (dictionaryRayPoint D s t) s = t := by
  rw [liftDictionary_dictionaryRayPoint hD hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.basicSolution_of_notMem hs,
    D.ray_self, mul_one, zero_add]

/-- A positive ray parameter at an extreme point is the last feasible parameter.
Otherwise the extreme point would lie strictly between the starting point and
a farther feasible point on the same line. -/
theorem feasible_dictionaryRayPoint_iff_of_extreme (hD : ChvatalEquivalent (initialDictionary n) D)
    (hx : dictionaryPoint D ∈ feasibleSet (1 / 10 : K) n) (hs : s ∉ dictionaryBasis D) {b : K}
    (hb : 0 < b) (hvertex : dictionaryRayPoint D s b ∈ (feasibleSet (1 / 10 : K) n).extremePoints K)
    {t : K} : dictionaryRayPoint D s t ∈ feasibleSet (1 / 10 : K) n ↔ t ∈ Icc 0 b := by
  obtain ⟨hfeasible, hleft⟩ := mem_extremePoints_iff_left.mp hvertex
  constructor
  · intro ht
    have hmem := (liftDictionary_mem_feasibleSet_iff hD _).mpr ht
    have ht₀ := (D.mem_feasibleSet.mp hmem).2 s
    rw [liftDictionary_dictionaryRayPoint_self hD hs] at ht₀
    refine ⟨ht₀, le_of_not_gt fun hbt => ?_⟩
    have htpos := hb.trans hbt
    have hbetween : dictionaryRayPoint D s b ∈
        openSegment K (dictionaryPoint D) (dictionaryRayPoint D s t) := by
      rw [openSegment_eq_image']
      refine ⟨b / t, ⟨div_pos hb htpos, (div_lt_one htpos).mpr hbt⟩, ?_⟩
      simp only [dictionaryRayPoint, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ htpos.ne']
    have heq := hleft _ hx _ ht hbetween
    rw [← dictionaryRayPoint_zero D s] at heq
    have hparam := congrArg (fun y => liftDictionary y s) heq
    simp only [liftDictionary_dictionaryRayPoint_self hD hs] at hparam
    exact hb.ne' hparam.symm
  · intro ht
    apply (convex_feasibleSet (1 / 10) n).segment_subset hx hfeasible
    rw [segment_dictionaryRayPoint hb.le]
    exact mem_image_of_mem _ ht

/-- For any nonbasic entrant and any feasible minimum-ratio row, the ratio
test gives exactly the feasible step lengths on the normalized line. -/
theorem feasible_dictionaryRayPoint_iff (hD : ChvatalEquivalent (initialDictionary n) D)
    (hfeas : D.Feasible) (hs : s ∉ dictionaryBasis D) (hr : r ∈ dictionaryBasis D)
    (hc : dictionaryCoefficient D r s < 0)
    (hmin : ∀ i ∈ dictionaryBasis D, dictionaryCoefficient D i s < 0 →
      dictionaryRatio D s r ≤ dictionaryRatio D s i) {t : K} :
    FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (dictionaryRatio D s r) := by
  change FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (D.ratio s r)
  change D.coeff r s < 0 at hc
  change (∀ i ∈ D.basis, D.coeff i s < 0 → D.ratio s r ≤ D.ratio s i) at hmin
  constructor
  · intro ht
    have hn := (D.mem_feasibleSet.mp ((liftDictionary_mem_feasibleSet_iff hD _).mpr ht)).2
    have hnₛ := hn s
    have hnᵣ := hn r
    rw [liftDictionary_dictionaryRayPoint_self hD hs] at hnₛ
    simp only [liftDictionary_dictionaryRayPoint hD hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      D.basicSolution_of_mem hr, D.ray_of_mem hr hs] at hnᵣ
    refine ⟨hnₛ, (le_div_iff₀ (neg_pos.mpr hc)).mpr ?_⟩
    linarith
  · intro ht
    have hx := feasible_dictionaryPoint hD hfeas
    have hy := feasible_dictionaryPoint (hD.trans (D.equivalent_pivot hr hs hc.ne))
      (D.feasible_pivot hfeas hr hs hc hmin)
    apply (convex_feasibleSet (1 / 10) n).segment_subset hx hy
    rw [show segment K (dictionaryPoint D) (dictionaryPoint (D.pivot r s)) =
      dictionaryRayPoint D s '' Icc 0 (D.ratio s r) from
      segment_dictionaryPoint_pivot hfeas hr hs hc]
    exact mem_image_of_mem _ ht

/-- The ratio test for a Dantzig pivot bounds exactly the feasible step lengths. -/
theorem feasible_dictionaryRayPoint_dantzig_iff (hD : ChvatalEquivalent (initialDictionary n) D)
    (hfeas : D.Feasible) (hstep : dictionaryDantzigStep D = .pivot r s) {t : K} :
    FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (dictionaryRatio D s r) := by
  change FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (D.ratio s r)
  obtain ⟨he, hl⟩ := D.dantzigStep_eq_pivot_iff.mp hstep
  have hs := (D.dantzigEntering_eq_some_iff.mp he).1
  obtain ⟨hr, hc, hmin, _⟩ := D.blandLeaving_eq_some_iff.mp hl
  exact feasible_dictionaryRayPoint_iff hD hfeas hs hr hc hmin

/-- When all nonbasic variables except `s` vanish, the point is on the line of `s`.
The value of `s` is the line parameter. -/
theorem eq_dictionaryRayPoint_of_other_nonbasic_zero
    (hD : ChvatalEquivalent (initialDictionary n) D) (hs : s ∉ dictionaryBasis D) (y : Fin n → K)
    (hz : ∀ u ∉ dictionaryBasis D, u ≠ s → liftDictionary y u = 0) :
    y = dictionaryRayPoint D s (liftDictionary y s) := by
  let z := liftDictionary y
  have hbase := D.eq_basicSolution_of_isSolution
    (D.isSolution_add_smul_ray hs (isSolution_liftDictionary hD y) (-z s)) (by
      intro u hu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      obtain rfl | hne := eq_or_ne u s
      · rw [D.ray_self, mul_one, add_neg_cancel]
      · rw [D.ray_of_notMem hu hne, mul_zero, add_zero]
        exact hz u hu hne)
  have hline : z = D.basicSolution + z s • D.ray s := by
    rw [← hbase, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  calc
    y = projectDictionary n z := (projectDictionary_liftDictionary y).symm
    _ = dictionaryRayPoint D s (z s) := by
      rw [← project_along_dictionaryRay]
      exact congrArg (projectDictionary n) hline

/-- The gradient of normalized coordinate `i` per unit increase in `s`.
For an edge direction, `y` is a positive move along the dictionary ray of
the nonbasic variable `s`, with all other nonbasic variables held at zero.
At a zero denominator the totalized quotient is zero. -/
@[expose] def nonbasicGradient (D : ChvatalDictionary (Fin (n + n)) K)
    (i : Fin n) (s : Fin (n + n)) (y : Fin n → K) : K :=
  (y i - dictionaryPoint D i) / liftDictionary y s

theorem nonbasicGradient_eq_zero_of_lift_eq_zero (D : ChvatalDictionary (Fin (n + n)) K)
    (i : Fin n) (s : Fin (n + n)) {y : Fin n → K} (hy : liftDictionary y s = 0) :
    nonbasicGradient D i s y = 0 := by
  rw [nonbasicGradient, hy, div_zero]

/-- Each nonzero move on a nonbasic ray measures its directional slope. -/
theorem nonbasicGradient_eq_projected_ray (hD : ChvatalEquivalent (initialDictionary n) D)
    (hs : s ∉ dictionaryBasis D) (i : Fin n) {t : K} (ht : t ≠ 0) :
    nonbasicGradient D i s (dictionaryRayPoint D s t) =
      projectDictionary n (D.ray s) i := by
  rw [nonbasicGradient, liftDictionary_dictionaryRayPoint_self hD hs]
  simp only [dictionaryRayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_sub_cancel_left, mul_div_cancel_left₀ _ ht]

/-- The normalized last-coordinate objective changes at the dictionary's reduced
cost divided by the final coordinate's scale. -/
theorem scaled_objective_change_along_ray
    {D : ChvatalDictionary (Fin ((n + 1) + (n + 1))) K} {s : Fin ((n + 1) + (n + 1))}
    (hD : ChvatalEquivalent (initialDictionary (n + 1)) D) (hs : s ∉ dictionaryBasis D) (t : K) :
    scale n * (dictionaryRayPoint D s t (Fin.last n) - dictionaryPoint D (Fin.last n)) =
      t * dictionaryObjectiveCoefficient D s := by
  change scale n * (dictionaryRayPoint D s t (Fin.last n) - dictionaryPoint D (Fin.last n)) =
    t * D.objCoeff s
  have h := D.value_add_smul_ray hs D.basicSolution t
  rw [value_eq_scale_mul_projectDictionary_last hD
    (D.isSolution_add_smul_ray hs D.isSolution_basicSolution t),
    project_along_dictionaryRay, D.value_basicSolution, objConst_eq_scale_mul_dictionaryPoint_last hD] at h
  rw [mul_sub, h, add_sub_cancel_left]

/-- On a nonzero move along a nonbasic line, the gradient is the positively rescaled
reduced cost, independent of the step length. -/
theorem nonbasicGradient_dictionaryRayPoint
    {D : ChvatalDictionary (Fin ((n + 1) + (n + 1))) K} {s : Fin ((n + 1) + (n + 1))}
    (hD : ChvatalEquivalent (initialDictionary (n + 1)) D)
    (hs : s ∉ dictionaryBasis D) {t : K} (ht : t ≠ 0) :
    nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s t) =
      dictionaryObjectiveCoefficient D s / scale n := by
  rw [nonbasicGradient_eq_projected_ray hD hs _ ht, eq_div_iff (scale_pos n).ne', mul_comm]
  simpa only [dictionaryRayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, add_sub_cancel_left]
    using scaled_objective_change_along_ray hD hs 1

end UWCommons.KleeMinty
