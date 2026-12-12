module

public import Mathlib.Analysis.Convex.Extreme
public import UWCommons.KleeMinty.NormalizedDictionary
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith
import UWCommons.KleeMinty.Convex

/-!
# Transporting a Dantzig pivot to a normalized edge segment

The dictionary chooses the entering variable and the leaving row. Normalization
takes its ray to a direction in the deformed cube. Exactly the step lengths
between zero and the minimum ratio are feasible on this line. The result
describes the entire pivot segment, including zero-length steps for general
equivalent dictionaries.
-/

public section

open Set Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Chvatal

open DeformedCube

omit [IsStrictOrderedRing K] in
/-- A selected Dantzig pivot enters a positive maximal reduced cost and leaves a
limiting row of minimum ratio. The signs and basis memberships apply to the
dictionary before pivoting. -/
theorem dantzigStep_pivot_facts {ι : Type*} [Fintype ι] [LinearOrder ι]
    {D : Dictionary ι K} {r s : ι} (h : D.dantzigStep = .pivot r s) :
    s ∉ D.basis ∧ 0 < D.objCoeff s ∧ (∀ u ∉ D.basis, D.objCoeff u ≤ D.objCoeff s) ∧
      r ∈ D.basis ∧ D.coeff r s < 0 ∧
      ∀ u ∈ D.basis, D.coeff u s < 0 → D.ratio s r ≤ D.ratio s u := by
  obtain ⟨he, hl⟩ := D.dantzigStep_eq_pivot_iff.mp h
  obtain ⟨hs, hpos, hmax, _⟩ := D.dantzigEntering_eq_some_iff.mp he
  obtain ⟨hr, hc, hmin, _⟩ := D.blandLeaving_eq_some_iff.mp hl
  exact ⟨hs, hpos, hmax, hr, hc, hmin⟩

variable {n : ℕ} {D : Dictionary (Fin (n + n)) K} {r s : Fin (n + n)}

/-- Move by `t` in the normalized direction associated with a nonbasic variable. -/
def dictionaryRayPoint (D : Dictionary (Fin (n + n)) K) (s : Fin (n + n)) (t : K) :
    Fin n → K :=
  dictionaryPoint D + t • projectDictionary n (D.ray s)

@[simp] theorem dictionaryRayPoint_zero (D : Dictionary (Fin (n + n)) K) (s : Fin (n + n)) :
    dictionaryRayPoint D s 0 = dictionaryPoint D := by
  simp [dictionaryRayPoint]

private theorem project_along_dictionaryRay (D : Dictionary (Fin (n + n)) K)
    (s : Fin (n + n)) (t : K) :
    projectDictionary n (D.basicSolution + t • D.ray s) = dictionaryRayPoint D s t := by
  rw [map_add, map_smul, dictionaryRayPoint, dictionaryPoint]

/-- The ratio step gives exactly the projected basic solution after pivoting. -/
theorem dictionaryPoint_pivot (hr : r ∈ D.basis) (hs : s ∉ D.basis) (hc : D.coeff r s ≠ 0) :
    dictionaryPoint (D.pivot r s) = dictionaryRayPoint D s (D.ratio s r) := by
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
theorem segment_dictionaryPoint_pivot (hD : D.Feasible) (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : D.coeff r s < 0) :
    segment K (dictionaryPoint D) (dictionaryPoint (D.pivot r s)) =
      dictionaryRayPoint D s '' Icc 0 (D.ratio s r) := by
  rw [dictionaryPoint_pivot hr hs hc.ne]
  exact segment_dictionaryRayPoint (D.ratio_nonneg hD hr hc)

/-- The selected Dantzig pivot realizes the segment up to its minimum-ratio step. -/
theorem segment_dictionaryPoint_dantzigPivot (hD : D.Feasible) (hstep : D.dantzigStep = .pivot r s) :
    segment K (dictionaryPoint D) (dictionaryPoint (D.pivot r s)) =
      dictionaryRayPoint D s '' Icc 0 (D.ratio s r) := by
  obtain ⟨hs, _, _, hr, hc, _⟩ := dantzigStep_pivot_facts hstep
  exact segment_dictionaryPoint_pivot hD hr hs hc

/-- Lift the normalized line back to the dictionary. The entering variable has value
`t`, and the other nonbasic variables retain their value zero. -/
theorem liftDictionary_dictionaryRayPoint (hD : (initialDictionary n).Equivalent D)
    (hs : s ∉ D.basis) (t : K) :
    liftDictionary (dictionaryRayPoint D s t) = D.basicSolution + t • D.ray s := by
  rw [← project_along_dictionaryRay]
  exact liftDictionary_projectDictionary hD (D.isSolution_add_smul_ray hs D.isSolution_basicSolution t)

/-- The signed parameter `t` is the value of the entering variable in the
original dictionary units, including on the extension of the line outside the
feasible region. -/
theorem liftDictionary_dictionaryRayPoint_self (hD : (initialDictionary n).Equivalent D)
    (hs : s ∉ D.basis) (t : K) : liftDictionary (dictionaryRayPoint D s t) s = t := by
  rw [liftDictionary_dictionaryRayPoint hD hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.basicSolution_of_notMem hs,
    D.ray_self, mul_one, zero_add]

/-- A positive ray parameter at an extreme point is the last feasible parameter.
Otherwise the extreme point would lie strictly between the starting point and
a farther feasible point on the same line. -/
theorem feasible_dictionaryRayPoint_iff_of_extreme (hD : (initialDictionary n).Equivalent D)
    (hx : dictionaryPoint D ∈ feasibleSet (1 / 10 : K) n) (hs : s ∉ D.basis) {b : K}
    (hb : 0 < b) (hvertex : dictionaryRayPoint D s b ∈ (feasibleSet (1 / 10 : K) n).extremePoints K)
    {t : K} : dictionaryRayPoint D s t ∈ feasibleSet (1 / 10 : K) n ↔ t ∈ Icc 0 b := by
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
    have heq := hvertex.2 hx ht hbetween
    rw [← dictionaryRayPoint_zero D s] at heq
    have hparam := congrArg (fun y => liftDictionary y s) heq
    simp only [liftDictionary_dictionaryRayPoint_self hD hs] at hparam
    exact hb.ne' hparam.symm
  · intro ht
    apply (convex_feasibleSet (1 / 10) n).segment_subset hx hvertex.1
    rw [segment_dictionaryRayPoint hb.le]
    exact mem_image_of_mem _ ht

/-- For any nonbasic entrant and any feasible minimum-ratio row, the ratio
test gives exactly the feasible step lengths on the normalized line. -/
theorem feasible_dictionaryRayPoint_iff (hD : (initialDictionary n).Equivalent D)
    (hfeas : D.Feasible) (hs : s ∉ D.basis) (hr : r ∈ D.basis) (hc : D.coeff r s < 0)
    (hmin : ∀ i ∈ D.basis, D.coeff i s < 0 → D.ratio s r ≤ D.ratio s i) {t : K} :
    FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (D.ratio s r) := by
  constructor
  · intro ht
    have hmem := (liftDictionary_mem_feasibleSet_iff hD _).mpr ht
    rw [liftDictionary_dictionaryRayPoint hD hs t] at hmem
    have hn := ((D.mem_feasibleSet).mp hmem).2
    have hnₛ := hn s
    have hnᵣ := hn r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      D.basicSolution_of_notMem hs, D.ray_self, mul_one, zero_add] at hnₛ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      D.basicSolution_of_mem hr, D.ray_of_mem hr hs] at hnᵣ
    refine ⟨hnₛ, (le_div_iff₀ (neg_pos.mpr hc)).mpr ?_⟩
    linarith
  · intro ht
    have hx := feasible_dictionaryPoint hD hfeas
    have hy := feasible_dictionaryPoint (hD.trans (D.equivalent_pivot hr hs hc.ne))
      (D.feasible_pivot hfeas hr hs hc hmin)
    apply (convex_feasibleSet (1 / 10) n).segment_subset hx hy
    rw [segment_dictionaryPoint_pivot hfeas hr hs hc]
    exact mem_image_of_mem _ ht

/-- The ratio test for a Dantzig pivot bounds exactly the feasible step lengths. -/
theorem feasible_dictionaryRayPoint_dantzig_iff (hD : (initialDictionary n).Equivalent D)
    (hfeas : D.Feasible) (hstep : D.dantzigStep = .pivot r s) {t : K} :
    FeasibleOver (1 / 10) (dictionaryRayPoint D s t) ↔ t ∈ Icc 0 (D.ratio s r) := by
  obtain ⟨hs, _, _, hr, hc, hmin⟩ := dantzigStep_pivot_facts hstep
  exact feasible_dictionaryRayPoint_iff hD hfeas hs hr hc hmin

/-- When all nonbasic variables except `s` vanish, the point is on the line of `s`.
The value of `s` is the line parameter. -/
theorem eq_dictionaryRayPoint_of_other_nonbasic_zero
    (hD : (initialDictionary n).Equivalent D) (hs : s ∉ D.basis) (y : Fin n → K)
    (hz : ∀ u ∉ D.basis, u ≠ s → liftDictionary y u = 0) :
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
@[expose] def nonbasicGradient (D : Dictionary (Fin (n + n)) K)
    (i : Fin n) (s : Fin (n + n)) (y : Fin n → K) : K :=
  (y i - dictionaryPoint D i) / liftDictionary y s

theorem nonbasicGradient_eq_zero_of_lift_eq_zero (D : Dictionary (Fin (n + n)) K)
    (i : Fin n) (s : Fin (n + n)) {y : Fin n → K} (hy : liftDictionary y s = 0) :
    nonbasicGradient D i s y = 0 := by
  rw [nonbasicGradient, hy, div_zero]

/-- Each nonzero move on a nonbasic ray measures its directional slope. -/
theorem nonbasicGradient_eq_projected_ray (hD : (initialDictionary n).Equivalent D)
    (hs : s ∉ D.basis) (i : Fin n) {t : K} (ht : t ≠ 0) :
    nonbasicGradient D i s (dictionaryRayPoint D s t) = projectDictionary n (D.ray s) i := by
  rw [nonbasicGradient, liftDictionary_dictionaryRayPoint_self hD hs]
  simp only [dictionaryRayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_sub_cancel_left, mul_div_cancel_left₀ _ ht]

/-- The normalized last-coordinate objective changes at the dictionary's reduced
cost divided by the final coordinate's scale. -/
theorem scaled_objective_change_along_ray
    {D : Dictionary (Fin ((n + 1) + (n + 1))) K} {s : Fin ((n + 1) + (n + 1))}
    (hD : (initialDictionary (n + 1)).Equivalent D) (hs : s ∉ D.basis) (t : K) :
    scale n * (dictionaryRayPoint D s t (Fin.last n) - dictionaryPoint D (Fin.last n)) =
      t * D.objCoeff s := by
  have h := D.value_add_smul_ray hs D.basicSolution t
  rw [value_eq_scale_mul_projectDictionary_last hD
    (D.isSolution_add_smul_ray hs D.isSolution_basicSolution t),
    project_along_dictionaryRay, D.value_basicSolution, objConst_eq_scale_mul_dictionaryPoint_last hD] at h
  rw [mul_sub, h, add_sub_cancel_left]

/-- On a nonzero move along a nonbasic line, the gradient is the positively rescaled
reduced cost, independent of the step length. -/
theorem nonbasicGradient_dictionaryRayPoint
    {D : Dictionary (Fin ((n + 1) + (n + 1))) K} {s : Fin ((n + 1) + (n + 1))}
    (hD : (initialDictionary (n + 1)).Equivalent D) (hs : s ∉ D.basis) {t : K} (ht : t ≠ 0) :
    nonbasicGradient D (Fin.last n) s (dictionaryRayPoint D s t) = D.objCoeff s / scale n := by
  rw [nonbasicGradient, liftDictionary_dictionaryRayPoint_self hD hs]
  apply (div_eq_div_iff ht (scale_pos n).ne').mpr
  rw [mul_comm _ (scale n), scaled_objective_change_along_ray hD hs, mul_comm]

end UWCommons.KleeMinty
