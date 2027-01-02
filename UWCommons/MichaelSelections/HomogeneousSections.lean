module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import UWCommons.MichaelSelections.EquivariantSelection

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Group.Circle

/-!
# Prescribed homogeneous sections of Banach quotients

A surjective bounded linear operator between real or complex Banach spaces
admits a continuous homogeneous right inverse. For the relative result,
suppose a closed subset of the codomain is stable under scalar multiplication
and carries a continuous homogeneous section with norm bound `C`. If
every vector admits an individual preimage with a norm bound `k < C`, the
prescribed map extends to a homogeneous section with the same bound `C`.
In particular, a Banach quotient map admits such an extension with bound
`1 + ε` for every positive `ε`.

The construction combines Proposition 7.2 and closed-set prescription in
Example 1.3* of Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.
The complex case uses the real construction followed by Haar averaging on
the unit circle. The unprescribed complex existence theorem is in PaperLib
as `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_apply`.
-/

public section

open Set Metric

namespace UWCommons.MichaelSelections

section Complex

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Relative quantitative version of the homogeneous right-inverse theorem
over the complex numbers. The closed prescribed set need only be stable under
scalar multiplication. -/
theorem exists_continuous_complex_rightInverse_extend_of_bound
    (T : E →L[ℂ] Y) (hT : Function.Surjective T) {k C : ℝ} (hC : 0 < C) (hkC : k < C)
    (hk : ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ k * ‖y‖)
    {A : Set Y} (hA : IsClosed A) (hAs : ∀ (c : ℂ) ⦃y : Y⦄, y ∈ A → c • y ∈ A)
    {g : C(A, E)} (hg : ∀ a : A, T (g a) = a.val ∧ ‖g a‖ ≤ C * ‖a.val‖)
    (hgs : ∀ (c : ℂ) (a : A), g ⟨c • a.val, hAs c a.property⟩ = c • g a) :
    ∃ f : C(Y, E), Function.RightInverse f T ∧ (∀ c : ℂ, ∀ y, f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ ≤ C * ‖y‖) ∧ f.restrict A = g := by
  have hAsℝ (r : ℝ) ⦃y : Y⦄ (hy : y ∈ A) : r • y ∈ A := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hAs (r : ℂ) hy
  have hgsℝ (r : ℝ) (a : A) : g ⟨r • a.val, hAsℝ r a.property⟩ = r • g a := by
    have heq : (⟨r • a.val, hAsℝ r a.property⟩ : A) =
        ⟨(r : ℂ) • a.val, hAs (r : ℂ) a.property⟩ :=
      Subtype.ext (RCLike.real_smul_eq_coe_smul (K := ℂ) r a.val)
    exact (congrArg g heq).trans
      ((hgs (r : ℂ) a).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) r (g a)).symm)
  obtain ⟨s, hs, hsr, hsbound, hsg⟩ :=
    exists_continuous_linearSurjection_rightInverse_extend_of_bound
      (T.restrictScalars ℝ) hT hC hkC hk hA hAsℝ hg hgsℝ
  let f := compactActionAverage Circle s
  have hf (y : Y) : T (f y) = y ∧ ‖f y‖ ≤ C * ‖y‖ := by
    let D := T ⁻¹' {y} ∩ closedBall 0 (C * ‖y‖)
    have hDclosed : IsClosed D :=
      (isClosed_singleton.preimage T.continuous).inter isClosed_closedBall
    have hDconv : Convex ℝ D :=
      ((convex_singleton y).linear_preimage (T.restrictScalars ℝ).toLinearMap).inter
        (convex_closedBall _ _)
    have h (a : Circle) : a⁻¹ • s (a • y) ∈ D := by
      have hTa : T (s (a • y)) = a • y := hs (a • y)
      refine ⟨?_, mem_closedBall_zero_iff.mpr ?_⟩
      · change T (a⁻¹ • s (a • y)) = y
        calc
          T (a⁻¹ • s (a • y)) = a⁻¹ • T (s (a • y)) := T.map_smul (↑(a⁻¹) : ℂ) _
          _ = y := by rw [hTa, inv_smul_smul]
      · simpa only [Circle.norm_smul] using hsbound (a • y)
    have hm := compactActionAverage_mem s y hDclosed hDconv h
    exact ⟨hm.1, mem_closedBall_zero_iff.mp hm.2⟩
  refine ⟨f, fun y ↦ (hf y).1, ?_, fun y ↦ (hf y).2, ?_⟩
  · intro c y
    by_cases hc : c = 0
    · have hf0 : f 0 = 0 := by
        simpa using compactActionAverage_real_smul (G := Circle) s 0 y (hsr 0)
      simp [hc, hf0]
    let a : Circle := ⟨c / (‖c‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
        div_self (norm_ne_zero_iff.mpr hc)]⟩
    have ha : (‖c‖ : ℂ) * (a : ℂ) = c :=
      mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
    calc
      f (c • y) = f (‖c‖ • a • y) := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Circle.smul_def, smul_smul]
        exact congrArg (fun z : ℂ ↦ f (z • y)) ha.symm
      _ = ‖c‖ • a • f y := by
        exact (compactActionAverage_real_smul s ‖c‖ (a • y) (hsr ‖c‖)).trans
          (congrArg (‖c‖ • ·) (compactActionAverage_smul s a y))
      _ = c • f y := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Circle.smul_def, smul_smul]
        exact congrArg (fun z : ℂ ↦ z • f y) ha
  · have hagree (y : A) : s y.val = g y := DFunLike.congr_fun hsg y
    refine ContinuousMap.ext fun y ↦ ?_
    change compactActionAverage Circle s y.val = g y
    rw [compactActionAverage_eq_of_equivariant_at s y.val, hagree y]
    intro a
    have ha : a • y.val ∈ A := hAs (a : ℂ) y.property
    rw [hagree ⟨a • y.val, ha⟩, hagree y]
    exact hgs (a : ℂ) y

end Complex

section ComplexQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Prescribed homogeneous representatives for a complex Banach quotient
extend with a norm bound arbitrarily close to the quotient norm. -/
theorem exists_complex_homogeneous_section_mkQL_extend (S : Submodule ℂ E)
    [IsClosed (S : Set E)] {ε : ℝ} (hε : 0 < ε)
    {A : Set (E ⧸ S)} (hA : IsClosed A)
    (hAs : ∀ (c : ℂ) ⦃y : E ⧸ S⦄, y ∈ A → c • y ∈ A)
    {g : C(A, E)} (hg : ∀ a : A, S.mkQL (g a) = a.val ∧ ‖g a‖ ≤ (1 + ε) * ‖a.val‖)
    (hgs : ∀ (c : ℂ) (a : A), g ⟨c • a.val, hAs c a.property⟩ = c • g a) :
    ∃ f : C(E ⧸ S, E), Function.RightInverse f S.mkQL ∧
      (∀ c : ℂ, ∀ y, f (c • y) = c • f y) ∧
      (∀ y, ‖f y‖ ≤ (1 + ε) * ‖y‖) ∧ f.restrict A = g := by
  refine exists_continuous_complex_rightInverse_extend_of_bound S.mkQL S.mkQ_surjective
    (k := 1 + ε / 2) (by positivity) (by linarith) ?_ hA hAs hg hgs
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, map_zero _, by simp⟩
  have hpos := mul_pos (half_pos hε) (norm_pos_iff.mpr hy)
  obtain ⟨x, hx, hxlt⟩ := Submodule.Quotient.norm_mk_lt y hpos
  exact ⟨x, hx, by linarith⟩

end ComplexQuotient

end UWCommons.MichaelSelections
