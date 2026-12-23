module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import PaperLib.Analysis.Normed.BestApproximation
public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.Complement
import PaperLib.Analysis.SequenceSpace.KoetheDual

/-!
# Homogeneous sections need not be linear

The footnote to Corollary 1 of Ernest Michael, *Selected Selection Theorems*,
Amer. Math. Monthly **63** (1956), p. 233, <https://doi.org/10.2307/2310346>,
points out that a continuous linear section would make the kernel complemented.
The quotient map from ℓ∞ onto ℓ∞ modulo the sequences vanishing at infinity
has a continuous homogeneous section by Proposition 7.2 of *Continuous
Selections. I*, <https://doi.org/10.2307/1969615>. It has no continuous linear
section, by Phillips's lemma in PaperLib.

Proposition 7.2 also gives homogeneous sections of Banach quotient maps whose
norm bound is arbitrarily close to one. The bound one requires a minimizer
in every coset, and the hyperplane given by the dyadic functional on the
sequences vanishing at infinity supplies a counterexample.
-/

public section

open Set Filter Topology
open scoped lp ENNReal ZeroAtInfty

namespace UWCommons.MichaelSelections

section QuotientSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every real Banach quotient by a closed subspace admits a continuous
homogeneous choice of representatives within a factor `1 + ε` of the
quotient norm. -/
theorem exists_homogeneous_section_mkQL_norm_le [CompleteSpace E] (S : Submodule ℝ E)
    [IsClosed (S : Set E)] {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(E ⧸ S, E), Function.RightInverse f S.mkQL ∧
      (∀ (a : ℝ) (y : E ⧸ S), f (a • y) = a • f y) ∧
      ∀ y, ‖f y‖ ≤ (1 + ε) * ‖y‖ := by
  apply exists_continuous_linearSurjection_rightInverse_of_bound S.mkQL S.mkQ_surjective
    (k := 1 + ε / 2) (by positivity) (by linarith)
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, map_zero _, by simp⟩
  have hpos : 0 < ε / 2 * ‖y‖ := mul_pos (half_pos hε) (norm_pos_iff.mpr hy)
  obtain ⟨x, hx, hxlt⟩ := Submodule.Quotient.norm_mk_lt y hpos
  exact ⟨x, hx, by linarith⟩

/-- A quotient map has a norm-nonincreasing section as a function exactly
when the subspace is proximinal, meaning that every coset has a
representative of minimum norm. -/
theorem exists_norm_le_section_mkQL_iff_isProximinal
    (S : Submodule ℝ E) [IsClosed (S : Set E)] :
    (∃ f : (E ⧸ S) → E, Function.RightInverse f S.mkQL ∧ ∀ y, ‖f y‖ ≤ ‖y‖) ↔
      NormedSpace.IsProximinal (S : Set E) := by
  have hnorm (x : E) : ‖S.mkQL x‖ = Metric.infDist x (S : Set E) :=
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x
  constructor
  · rintro ⟨f, hf, hle⟩
    apply NormedSpace.isProximinal_iff.mpr
    intro x
    let y := f (S.mkQL x)
    have hy : S.mkQL y = S.mkQL x := hf _
    have hxy : (Submodule.Quotient.mk x : E ⧸ S) = Submodule.Quotient.mk y := hy.symm
    refine ⟨x - y, (Submodule.Quotient.eq S).mp hxy, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, ← hnorm]
    have hlow : ‖S.mkQL y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le S y
    exact le_antisymm (hle _) (hy ▸ hlow)
  · intro hp
    have h (y : E ⧸ S) : ∃ z, S.mkQL z = y ∧ ‖z‖ ≤ ‖y‖ := by
      obtain ⟨x, rfl⟩ := (show Function.Surjective S.mkQL from S.mkQ_surjective) y
      obtain ⟨w, hw, hdist⟩ := NormedSpace.isProximinal_iff.mp hp x
      have hw0 : S.mkQL w = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hw
      refine ⟨x - w, by rw [map_sub, hw0, sub_zero], ?_⟩
      rw [← dist_eq_norm, hdist, hnorm]
    choose f hf hle using h
    exact ⟨f, hf, hle⟩

/-- The factor in the homogeneous quotient-section estimate cannot generally be
taken to be one. This holds even for the quotient by a closed hyperplane of
the real sequences vanishing at infinity. -/
theorem dyadicKernelQuotient_hasAlmostNormPreservingSection_noNormPreservingSection :
    let S := LinearMap.ker NormedSpace.dyadicFunctional.toLinearMap
    letI : IsClosed (S : Set C₀(ℕ, ℝ)) := NormedSpace.isClosed_ker_dyadicFunctional
    (∀ ε : ℝ, 0 < ε → ∃ f : C(C₀(ℕ, ℝ) ⧸ S, C₀(ℕ, ℝ)), Function.RightInverse f S.mkQL ∧
      (∀ (a : ℝ) (y : C₀(ℕ, ℝ) ⧸ S), f (a • y) = a • f y) ∧
      ∀ y, ‖f y‖ ≤ (1 + ε) * ‖y‖) ∧
    ¬ ∃ f : (C₀(ℕ, ℝ) ⧸ S) → C₀(ℕ, ℝ), Function.RightInverse f S.mkQL ∧
      ∀ y, ‖f y‖ ≤ ‖y‖ := by
  intro S
  have : IsClosed (S : Set C₀(ℕ, ℝ)) := NormedSpace.isClosed_ker_dyadicFunctional
  exact ⟨fun _ hε ↦ exists_homogeneous_section_mkQL_norm_le S hε,
    fun h ↦ NormedSpace.not_isProximinal_ker_dyadicFunctional
      ((exists_norm_le_section_mkQL_iff_isProximinal S).mp h)⟩

end QuotientSections

/-- The copy of the sequences vanishing at infinity in the real bounded
sequence space. -/
noncomputable def vanishingSequenceSubmodule : Submodule ℝ ℓ^∞(ℕ, ℝ) :=
  (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)).toLinearMap.range

theorem isClosed_vanishingSequenceSubmodule :
    IsClosed (vanishingSequenceSubmodule : Set ℓ^∞(ℕ, ℝ)) :=
  (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)).isometry.isClosedEmbedding.isClosed_range

/-- The quotient of ℓ∞ by the sequences vanishing at infinity has a
continuous homogeneous section and has no continuous linear section. -/
theorem vanishingSequenceQuotient_hasHomogeneousSection_noLinearSection :
    let Q := ℓ^∞(ℕ, ℝ) ⧸ vanishingSequenceSubmodule
    let q : ℓ^∞(ℕ, ℝ) →L[ℝ] Q := vanishingSequenceSubmodule.mkQL
    (∃ f : C(Q, ℓ^∞(ℕ, ℝ)), Function.RightInverse f q ∧
      ∀ a : ℝ, ∀ y, f (a • y) = a • f y) ∧
    ¬ ∃ s : Q →L[ℝ] ℓ^∞(ℕ, ℝ), Function.RightInverse s q := by
  intro Q q
  have hclosed := isClosed_vanishingSequenceSubmodule
  constructor
  · obtain ⟨f, _, _, hf, hh, _⟩ :=
      exists_continuous_linearSurjection_rightInverse q vanishingSequenceSubmodule.mkQ_surjective
    exact ⟨f, hf, hh⟩
  · rintro ⟨s, hs⟩
    have hker : q.ker = vanishingSequenceSubmodule := vanishingSequenceSubmodule.ker_mkQ
    have hc := q.closedComplemented_ker_of_rightInverse s hs
    rw [hker] at hc
    obtain ⟨P, hP⟩ := hc
    let j := ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)
    have hj_inj : Function.Injective j.toContinuousLinearMap.rangeRestrict :=
      fun x y hxy ↦ j.injective (congrArg Subtype.val hxy)
    have hj_surj : Function.Surjective j.toContinuousLinearMap.rangeRestrict := by
      intro x
      obtain ⟨y, hy⟩ := x.property
      exact ⟨y, Subtype.ext hy⟩
    have : CompleteSpace (↑vanishingSequenceSubmodule : Type) := hclosed.completeSpace_coe
    let e : C₀(ℕ, ℝ) ≃L[ℝ] vanishingSequenceSubmodule :=
      ContinuousLinearEquiv.ofBijective j.toContinuousLinearMap.rangeRestrict
        (LinearMap.ker_eq_bot.mpr hj_inj) (LinearMap.range_eq_top.mpr hj_surj)
    let retraction : ℓ^∞(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) := e.symm.toContinuousLinearMap.comp P
    have hr (x : C₀(ℕ, ℝ)) : retraction (j x) = x := by
      have h : (e x).val = j x := rfl
      change e.symm (P (j x)) = x
      rw [← h, hP (e x), e.symm_apply_apply]
    have hnorm (n : ℕ) : ‖retraction (lp.single ∞ n 1)‖ = 1 := by
      let x : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single n 1
      have hx : j x = lp.single ∞ n 1 := by
        ext i
        simp [j, x, ZeroAtInftyContinuousMap.toLpInfty_apply,
          ZeroAtInftyContinuousMap.single_apply, lp.single_apply, Pi.single_apply]
      rw [← hx, hr]
      rw [← j.norm_map, hx, lp.norm_single ENNReal.zero_lt_top]
      norm_num
    have hlim := SequenceSpace.tendsto_apply_single_zero_of_clm_c0 retraction
    simp only [hnorm] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- The Fréchet derivative of a local section of a continuous linear
operator is itself a continuous linear right inverse. -/
theorem rightInverse_of_hasFDerivAt_local_section
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : E →L[ℝ] Y) {y : Y} {f : Y → E} {L : Y →L[ℝ] E}
    (hf : HasFDerivAt f L y) (hsection : (q ∘ f) =ᶠ[𝓝 y] id) :
    Function.RightInverse L q := by
  have h : HasFDerivAt (id : Y → Y) (q.comp L) y :=
    ((q.hasFDerivAt).comp y hf).congr_of_eventuallyEq hsection.symm
  have heq : q.comp L = ContinuousLinearMap.id ℝ Y := h.unique (hasFDerivAt_id y)
  intro z
  exact DFunLike.congr_fun heq z

attribute [local instance] isClosed_vanishingSequenceSubmodule in
/-- For the quotient of ℓ∞ by c₀, a local right inverse cannot be Fréchet
differentiable at any point of its domain. This strengthens the obstruction
in the footnote to Corollary 1 of Michael's *Selected Selection Theorems*. -/
theorem vanishingSequenceQuotient_not_differentiableAt_local_section
    (y : ℓ^∞(ℕ, ℝ) ⧸ vanishingSequenceSubmodule)
    (f : (ℓ^∞(ℕ, ℝ) ⧸ vanishingSequenceSubmodule) → ℓ^∞(ℕ, ℝ))
    (hf : (vanishingSequenceSubmodule.mkQL ∘ f) =ᶠ[𝓝 y] id) :
    ¬ DifferentiableAt ℝ f y := by
  intro hd
  have hs : Function.RightInverse (fderiv ℝ f y) vanishingSequenceSubmodule.mkQL :=
    rightInverse_of_hasFDerivAt_local_section vanishingSequenceSubmodule.mkQL
      (y := y) (f := f) hd.hasFDerivAt hf
  exact vanishingSequenceQuotient_hasHomogeneousSection_noLinearSection.2
    ⟨fderiv ℝ f y, hs⟩

end UWCommons.MichaelSelections
