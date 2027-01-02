module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import UWCommons.MichaelSelections.PositiveLinearExtensions

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# A regular measure detecting a separable family

Arens, *Extensions of functions in fully normal spaces*, Pacific J. Math.
**2** (1952), 11–23, Theorem 6.1, p. 21, <https://doi.org/10.2140/pjm.1952.2.11>.
Let a fully normal Hausdorff space carry a finite Baire measure positive on
nonempty open sets. On a compact subset, every separable family of continuous
real functions admits a finite regular measure for which each nonzero
nonnegative member has strictly positive integral.

The proof extends the functions simultaneously by Arens's Theorem 5.2.
The integrals on the ambient space define a bounded linear functional on
the separable linear span of the family and the constants. Hahn–Banach
extends the functional without changing its norm or its value at one.
This implies positivity, so Riesz–Markov gives a representing measure
on the compact subset. Normality suffices, and only the measurability of
bounded continuous functions and positivity on nonempty cozero sets
are needed for the ambient measure.
-/

public section

open Set Topology TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported

namespace UWCommons.MichaelSelections

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private noncomputable def boundedIntegralLinearMap (μ : Measure X) [IsFiniteMeasure μ]
    (hm : ∀ f : X →ᵇ ℝ, Measurable f) : (X →ᵇ ℝ) →ₗ[ℝ] ℝ := by
  have hI (f : X →ᵇ ℝ) : Integrable f μ :=
    Integrable.of_bound (hm f).aestronglyMeasurable ‖f‖
      (.of_forall f.norm_coe_le_norm)
  exact
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add (hI f) (hI g)
      map_smul' := fun r f ↦ integral_smul r (f : X → ℝ) }

private theorem nonneg_of_apply_one_eq_norm {Y : Type*} [TopologicalSpace Y]
    {L : StrongDual ℝ (Y →ᵇ ℝ)} (hL : ‖L‖ ≤ L 1) {f : Y →ᵇ ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  let r := ‖f‖
  have hr : 0 ≤ r := norm_nonneg _
  have hbound : ‖r • (1 : Y →ᵇ ℝ) - f‖ ≤ r := by
    apply (BoundedContinuousFunction.norm_le hr).mpr
    intro y
    change ‖r * 1 - f y‖ ≤ r
    have hy : f y ≤ r := (le_abs_self _).trans (f.norm_coe_le_norm y)
    rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)]
    exact sub_le_self _ (hf y)
  have h : L (r • (1 : Y →ᵇ ℝ) - f) ≤ r * L 1 := by
    calc
      L (r • (1 : Y →ᵇ ℝ) - f) ≤ ‖L (r • (1 : Y →ᵇ ℝ) - f)‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖r • (1 : Y →ᵇ ℝ) - f‖ := L.le_opNorm _
      _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hbound (norm_nonneg L)
      _ ≤ r * L 1 := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right hL hr
  rw [map_sub, map_smul, smul_eq_mul] at h
  linarith

set_option maxSynthPendingDepth 2 in
/-- A measure representing ambient integrals of the positive linear extensions
from a nonempty compact subset. It has the same mass as the ambient measure. -/
theorem exists_regular_measure_integral_extension [NormalSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasure μ] (hm : ∀ f : X →ᵇ ℝ, Measurable f)
    {A : Set X} (hA : IsCompact A) (hne : A.Nonempty)
    [MeasurableSpace A] [BorelSpace A]
    (S : Submodule ℝ (A →ᵇ ℝ)) [SeparableSpace S] (h1 : 1 ∈ S) :
    ∃ T : S →ₗᵢ[ℝ] (X →ᵇ ℝ), ∃ ν : Measure A, ν.Regular ∧
      ν univ = μ univ ∧
      (∀ (f : S) (a : A), T f a = f.val a) ∧
      (∀ f : S, (∀ a, 0 ≤ f.val a) → ∀ x, 0 ≤ T f x) ∧
      ∀ f : S, ∫ a, f.val a ∂ν = ∫ x, T f x ∂μ := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨T, hT, hpos, hrange⟩ :=
    exists_positive_linearIsometry_bounded_extension_of_separable_submodule hA.isClosed S
  let oneS : S := ⟨1, h1⟩
  have hTone : T oneS = 1 := by
    have hr : range (T oneS) ⊆ closure (convexHull ℝ ({1} : Set ℝ)) := by
      have he : range oneS.val = ({1} : Set ℝ) := by
        ext r
        constructor
        · rintro ⟨a, rfl⟩; simp [oneS]
        · rintro hr
          exact ⟨⟨hne.some, hne.some_mem⟩, (mem_singleton_iff.mp hr).symm⟩
      rw [← he]
      exact hrange hne oneS
    exact BoundedContinuousFunction.ext fun x ↦ by
      change T oneS x = 1
      have h := hr (mem_range_self x)
      simpa only [convexHull_singleton, closure_singleton, mem_singleton_iff] using h
  let L₀ := (boundedIntegralLinearMap μ hm).comp T.toLinearMap
  have hB (f : S) : ‖L₀ f‖ ≤ μ.real univ * ‖f‖ := by
    calc
      ‖L₀ f‖ ≤ ‖T f‖ * μ.real univ :=
        norm_integral_le_of_norm_le_const (.of_forall (T f).norm_coe_le_norm)
      _ = μ.real univ * ‖f‖ := by rw [T.norm_map, mul_comm]
  let L : StrongDual ℝ S := L₀.mkContinuous (μ.real univ) hB
  obtain ⟨G, hG, hnorm⟩ := exists_extension_norm_eq S L
  have hG1 : G 1 = μ.real univ := by
    calc
      G 1 = L oneS := hG oneS
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        change (∫ x, T oneS x ∂μ) = _
        simp [hTone]
      _ = μ.real univ := by simp [integral_const]
  have hGnorm : ‖G‖ ≤ G 1 := by
    rw [hG1, hnorm]
    exact L.opNorm_le_bound measureReal_nonneg hB
  let Λ : C_c(A, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ G f.toBoundedContinuousFunction
      map_add' := fun f g ↦ by
        have h : (f + g).toBoundedContinuousFunction =
            f.toBoundedContinuousFunction + g.toBoundedContinuousFunction :=
          BoundedContinuousFunction.ext fun _ ↦ rfl
        rw [h, map_add]
      map_smul' := fun r f ↦ by
        have h : (r • f).toBoundedContinuousFunction = r • f.toBoundedContinuousFunction :=
          BoundedContinuousFunction.ext fun _ ↦ rfl
        rw [h, map_smul]
        rfl
      monotone' := by
        intro f g h
        apply le_of_sub_nonneg
        rw [← map_sub]
        exact nonneg_of_apply_one_eq_norm hGnorm fun a ↦ sub_nonneg.mpr (h a) }
  let ν := RealRMK.rieszMeasure Λ
  have hν (f : A →ᵇ ℝ) : ∫ a, f a ∂ν = G f := by
    let g := CompactlySupportedContinuousMap.continuousMapEquiv f.toContinuousMap
    exact RealRMK.integral_rieszMeasure Λ g
  have hmass : ν univ = μ univ := by
    have hi : ν.real univ = μ.real univ := by simpa [hG1] using hν 1
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hi
  exact ⟨T, ν, inferInstance, hmass, hT, hpos, fun f ↦ (hν f.val).trans (hG f)⟩

/-- Arens, Theorem 6.1, p. 21. A finite regular measure on the compact subset
detects every nonzero nonnegative function in the separable prescribed family. -/
theorem exists_regular_measure_integral_pos_of_isSeparable [NormalSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasure μ] (hm : ∀ f : X →ᵇ ℝ, Measurable f)
    (hμ : ∀ f : X →ᵇ ℝ, f ≠ 0 → 0 < μ (Function.support f))
    {A : Set X} (hA : IsCompact A) [MeasurableSpace A] [BorelSpace A]
    (S : Set (A →ᵇ ℝ)) (hS : IsSeparable S) :
    ∃ ν : Measure A, ν.Regular ∧ IsFiniteMeasure ν ∧
      ∀ f ∈ S, (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < ∫ a, f a ∂ν := by
  rcases A.eq_empty_or_nonempty with hA₀ | hne
  · refine ⟨0, inferInstance, inferInstance, fun f _ _ hf ↦ ?_⟩
    exact (hf (BoundedContinuousFunction.ext fun a ↦ False.elim (by simpa [hA₀] using a.property))).elim
  let L := Submodule.span ℝ (insert 1 S)
  have hsep : IsSeparable (insert 1 S) := by
    rw [← singleton_union]
    exact (countable_singleton (1 : A →ᵇ ℝ)).isSeparable.union hS
  have : SeparableSpace L := (hsep.span (R := ℝ)).separableSpace
  have h1 : 1 ∈ L := Submodule.subset_span (mem_insert _ _)
  obtain ⟨T, ν, hν, hmass, hT, hpos, hI⟩ :=
    exists_regular_measure_integral_extension μ hm hA hne L h1
  have hνfin : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine ⟨ν, hν, hνfin, fun f hf hf₀ hfne ↦ ?_⟩
  let g : L := ⟨f, Submodule.subset_span (mem_insert_of_mem _ hf)⟩
  have hg : T g ≠ 0 := by
    intro h
    apply hfne
    exact BoundedContinuousFunction.ext fun a ↦ by
      have ha := hT g a
      rw [h] at ha
      exact ha.symm
  have hint : Integrable (T g) μ := Integrable.of_bound (hm (T g)).aestronglyMeasurable ‖T g‖
    (.of_forall (T g).norm_coe_le_norm)
  rw [show (∫ a, f a ∂ν) = ∫ x, T g x ∂μ from hI g]
  exact (integral_pos_iff_support_of_nonneg (hpos g hf₀) hint).mpr (hμ (T g) hg)

open scoped unitInterval in
/-- Arens, p. 21, after Theorem 6.1. A closed subset of the compact cube has no
finite measure that detects every nonzero nonnegative continuous function.
The disjoint clopen coordinate vertices would all have positive measure. -/
theorem exists_closedSubset_cube_no_finite_measure_detects_continuous :
    ∃ A : Set (ℝ → I), IsClosed A ∧
      letI : MeasurableSpace A := borel A
      ¬ ∃ ν : Measure A, IsFiniteMeasure ν ∧
        ∀ f : A →ᵇ ℝ, (∀ a, 0 ≤ f a) → f ≠ 0 → 0 < ∫ a, f a ∂ν := by
  classical
  obtain ⟨A, hA, C, hclopen, hne, hdisj⟩ := exists_closedSubset_cube_disjoint_clopens
  refine ⟨A, hA, ?_⟩
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  rintro ⟨ν, hν, hd⟩
  have hmeas (i : ℝ) : MeasurableSet (C i) := (hclopen i).isOpen.measurableSet
  have hpos (i : ℝ) : 0 < ν (C i) := by
    let f := BoundedContinuousFunction.indicator (C i) (hclopen i)
    have hf : (∀ a, 0 ≤ f a) := fun a ↦ by
      by_cases ha : a ∈ C i <;> simp [f, ha]
    have hfne : f ≠ 0 := by
      obtain ⟨a, ha⟩ := hne i
      intro heq
      have h := DFunLike.congr_fun heq a
      simp [f, ha] at h
    have hp := hd f hf hfne
    change 0 < ∫ a, (C i).indicator (1 : A → ℝ) a ∂ν at hp
    rw [integral_indicator_one (hmeas i)] at hp
    exact (ENNReal.toReal_pos_iff.mp hp).1
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hmeas hdisj
  exact not_countable (countable_univ_iff.mp (hcount.mono fun i _ ↦ hpos i))

end UWCommons.MichaelSelections
