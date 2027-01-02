module

public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Quadratic relations in simultaneous extension

Richard Arens, *Extensions of functions in fully normal spaces*,
Pacific J. Math. **2** (1952), 11–23, p. 12,
<https://doi.org/10.2140/pjm.1952.2.11>, credits Yoshizawa for the following
criterion. For a closed subset of a compact Hausdorff space, simultaneous
linear and order-preserving extension of all continuous real functions
that also preserves quadratic polynomial relations is possible exactly
when the subset is a retract. Square preservation is sufficient. The
proof identifies multiplicative functionals with point evaluations
using Mathlib's character-space homeomorphism.

A quantitative version allows the operator to have a uniform square
defect strictly below `8 / 9` on functions bounded in absolute value by
one. Its representing probability measures then each have a unique
atom of mass greater than one half. These atoms give a continuous
retraction because the integral of a continuous cutoff detects any
open neighborhood of the dominant atom.
-/

public section

open Set Topology MeasureTheory
open scoped CompactlySupported ENNReal

namespace UWCommons.MichaelSelections

section Exact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y]

/-- Every real-linear unital map on continuous scalar functions preserving
squares acts by precomposition with a continuous map. -/
theorem exists_comp_eq_of_linearMap_preserves_sq
    (T : C(Y, ℝ) →ₗ[ℝ] C(X, ℝ)) (hone : T 1 = 1) (hsq : ∀ f, T (f ^ 2) = T f ^ 2) :
    ∃ r : C(X, Y), ∀ f, T f = f.comp r := by
  have hmul (f g : C(Y, ℝ)) (x : X) : T (f * g) x = T f x * T g x := by
    have hpol : (f + g) ^ 2 = f ^ 2 + g ^ 2 + (2 : ℝ) • (f * g) := by
      ext y
      change (f y + g y) ^ 2 = f y ^ 2 + g y ^ 2 + 2 * (f y * g y)
      ring
    have h := DFunLike.congr_fun (hsq (f + g)) x
    rw [hpol, map_add, map_add, map_smul, hsq f, hsq g, map_add] at h
    change T f x ^ 2 + T g x ^ 2 + 2 * T (f * g) x = (T f x + T g x) ^ 2 at h
    linarith
  let Φ (x : X) : C(Y, ℝ) →ₐ[ℝ] ℝ :=
    { toFun := fun f ↦ T f x
      map_zero' := DFunLike.congr_fun T.map_zero x
      map_one' := DFunLike.congr_fun hone x
      map_add' := fun f g ↦ DFunLike.congr_fun (T.map_add f g) x
      map_mul' := fun f g ↦ hmul f g x
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_self, T.map_smul, hone]
        simp }
  let χ (x : X) : WeakDual.characterSpace ℝ C(Y, ℝ) :=
    WeakDual.CharacterSpace.equivAlgHom.symm (Φ x)
  have hχ : Continuous χ := by
    exact (WeakDual.continuous_of_continuous_eval fun f ↦ (T f).continuous).subtype_mk _
  let e := WeakDual.CharacterSpace.homeoEval Y ℝ
  let r : C(X, Y) := ⟨fun x ↦ e.symm (χ x), e.symm.continuous.comp hχ⟩
  refine ⟨r, fun f ↦ ContinuousMap.ext fun x ↦ ?_⟩
  have hleft : χ x f = T f x := by
    change WeakDual.CharacterSpace.equivAlgHom.symm (Φ x) f = T f x
    rw [WeakDual.CharacterSpace.equivAlgHom_symm_coe]
    rfl
  have hright : e (r x) f = f (r x) := rfl
  exact hleft.symm.trans ((congrArg (fun c : WeakDual.characterSpace ℝ C(Y, ℝ) ↦ c f)
    (e.apply_symm_apply (χ x))).symm.trans hright)

/-- The quadratic-extension criterion credited to Yoshizawa by Arens,
p. 12. A continuous retraction induces a unital, positive extension
preserving all products, and preservation of squares already gives a retraction. -/
theorem exists_retraction_iff_exists_squarePreserving_extension [T2Space X] {A : Set X}
    (hA : IsCompact A) :
    (∃ r : C(X, A), ∀ a : A, r a = a) ↔
      ∃ T : C(A, ℝ) →ₗ[ℝ] C(X, ℝ), T 1 = 1 ∧
        (∀ f, T (f ^ 2) = T f ^ 2) ∧
        (∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ T f x) ∧
        ∀ (f : C(A, ℝ)) (a : A), T f a = f a := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  constructor
  · rintro ⟨r, hr⟩
    let T := ContinuousMap.compRightAlgHom ℝ ℝ r
    exact ⟨T.toLinearMap, T.map_one, fun f ↦ T.map_pow f 2, fun _ hf x ↦ hf (r x),
      fun f a ↦ congrArg f (hr a)⟩
  · rintro ⟨T, h1, hsq, -, hT⟩
    obtain ⟨r, hr⟩ := exists_comp_eq_of_linearMap_preserves_sq T h1 hsq
    refine ⟨r, fun a ↦ ?_⟩
    apply (WeakDual.CharacterSpace.continuousMapEval_bijective A ℝ).injective
    ext f
    exact (DFunLike.congr_fun (hr f) (a : X)).symm.trans (hT f a)

end Exact

section Probability

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
private theorem exists_measure_real_between_of_singletons_le_half (μ : Measure Y)
    [IsProbabilityMeasure μ] [μ.OuterRegular]
    (h : ∀ y : Y, μ {y} ≤ ENNReal.ofReal (1 / 2)) :
    ∃ S : Set Y, MeasurableSet S ∧ (1 / 3 : ℝ) ≤ μ.real S ∧ μ.real S ≤ 2 / 3 := by
  classical
  have hsmall (y : Y) : ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧ μ.real U < (2 / 3 : ℝ) := by
    obtain ⟨U, hyU, hUo, hU⟩ := ({y} : Set Y).exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (2 / 3))
      ((h y).trans_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2 / 3) |>.mpr
        (by norm_num)))
    refine ⟨U, hyU (mem_singleton y), hUo, ?_⟩
    have := ENNReal.toReal_lt_toReal (measure_ne_top μ U) (ENNReal.ofReal_ne_top (r := 2 / 3))
    simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] using this.mpr hU
  choose U hyU hUo hU using hsmall
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hyU y⟩)
  suffices hbound : ∀ s : Finset Y, μ.real (⋃ y ∈ s, U y) < (1 / 3 : ℝ) ∨
      ∃ S : Set Y, MeasurableSet S ∧ (1 / 3 : ℝ) ≤ μ.real S ∧ μ.real S ≤ 2 / 3 by
    exact (hbound s).resolve_left fun hlt ↦ by
      have he : (⋃ y ∈ s, U y) = univ := eq_univ_iff_forall.mpr fun y ↦ hs (mem_univ y)
      rw [he, probReal_univ] at hlt
      norm_num at hlt
  intro t
  induction t using Finset.induction_on with
  | empty => left; simp
  | @insert y t _ ih =>
    rcases ih with ht | hex
    · rw [Finset.set_biUnion_insert]
      let V : Set Y := ⋃ i ∈ t, U i
      have hV : MeasurableSet V := (isOpen_biUnion fun i _ ↦ hUo i).measurableSet
      by_cases hlt : μ.real (U y ∪ V) < (1 / 3 : ℝ)
      · exact Or.inl hlt
      · right
        by_cases hle : μ.real (U y ∪ V) ≤ (2 / 3 : ℝ)
        · exact ⟨U y ∪ V, (hUo y).measurableSet.union hV, le_of_not_gt hlt, hle⟩
        · refine ⟨U y \ V, (hUo y).measurableSet.diff hV, ?_,
            (measureReal_mono sdiff_subset (measure_ne_top μ (U y))).trans (hU y).le⟩
          have hu : (U y \ V) ∪ V = U y ∪ V := sdiff_union_self
          have hadd := measureReal_union (μ := μ) (disjoint_sdiff_left :
            Disjoint (U y \ V) V) hV (measure_ne_top μ _) (measure_ne_top μ _)
          rw [hu] at hadd
          change μ.real V < (1 / 3 : ℝ) at ht
          exact le_of_lt (by linarith)
    · exact Or.inr hex

omit [T2Space Y] in
private theorem integrable_of_continuous_compact {f : Y → ℝ} (hf : Continuous f)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [T2Space Y] in
private theorem variance_eq_integral_centered_sq (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : C(Y, ℝ)) :
    (∫ y, (f y - (∫ z, f z ∂μ)) ^ 2 ∂μ) =
      (∫ y, (f y) ^ 2 ∂μ) - (∫ y, f y ∂μ) ^ 2 := by
  let m := ∫ y, f y ∂μ
  have hfsq : Integrable (fun y ↦ (f y) ^ 2) μ := integrable_of_continuous_compact (f.continuous.pow 2) μ
  have hf : Integrable f μ := (integrable_of_continuous_compact f.continuous μ)
  have heq : (fun y ↦ (f y - m) ^ 2) = fun y ↦ (f y) ^ 2 - (2 * m) * f y + m ^ 2 := by
    funext y
    ring
  change (∫ y, (f y - m) ^ 2 ∂μ) = _
  rw [heq]
  rw [show (∫ y, f y ^ 2 - 2 * m * f y + m ^ 2 ∂μ) =
    (∫ y, f y ^ 2 - 2 * m * f y ∂μ) + ∫ _ : Y, m ^ 2 ∂μ from
      integral_add (hfsq.sub (hf.const_mul (2 * m))) (integrable_const _)]
  rw [integral_sub hfsq (hf.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change (∫ y, f y ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ y, f y ^ 2 ∂μ) - m ^ 2
  ring

/-- A uniform variance bound for continuous tests into `[-1,1]` also
bounds the variance of the sign function of any measurable subset.
Regularity approximates the two sign regions by disjoint compact sets. -/
theorem variance_bound_measure_real (μ : Measure Y) [IsProbabilityMeasure μ] [μ.Regular]
    {c : ℝ} (hvar : ∀ f : C(Y, ℝ), (∀ y, |f y| ≤ 1) →
      (∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ) ^ 2 ≤ c)
    {S : Set Y} (hS : MeasurableSet S) :
    4 * μ.real S * (1 - μ.real S) ≤ c := by
  by_contra! habove
  let ε := (4 * μ.real S * (1 - μ.real S) - c) / 16
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hK (B : Set Y) (hB : MeasurableSet B) :
      ∃ K ⊆ B, IsCompact K ∧ μ.real B - ε ≤ μ.real K := by
    obtain ⟨K, hKB, hK, hμK⟩ := hB.exists_isCompact_sdiff_lt (μ := μ)
      (measure_ne_top μ B) (ENNReal.ofReal_pos.mpr hε).ne'
    have hdiff := (ENNReal.toReal_lt_toReal (measure_ne_top μ (B \ K))
      ENNReal.ofReal_ne_top).mpr hμK
    rw [ENNReal.toReal_ofReal hε.le, ← measureReal_def, measureReal_sdiff hKB hK.measurableSet]
      at hdiff
    exact ⟨K, hKB, hK, by linarith⟩
  obtain ⟨K, hKS, hKc, hKlo⟩ := hK S hS
  obtain ⟨L, hLS, hLc, hLlo⟩ := hK Sᶜ hS.compl
  have hd : Disjoint L K := disjoint_compl_left.mono hLS hKS
  obtain ⟨u, huL, huK, hu⟩ := exists_continuous_zero_one_of_isClosed hLc.isClosed hKc.isClosed hd
  let f : C(Y, ℝ) := (2 : ℝ) • u - 1
  have hf (y : Y) : |f y| ≤ 1 := by
    rw [abs_le]
    change -1 ≤ 2 * u y - 1 ∧ 2 * u y - 1 ≤ 1
    exact ⟨by linarith [(hu y).1], by linarith [(hu y).2]⟩
  let m := ∫ y, f y ∂μ
  have hm : |m| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using hf y)
      |>.trans_eq (by rw [probReal_univ, mul_one])
  let a := (1 - m) ^ 2
  let b := (-1 - m) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hab : a + b ≤ 8 := by
    obtain ⟨hneg, hpos⟩ := abs_le.mp hm
    dsimp [a, b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpos) (by linarith : 0 ≤ 1 + m)]
  have hbelow : μ.real K * a + μ.real L * b ≤
      (∫ y, (f y - m) ^ 2 ∂μ) := by
    have hI {B : Set Y} (hB : MeasurableSet B) (r : ℝ) :
        Integrable (B.indicator fun _ ↦ r) μ := (integrable_const r).indicator hB
    have he {B : Set Y} (hB : MeasurableSet B) (r : ℝ) :
        (∫ y, B.indicator (fun _ ↦ r) y ∂μ) = μ.real B * r := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
    rw [← he hKc.measurableSet, ← he hLc.measurableSet,
      ← integral_add (hI hKc.measurableSet a) (hI hLc.measurableSet b)]
    apply integral_mono ((hI hKc.measurableSet a).add (hI hLc.measurableSet b))
      (integrable_of_continuous_compact ((f.continuous.sub continuous_const).pow 2) μ)
    intro y
    by_cases hyK : y ∈ K
    · have hyL : y ∉ L := fun h ↦ disjoint_left.mp hd h hyK
      have hfy : f y = 1 := by change 2 * u y - 1 = 1; rw [huK hyK]; norm_num
      simp [hyK, hyL, hfy, a, m]
    · by_cases hyL : y ∈ L
      · have hfy : f y = -1 := by change 2 * u y - 1 = -1; rw [huL hyL]; norm_num
        simp [hyK, hyL, hfy, b, m]
      · simpa [hyK, hyL] using sq_nonneg (f y - m)
  rw [variance_eq_integral_centered_sq] at hbelow
  have hupper := hbelow.trans (hvar f hf)
  have hp : μ.real Sᶜ = 1 - μ.real S := by rw [measureReal_compl hS, probReal_univ]
  rw [hp] at hLlo
  have hweights := add_le_add (mul_le_mul_of_nonneg_right hKlo ha)
    (mul_le_mul_of_nonneg_right hLlo hb)
  have hcenter : 4 * μ.real S * (1 - μ.real S) ≤ μ.real S * a + (1 - μ.real S) * b := by
    dsimp [a, b]
    nlinarith [sq_nonneg (m - (2 * μ.real S - 1))]
  have herr := mul_le_mul_of_nonneg_left hab hε.le
  dsimp [ε] at herr hweights
  linarith

/-- A regular probability measure on a compact Hausdorff space whose variance
is uniformly less than `8 / 9` for continuous tests into `[-1, 1]` has a
singleton of mass strictly greater than one half. -/
theorem exists_singleton_gt_half_of_variance_le (μ : Measure Y) [IsProbabilityMeasure μ]
    [μ.Regular] {c : ℝ} (hc : c < 8 / 9)
    (hvar : ∀ f : C(Y, ℝ), (∀ y, |f y| ≤ 1) →
      (∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ) ^ 2 ≤ c) :
    ∃ y, ENNReal.ofReal (1 / 2) < μ {y} := by
  by_contra! h
  obtain ⟨S, hS, hSlo, hShi⟩ := exists_measure_real_between_of_singletons_le_half μ h
  have hedge : (8 / 9 : ℝ) ≤ 4 * μ.real S * (1 - μ.real S) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hSlo) (sub_nonneg.mpr hShi)]
  exact hc.not_ge (hedge.trans (variance_bound_measure_real μ hvar hS))

omit [T2Space Y] in
private theorem integral_indicator_one_le_of_eq_one (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : C(Y, ℝ)} (hf : ∀ y, 0 ≤ f y) {S : Set Y} (hS : MeasurableSet S)
    (h₁ : EqOn f 1 S) : μ.real S ≤ ∫ y, f y ∂μ := by
  rw [← integral_indicator_one hS]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hS)
    (integrable_of_continuous_compact f.continuous μ)
  intro y
  by_cases hy : y ∈ S
  · simp [hy, h₁ hy]
  · simpa [hy] using hf y

omit [T2Space Y] in
private theorem integral_le_indicator_one_of_eq_zero (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : C(Y, ℝ)} (hf : ∀ y, f y ≤ 1) {S : Set Y} (hS : MeasurableSet S)
    (h₀ : EqOn f 0 Sᶜ) : (∫ y, f y ∂μ) ≤ μ.real S := by
  rw [← integral_indicator_one hS]
  apply integral_mono (integrable_of_continuous_compact f.continuous μ)
    ((integrable_const (1 : ℝ)).indicator hS)
  intro y
  by_cases hy : y ∈ S
  · simpa [hy] using hf y
  · simp [hy, h₀ (mem_compl hy)]

omit [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [BorelSpace Y] in
private theorem half_lt_measureReal {μ : Measure Y} [IsProbabilityMeasure μ] {S : Set Y}
    (h : ENNReal.ofReal (1 / 2) < μ S) : (1 / 2 : ℝ) < μ.real S := by
  have h' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ S)).mpr h
  simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h'

variable {X : Type*} [TopologicalSpace X]

/-- In a family of probability measures that is continuous against all
continuous scalar tests, a choice of atoms with mass above one half is continuous. -/
theorem continuous_of_singleton_measure_gt_half (μ : X → Measure Y)
    [∀ x, IsProbabilityMeasure (μ x)]
    (hμ : ∀ f : C(Y, ℝ), Continuous (fun x ↦ ∫ y, f y ∂μ x))
    {r : X → Y} (hr : ∀ x, ENNReal.ofReal (1 / 2) < μ x {r x}) : Continuous r := by
  have hr' (x : X) : (1 / 2 : ℝ) < (μ x).real {r x} := half_lt_measureReal (hr x)
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd : Disjoint Uᶜ ({r x} : Set Y) := disjoint_compl_left_iff_subset.mpr
    (singleton_subset_iff.mpr hx)
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl isClosed_singleton hd
  have hfx := (hr' x).trans_le (integral_indicator_one_le_of_eq_one (μ x)
    (fun y ↦ (hf y).1) (measurableSet_singleton _) hf₁)
  have hneigh : {z : X | (1 / 2 : ℝ) < ∫ y, f y ∂μ z} ∈ 𝓝 x :=
    (isOpen_Ioi.preimage (hμ f)).mem_nhds hfx
  filter_upwards [hneigh] with z hz
  change (1 / 2 : ℝ) < ∫ y, f y ∂μ z at hz
  change r z ∈ U
  by_contra hzU
  have hcom : U ⊆ ({r z} : Set Y)ᶜ := fun y hy h ↦ hzU ((mem_singleton_iff.mp h) ▸ hy)
  have hbound := (integral_le_indicator_one_of_eq_zero (μ z) (fun y ↦ (hf y).2)
    hU.measurableSet hf₀).trans (measureReal_mono hcom (measure_ne_top (μ z) _))
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ] at hbound
  linarith [hr' z]

private theorem exists_probabilityMeasure_representing_positive_unital
    (l : C(Y, ℝ) →ₗ[ℝ] ℝ) (h1 : l 1 = 1)
    (hpos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → 0 ≤ l f) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f : C(Y, ℝ), (∫ y, f y ∂μ) = l f := by
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ l f.toContinuousMap
      map_add' := fun f g ↦ l.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f ↦ l.map_smul r f.toContinuousMap
      monotone' := fun f g hfg ↦ sub_nonneg.mp (by
        rw [← l.map_sub]
        exact hpos _ fun y ↦ sub_nonneg.mpr (hfg y)) }
  let μ := RealRMK.rieszMeasure Λ
  have hμ (f : C(Y, ℝ)) : (∫ y, f y ∂μ) = l f :=
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  have hmass : IsProbabilityMeasure μ := by
    constructor
    have h := hμ 1
    change (∫ _ : Y, (1 : ℝ) ∂μ) = l 1 at h
    rw [h1, integral_const, smul_eq_mul, mul_one] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ univ) (by simp)).mp h
  exact ⟨μ, hmass, inferInstance, hμ⟩

/-- Uniformly small square defect for a positive unital extension of scalar functions
from a compact subspace forces a retraction. On the unit ball of functions,
pullback by the retraction differs pointwise from the original extension
by at most `1 - √(1 - c)`, where `c` is the square-defect bound. -/
theorem exists_retraction_of_positive_extension_small_square_defect [T2Space X]
    {A : Set X} (hA : IsCompact A) (T : C(A, ℝ) →ₗ[ℝ] C(X, ℝ))
    (h1 : T 1 = 1) (hpos : ∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ T f x)
    (hT : ∀ (f : C(A, ℝ)) (a : A), T f a = f a)
    {c : ℝ} (hc : c < 8 / 9)
    (hvar : ∀ f : C(A, ℝ), (∀ a, |f a| ≤ 1) → ∀ x, T (f ^ 2) x - (T f x) ^ 2 ≤ c) :
    ∃ r : C(X, A), (∀ a : A, r a = a) ∧
      ∀ f : C(A, ℝ), (∀ a, |f a| ≤ 1) → ∀ x,
        |T f x - f (r x)| ≤ 1 - Real.sqrt (1 - c) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let l (x : X) : C(A, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ T f x
      map_add' := fun f g ↦ DFunLike.congr_fun (T.map_add f g) x
      map_smul' := fun r f ↦ DFunLike.congr_fun (T.map_smul r f) x }
  choose μ hμProb hμReg hμ using fun x ↦ exists_probabilityMeasure_representing_positive_unital
    (l x) (DFunLike.congr_fun h1 x) (fun f hf ↦ hpos f hf x)
  let : ∀ x, IsProbabilityMeasure (μ x) := hμProb
  let : ∀ x, (μ x).Regular := hμReg
  have hvar' (x : X) (f : C(A, ℝ)) (hf : ∀ a, |f a| ≤ 1) :
      (∫ a, f a ^ 2 ∂μ x) - (∫ a, f a ∂μ x) ^ 2 ≤ c := by
    have hsq : (fun a ↦ f a ^ 2) = ⇑(f ^ 2) := rfl
    rw [hsq, hμ x (f ^ 2), hμ x f]
    exact hvar f hf x
  choose r hr using fun x ↦ exists_singleton_gt_half_of_variance_le (μ x) hc (hvar' x)
  have hcont : Continuous r := continuous_of_singleton_measure_gt_half μ
    (fun f ↦ by simpa only [hμ, l, LinearMap.coe_mk, AddHom.coe_mk] using (T f).continuous) hr
  have hclose (f : C(A, ℝ)) (hf : ∀ a, |f a| ≤ 1) (x : X) :
      |T f x - f (r x)| ≤ 1 - Real.sqrt (1 - c) := by
    let S : Set A := {r x}
    let p := (μ x).real S
    have hS : MeasurableSet S := measurableSet_singleton _
    have hhalf : (1 / 2 : ℝ) < p := half_lt_measureReal (hr x)
    have hp : 4 * p * (1 - p) ≤ c := variance_bound_measure_real (μ x) (hvar' x) hS
    have hsqrt : Real.sqrt (1 - c) ≤ 2 * p - 1 := by
      rw [Real.sqrt_le_left (by linarith : 0 ≤ 2 * p - 1)]
      nlinarith
    have hdiff : (∫ y, f y - f (r x) ∂μ x) = T f x - f (r x) := by
      rw [integral_sub (integrable_of_continuous_compact f.continuous (μ x)) (integrable_const _),
        hμ x f, integral_const, probReal_univ, one_smul]
      rfl
    have hzero : (∫ y in S, f y - f (r x) ∂μ x) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [show y = r x from mem_singleton_iff.mp hy]
    have hsplit := integral_add_compl hS
      ((integrable_of_continuous_compact f.continuous (μ x)).sub (integrable_const (f (r x))))
    change (∫ y in S, f y - f (r x) ∂μ x) + (∫ y in Sᶜ, f y - f (r x) ∂μ x) =
      ∫ y, f y - f (r x) ∂μ x at hsplit
    have hnorm : |∫ y in Sᶜ, f y - f (r x) ∂μ x| ≤ 2 * (1 - p) := by
      rw [← Real.norm_eq_abs]
      have hb := norm_integral_le_of_norm_le_const (μ := (μ x).restrict Sᶜ)
        (C := 2) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          calc
            |f y - f (r x)| ≤ |f y| + |f (r x)| := abs_sub _ _
            _ ≤ 2 := by linarith [hf y, hf (r x)])
      rw [measureReal_restrict_apply_univ, measureReal_compl hS, probReal_univ] at hb
      exact hb
    rw [hzero, zero_add, hdiff] at hsplit
    rw [hsplit] at hnorm
    linarith
  refine ⟨⟨r, hcont⟩, fun a ↦ ?_, hclose⟩
  change r a = a
  by_contra hne
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    (s := {a}) (t := {r a}) isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr (Ne.symm hne))
  have h := integral_indicator_one_le_of_eq_one (μ a) (fun y ↦ (hf y).1)
    (measurableSet_singleton _) hf₁
  rw [hμ, show l a f = T f a from rfl, hT, hf₀ (mem_singleton _)] at h
  have hz : (μ a {r a}).toReal = 0 := le_antisymm h measureReal_nonneg
  have hm : μ a {r a} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  exact (not_lt_of_ge zero_le) (hm ▸ hr a)

end Probability

end UWCommons.MichaelSelections
