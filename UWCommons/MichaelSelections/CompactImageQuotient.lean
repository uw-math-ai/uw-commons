module

public import UWCommons.MichaelSelections.BoundedLiftSections
public import UWCommons.MichaelSelections.FrechetQuotients
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import TauCeti.Analysis.Normed.Operator.Compact.NullSequence

/-!
# Fréchet surjections with compact closures of bounded images

Michael's *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, Proposition 7.2, <https://doi.org/10.2307/1969615>, gives a
continuous homogeneous right inverse to a continuous linear surjection
between Banach spaces. A continuous linear surjection from a Fréchet
space onto an infinite-dimensional separable Banach space need not have
a positively homogeneous right inverse continuous at zero, although it
has a continuous right inverse by Theorem 3.2″.

Given a compact operator `J : H →L[ℝ] Y` with dense range between Banach
spaces, consider the closed subspace of pairs `(z, u)` in
`ℓ∞(ℕ, Y) × H^ℕ` that satisfy `z n = J (u n)` for all `n`. The
weighted sum of the entries of `z` defines a continuous linear
surjection onto `Y`. To lift a vector, approximate it by vectors in the
range of `J` at a geometric rate and lift their rescaled consecutive
differences. Images of bounded sets have compact closure because each
coordinate does and the sums converge uniformly on bounded sets.
A continuous homogeneous section would send the target unit ball into
a bounded set. Riesz's theorem would then make `Y` finite dimensional.
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal lp

namespace UWCommons.MichaelSelections

section WeightedSeries

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_tendsto : Tendsto weight atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem weight_succ (n : ℕ) : weight (n + 1) = weight n / 2 := by
  simp only [weight, pow_succ, div_eq_mul_inv, one_mul]

omit [CompleteSpace Y] in
private theorem weighted_norm_le (z : ℓ^∞(ℕ, Y)) (n : ℕ) :
    ‖weight n • z n‖ ≤ weight n * ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (weight_pos n).le]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z n) (weight_pos n).le

private theorem summable_weight : Summable weight :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem tsum_weight : ∑' n, weight n = 2 := by
  rw [show weight = (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) from rfl,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

omit [CompleteSpace Y] in
private theorem summable_norm_weighted (z : ℓ^∞(ℕ, Y)) :
    Summable (fun n ↦ ‖weight n • z n‖) :=
  (summable_weight.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (weighted_norm_le z)

private noncomputable def weightedSum : ℓ^∞(ℕ, Y) →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∑' n, weight n • z n
      map_add' := fun z v ↦ by
        change (∑' n, weight n • (z n + v n)) = _
        simp_rw [smul_add]
        exact (summable_norm_weighted z).of_norm.tsum_add (summable_norm_weighted v).of_norm
      map_smul' := fun c z ↦ by
        change (∑' n, weight n • (c • z n)) = c • ∑' n, weight n • z n
        simp_rw [smul_comm (weight _) c]
        exact Summable.tsum_const_smul c (summable_norm_weighted z).of_norm }
    2 fun z ↦ calc
      ‖∑' n, weight n • z n‖ ≤ ∑' n, ‖weight n • z n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_weighted z)
      _ ≤ ∑' n, weight n * ‖z‖ :=
        (summable_norm_weighted z).tsum_le_tsum (weighted_norm_le z)
          (summable_weight.mul_right _)
      _ = 2 * ‖z‖ := by
        rw [tsum_mul_right, tsum_weight]

private theorem dist_weightedSum_partialSum_le (z : ℓ^∞(ℕ, Y)) (N : ℕ) :
    dist (weightedSum z) (∑ n ∈ Finset.range N, weight n • z n) ≤
      2 * weight N * ‖z‖ := by
  let f (n : ℕ) := weight n • z n
  have hf : Summable (fun n ↦ ‖f n‖) := summable_norm_weighted z
  change dist (∑' n, f n) (∑ n ∈ Finset.range N, f n) ≤ _
  rw [dist_eq_norm, ← hf.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have htail := (summable_nat_add_iff N).mpr hf
  calc
    ‖∑' n, f (n + N)‖ ≤ ∑' n, ‖f (n + N)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n, weight (n + N) * ‖z‖ :=
      htail.tsum_le_tsum (fun n ↦ weighted_norm_le z (n + N))
        ((summable_nat_add_iff N).mpr
          (summable_weight.mul_right _))
    _ = 2 * weight N * ‖z‖ := by
      simp_rw [show ∀ n, weight (n + N) = weight n * weight N from fun n ↦ pow_add _ n N]
      rw [tsum_mul_right, tsum_mul_right, tsum_weight]

end WeightedSeries

section CompactOperator

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def seriesDomain (J : H →L[ℝ] Y) : Submodule ℝ (ℓ^∞(ℕ, Y) × (ℕ → H)) where
  carrier := {p | ∀ n, p.1 n = J (p.2 n)}
  zero_mem' := by simp
  add_mem' hx hy n := by simpa only [Prod.fst_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply,
      map_add] using congrArg₂ (· + ·) (hx n) (hy n)
  smul_mem' c x hx n := by
    change c • x.1 n = J (c • x.2 n)
    rw [map_smul, hx n]

omit [CompleteSpace H] [CompleteSpace Y] in
private theorem isClosed_seriesDomain (J : H →L[ℝ] Y) :
    IsClosed (seriesDomain J : Set (ℓ^∞(ℕ, Y) × (ℕ → H))) := by
  change IsClosed {p : ℓ^∞(ℕ, Y) × (ℕ → H) | ∀ n, p.1 n = J (p.2 n)}
  rw [show {p : ℓ^∞(ℕ, Y) × (ℕ → H) | ∀ n, p.1 n = J (p.2 n)} =
    ⋂ n, {p | p.1 n = J (p.2 n)} from Set.ext (fun p ↦ by simp)]
  exact isClosed_iInter fun n ↦ isClosed_eq
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ Y) ∞ n).continuous.comp continuous_fst)
    (J.continuous.comp ((continuous_apply n).comp continuous_snd))

private theorem isFrechetSpace_seriesDomain (J : H →L[ℝ] Y) :
    IsFrechetSpace ℝ (seriesDomain J) := by
  let : IsFrechetSpace ℝ (ℕ → H) :=
    IsFrechetSpace.pi (hE := fun _ ↦ IsFrechetSpace.of_normed)
  let : IsFrechetSpace ℝ (ℓ^∞(ℕ, Y)) := IsFrechetSpace.of_normed
  let : IsFrechetSpace ℝ (ℓ^∞(ℕ, Y) × (ℕ → H)) := IsFrechetSpace.prod
  exact IsFrechetSpace.submodule_of_isClosed (isClosed_seriesDomain J)

private noncomputable def toSequences (J : H →L[ℝ] Y) : seriesDomain J →L[ℝ] ℓ^∞(ℕ, Y) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (seriesDomain J).subtypeL

private noncomputable def liftCoordinate (J : H →L[ℝ] Y) (n : ℕ) : seriesDomain J →L[ℝ] H :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ H) n).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (seriesDomain J).subtypeL)

omit [CompleteSpace H] [CompleteSpace Y] in
private theorem toSequences_apply (J : H →L[ℝ] Y) (p : seriesDomain J) (n : ℕ) :
    toSequences J p n = J (liftCoordinate J n p) := p.property n

private noncomputable def sumOnDomain (J : H →L[ℝ] Y) : seriesDomain J →L[ℝ] Y :=
  weightedSum.comp (toSequences J)

omit [CompleteSpace H] in
private theorem surjective_sumOnDomain {J : H →L[ℝ] Y} (hJ : DenseRange J) :
    Function.Surjective (sumOnDomain J) := by
  intro y
  have hd (n : ℕ) : ∃ u : H, dist (J u) y < weight n := by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (hJ y) (weight n) (weight_pos n)
    exact ⟨u, by rwa [dist_comm] at hu⟩
  choose u hu using hd
  let a : ℕ → H
    | 0 => 0
    | n + 1 => u n
  let v (n : ℕ) : H := (weight n)⁻¹ • (a (n + 1) - a n)
  have hnorm (n : ℕ) : ‖J (a (n + 1) - a n)‖ ≤ weight n * (‖y‖ + 3) := by
    cases n with
    | zero =>
        change ‖J (u 0 - 0)‖ ≤ weight 0 * (‖y‖ + 3)
        rw [sub_zero, show weight 0 = 1 by rfl, one_mul]
        have hu₀ := hu 0
        rw [show weight 0 = 1 by rfl, dist_eq_norm] at hu₀
        linarith [norm_le_norm_sub_add (J (u 0)) y]
    | succ n =>
        change ‖J (u (n + 1) - u n)‖ ≤ weight (n + 1) * (‖y‖ + 3)
        rw [map_sub, ← dist_eq_norm]
        have h := (dist_triangle (J (u (n + 1))) y (J (u n))).trans_lt
          (add_lt_add (hu (n + 1)) (by rw [dist_comm]; exact hu n))
        have heq : weight (n + 1) + weight n = 3 * weight (n + 1) := by
          rw [weight_succ]
          ring
        rw [heq] at h
        linarith [mul_nonneg (weight_pos (n + 1)).le (norm_nonneg y)]
  have hv (n : ℕ) : ‖J (v n)‖ ≤ ‖y‖ + 3 := by
    rw [show J (v n) = (weight n)⁻¹ • J (a (n + 1) - a n) from map_smul J _ _,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos n).le)]
    exact (inv_mul_le_iff₀ (weight_pos n)).mpr (hnorm n)
  let z : ℓ^∞(ℕ, Y) := ⟨fun n ↦ J (v n),
    memℓp_infty ⟨‖y‖ + 3, fun _ ⟨n, hn⟩ ↦ hn ▸ hv n⟩⟩
  let x : seriesDomain J := ⟨(z, v), fun _ ↦ rfl⟩
  refine ⟨x, ?_⟩
  have hterm (n : ℕ) : weight n • z n = J (a (n + 1)) - J (a n) := by
    change weight n • J ((weight n)⁻¹ • (a (n + 1) - a n)) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ (weight_pos n).ne', one_smul, map_sub]
  have ht : Tendsto (fun n ↦ J (a n)) atTop (𝓝 y) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds weight_tendsto
      (fun _ ↦ dist_nonneg) (fun n ↦ (hu n).le)
  have hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, weight n • z n) atTop (𝓝 y) := by
    have heq (N : ℕ) : ∑ n ∈ Finset.range N, weight n • z n = J (a N) := by
      induction N with
      | zero => simp [a]
      | succ N ih => rw [Finset.sum_range_succ, ih, hterm, add_sub_cancel]
    simpa only [heq] using ht
  exact tendsto_nhds_unique ((summable_norm_weighted z).of_norm.hasSum.tendsto_sum_nat) hsum

omit [CompleteSpace H] in
private theorem isCompact_closure_image_sumOnDomain {J : H →L[ℝ] Y}
    (hJ : IsCompactOperator J) (B : Set (seriesDomain J)) (hB : IsVonNBounded ℝ B) :
    IsCompact (closure (sumOnDomain J '' B)) := by
  suffices h : TotallyBounded (sumOnDomain J '' B) from
    isCompact_iff_totallyBounded_isComplete.mpr ⟨h.closure, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hnorm : ∃ C : ℝ, ∀ x ∈ B, ‖toSequences J x‖ ≤ C := by
    have hb := (NormedSpace.isVonNBounded_iff ℝ).mp (hB.image (toSequences J))
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact ⟨C, fun x hx ↦ hC _ (mem_image_of_mem _ hx)⟩
  obtain ⟨C, hC⟩ := hnorm
  have hlim : Tendsto (fun N ↦ 2 * weight N * C) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (weight_tendsto.const_mul (2 : ℝ)).mul_const C
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  let K (n : ℕ) := closure (J '' (liftCoordinate J n '' B))
  have hK (n : ℕ) : IsCompact (K n) :=
    hJ.isCompact_closure_image_of_isVonNBounded (hB.image (liftCoordinate J n))
  let P (v : ℕ → Y) := ∑ n ∈ Finset.range N, weight n • v n
  have hP : Continuous P := continuous_finsetSum _ fun n _ ↦
    continuous_const.smul (continuous_apply n)
  have hKp : IsCompact (P '' (univ.pi K)) := (isCompact_univ_pi hK).image hP
  obtain ⟨D, hD, hcover⟩ := Metric.totallyBounded_iff.mp hKp.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨D, hD, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  let v : ℕ → Y := toSequences J x
  have hv : v ∈ univ.pi K := by
    intro n _
    exact subset_closure ⟨liftCoordinate J n x, mem_image_of_mem _ hx, (toSequences_apply J x n).symm⟩
  obtain ⟨d, hd, hdist⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem P hv))
  refine mem_iUnion₂.mpr ⟨d, hd, mem_ball.mpr ?_⟩
  have hxN : dist (sumOnDomain J x) (P v) < ε / 2 := calc
    _ ≤ 2 * weight N * ‖toSequences J x‖ := dist_weightedSum_partialSum_le _ _
    _ ≤ 2 * weight N * C := mul_le_mul_of_nonneg_left (hC x hx) (mul_nonneg (by norm_num) (weight_pos N).le)
    _ < _ := hN
  exact (dist_triangle _ (P v) _).trans_lt (by linarith [mem_ball.mp hdist])

/-- A compact operator with dense range into a Banach space yields a
Fréchet surjection onto the same space that maps bounded sets to sets
with compact closure. -/
theorem exists_frechet_surjection_of_denseRange_compactOperator
    (J : H →L[ℝ] Y) (hJ : IsCompactOperator J) (hd : DenseRange J) :
    ∃ S : Submodule ℝ (ℓ^∞(ℕ, Y) × (ℕ → H)), IsFrechetSpace ℝ S ∧
      ∃ T : S →L[ℝ] Y, Function.Surjective T ∧
        ∀ B : Set S, IsVonNBounded ℝ B → IsCompact (closure (T '' B)) :=
  ⟨seriesDomain J, isFrechetSpace_seriesDomain J, sumOnDomain J, surjective_sumOnDomain hd,
    fun B hB ↦ isCompact_closure_image_sumOnDomain hJ B hB⟩

end CompactOperator

section SeparableRange

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace.SeparableSpace Y]

private theorem exists_denseRange_compactOperator :
    ∃ J : ℓ^1(ℕ, ℝ) →L[ℝ] Y, IsCompactOperator J ∧ DenseRange J := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq Y
  let c (n : ℕ) := weight n / (1 + ‖b n‖)
  have hc (n : ℕ) : 0 < c n := div_pos (weight_pos n) (by positivity)
  have hnull : Tendsto (fun n ↦ c n • b n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds weight_tendsto
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hc n).le]
    change weight n / (1 + ‖b n‖) * ‖b n‖ ≤ weight n
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [weight_pos n]
  obtain ⟨J, hJ, w, _, hw⟩ := TauCeti.exists_isCompactOperator_apply_eq (𝕜 := ℝ) hnull
  refine ⟨J, hJ, hb.mono ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(c n)⁻¹ • w n, ?_⟩
  rw [map_smul, hw, smul_smul, inv_mul_cancel₀ (hc n).ne', one_smul]

/-- Every infinite-dimensional separable real Banach space is the target
of a Fréchet surjection admitting a continuous section. Every positively homogeneous section
is discontinuous at zero. -/
theorem exists_frechet_surjection_no_homogeneous_rightInverse
    (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ S : Submodule ℝ (ℓ^∞(ℕ, Y) × (ℕ → ℓ^1(ℕ, ℝ))), IsFrechetSpace ℝ S ∧
      ∃ T : S →L[ℝ] Y, (∃ s : C(Y, S), Function.RightInverse s T) ∧
        ¬ ∃ s : Y → S, ContinuousAt s 0 ∧ Function.RightInverse s T ∧
          (∀ (c : ℝ), 0 ≤ c → ∀ y : Y, s (c • y) = c • s y) := by
  obtain ⟨J, hJ, hd⟩ := exists_denseRange_compactOperator (Y := Y)
  obtain ⟨S, hS, T, hT, hK⟩ := exists_frechet_surjection_of_denseRange_compactOperator J hJ hd
  let : IsFrechetSpace ℝ S := hS
  let : IsFrechetSpace ℝ Y := IsFrechetSpace.of_normed
  refine ⟨S, hS, T, ?_, ?_⟩
  · obtain ⟨s, hs, _⟩ := exists_continuous_section_extend_frechet T hT (A := ∅) isClosed_empty
      (g := ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨s, hs⟩
  · rintro ⟨s, hcont, hs, hsmul⟩
    let : IsUniformAddGroup S := hS.isUniformAddGroup
    exact hY (finiteDimensional_of_nonneg_homogeneous_rightInverse_of_isCompact_closure_image
      T s hcont hs hsmul hK)

end SeparableRange

end UWCommons.MichaelSelections
