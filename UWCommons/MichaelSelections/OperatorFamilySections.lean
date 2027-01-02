module

public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Continuous right inverses for families of Banach space surjections

Proposition 7.2 of Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, states that every continuous linear
surjection between Banach spaces has a continuous homogeneous right inverse.
<https://doi.org/10.2307/1969615>

For fixed real Banach spaces, give the surjective operators the operator-norm
topology. The inverse-fiber correspondence on pairs consisting of a surjection
and an image vector is lower hemicontinuous. The infimum of the norms of
preimages is a continuous function of the pair. Consequently, for each factor
strictly greater than one, a single continuous map chooses a preimage of every
pair within that factor of the infimum, extending any compatible prescription
on a closed subset. The choice can be homogeneous in the image vector. It
identifies the product of the operator space and the source with the product of
the total space of the kernels and the target, respecting each operator and
translations in its kernel.

The proof uses the preimage bound from the open mapping
theorem, the iterative preimage estimate from TauCeti, and the moving-ball
selection consequence of Michael's Proposition 2.5 and Theorem 3.2″.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace UWCommons.MichaelSelections

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The operator-norm space of continuous linear surjections. -/
abbrev SurjectiveOperators (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  {T : E →L[ℝ] Y // Function.Surjective T}

/-- The preimage of the vector under the operator of the pair. -/
abbrev operatorFiber (p : SurjectiveOperators E Y × Y) : Set E := p.1.val ⁻¹' {p.2}

/-- The infimum of the norms of preimages of a vector under a surjection. -/
@[expose] noncomputable def operatorPreimageNorm (p : SurjectiveOperators E Y × Y) : ℝ :=
  Metric.infDist 0 (operatorFiber p)

theorem operatorFiber_nonempty (p : SurjectiveOperators E Y × Y) :
    (operatorFiber p).Nonempty := p.1.property p.2

theorem operatorFiber_isClosed (p : SurjectiveOperators E Y × Y) :
    IsClosed (operatorFiber p) := isClosed_singleton.preimage p.1.val.continuous

theorem operatorFiber_convex (p : SurjectiveOperators E Y × Y) :
    Convex ℝ (operatorFiber p) := (convex_singleton p.2).linear_preimage p.1.val.toLinearMap

@[simp] theorem operatorPreimageNorm_zero (T : SurjectiveOperators E Y) :
    operatorPreimageNorm (T, 0) = 0 :=
  Metric.infDist_zero_of_mem (show (0 : E) ∈ operatorFiber (T, 0) from T.val.map_zero)

theorem operatorPreimageNorm_smul (T : SurjectiveOperators E Y) (a : ℝ) (y : Y) :
    operatorPreimageNorm (T, a • y) = ‖a‖ * operatorPreimageNorm (T, y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have heq : operatorFiber (T, a • y) = a • operatorFiber (T, y) := by
    ext x
    rw [Set.mem_smul_set]
    constructor
    · intro hx
      have hx' : T.val x = a • y := hx
      refine ⟨a⁻¹ • x, ?_, smul_inv_smul₀ ha x⟩
      show T.val (a⁻¹ • x) = y
      rw [map_smul, hx', inv_smul_smul₀ ha]
    · rintro ⟨z, hz, rfl⟩
      show T.val (a • z) = a • y
      rw [map_smul, show T.val z = y from hz]
  rw [operatorPreimageNorm, heq]
  simpa only [smul_zero, operatorPreimageNorm] using
    infDist_smul₀ a (operatorFiber (T, y)) (0 : E)

section Banach

variable [CompleteSpace E] [CompleteSpace Y]

/-- Operators sufficiently close to a fixed surjection have a common bound
on the norm required to lift a vector. The nearby operators are themselves
surjective by this estimate. -/
theorem exists_eventually_preimage_norm_le (T : SurjectiveOperators E Y) :
    ∃ C > 0, ∀ᶠ S : E →L[ℝ] Y in 𝓝 T.val, ∀ y, ∃ x, S x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, hlift⟩ := T.val.exists_preimage_norm_le T.property
  have hr : 0 < 1 / (2 * C) := by positivity
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds T.val hr] with S hS
  have hSC : ‖S - T.val‖ * C ≤ 1 / 2 := by
    have hdist : ‖S - T.val‖ < 1 / (2 * C) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hS
    have h := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hdist
    linarith
  intro y
  have happrox (z : Y) : ∃ x, dist (S x) z ≤ (1 / 2 : ℝ) * ‖z‖ ∧ ‖x‖ ≤ C * ‖z‖ := by
    obtain ⟨x, hx, hnorm⟩ := hlift z
    refine ⟨x, ?_, hnorm⟩
    have hdist : dist (S x) z = ‖(S - T.val) x‖ := by
      rw [dist_eq_norm]
      change ‖S x - z‖ = ‖S x - T.val x‖
      rw [hx]
    calc
      dist (S x) z = ‖(S - T.val) x‖ := hdist
      ‖(S - T.val) x‖ ≤ ‖S - T.val‖ * ‖x‖ := (S - T.val).le_opNorm x
      _ ≤ ‖S - T.val‖ * (C * ‖z‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ ≤ 1 / 2 * ‖z‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hSC (norm_nonneg _)
  have h := S.exists_preimage_norm_le_of_approx (by norm_num) happrox y
  rwa [show C / (1 - 1 / 2) = 2 * C by ring] at h

/-- Surjective operators between fixed Banach spaces form an open set in
operator norm. The local preimage estimate also controls the inverse fibers. -/
theorem isOpen_setOf_surjective_operator :
    IsOpen {T : E →L[ℝ] Y | Function.Surjective T} := by
  rw [isOpen_iff_mem_nhds]
  intro T hT
  obtain ⟨C, _, h⟩ := exists_eventually_preimage_norm_le (⟨T, hT⟩ : SurjectiveOperators E Y)
  filter_upwards [h] with S hS
  intro y
  obtain ⟨x, hx, _⟩ := hS y
  exact ⟨x, hx⟩

private theorem exists_eventually_operatorFiber_preimage_norm_le (p : SurjectiveOperators E Y × Y) :
    ∃ C > 0, ∀ᶠ q in 𝓝 p, ∀ y, ∃ x, q.1.val x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, hCnear⟩ := exists_eventually_preimage_norm_le p.1
  exact ⟨C, hC, (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.eventually
    hCnear⟩

/-- Inverse fibers of surjective operators vary lower hemicontinuously jointly
in the operator and the image vector. -/
theorem lowerHemicontinuous_operatorFiber :
    LowerHemicontinuous (operatorFiber (E := E) (Y := Y)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨x, hx, hxU⟩
  obtain ⟨C, hC, hCnear⟩ := exists_eventually_operatorFiber_preimage_norm_le p
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hx' : p.1.val x = p.2 := hx
  have hres : Continuous (fun q : SurjectiveOperators E Y × Y ↦ q.2 - q.1.val x) := by
    fun_prop
  have hev : ∀ᶠ q : SurjectiveOperators E Y × Y in 𝓝 p, ‖q.2 - q.1.val x‖ < ε / C := by
    have h := hres.norm.continuousAt (x := p) |>.tendsto
    apply h.eventually_lt_const
    simp only [hx', sub_self, norm_zero]
    exact div_pos hε hC
  filter_upwards [hCnear, hev] with q hq hsmall
  obtain ⟨w, hw, hnorm⟩ := hq (q.2 - q.1.val x)
  refine ⟨x + w, ?_, hεU ?_⟩
  · show q.1.val (x + w) = q.2
    rw [map_add, hw, add_sub_cancel]
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hnorm.trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hC])

end Banach

private theorem operatorPreimageNorm_le_of_mem {p : SurjectiveOperators E Y × Y} {x : E}
    (hx : x ∈ operatorFiber p) : operatorPreimageNorm p ≤ ‖x‖ := by
  simpa only [operatorPreimageNorm, dist_zero_left] using Metric.infDist_le_dist_of_mem (x := 0) hx

/-- An error bound for correcting the residual of a nearby operator gives an
upper estimate for the new infimum, even if the old infimum is not attained. -/
theorem operatorPreimageNorm_le_add_of_preimage_bound
    (p q : SurjectiveOperators E Y × Y) {C : ℝ} (hC : 0 ≤ C)
    (hpre : ∀ y, ∃ x, q.1.val x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    operatorPreimageNorm q ≤ operatorPreimageNorm p +
      C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * operatorPreimageNorm p) := by
  let a := 1 + C * ‖q.1.val - p.1.val‖
  let b := C * dist q.2 p.2
  have ha : 0 < a := by dsimp [a]; positivity
  have h : (operatorPreimageNorm q - b) / a ≤ operatorPreimageNorm p := by
    apply (Metric.le_infDist (operatorFiber_nonempty p)).mpr
    intro x hx
    have hx' : p.1.val x = p.2 := hx
    obtain ⟨w, hw, hnorm⟩ := hpre (q.2 - q.1.val x)
    have hvalid : x + w ∈ operatorFiber q := by
      show q.1.val (x + w) = q.2
      rw [map_add, hw, add_sub_cancel]
    have hres : ‖q.2 - q.1.val x‖ ≤ dist q.2 p.2 + ‖q.1.val - p.1.val‖ * ‖x‖ := by
      calc
        ‖q.2 - q.1.val x‖ ≤ ‖q.2 - p.2‖ + ‖p.2 - q.1.val x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = dist q.2 p.2 + ‖(q.1.val - p.1.val) x‖ := by
          rw [dist_eq_norm]
          change ‖q.2 - p.2‖ + ‖p.2 - q.1.val x‖ =
            ‖q.2 - p.2‖ + ‖q.1.val x - p.1.val x‖
          rw [hx', norm_sub_rev p.2 (q.1.val x)]
        _ ≤ _ := add_le_add_right ((q.1.val - p.1.val).le_opNorm x) _
    have hbound := calc
      operatorPreimageNorm q ≤ ‖x + w‖ := operatorPreimageNorm_le_of_mem hvalid
      _ ≤ ‖x‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖x‖ + C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * ‖x‖) :=
        add_le_add_right (hnorm.trans (mul_le_mul_of_nonneg_left hres hC)) _
    rw [dist_zero_left, div_le_iff₀ ha]
    dsimp only [a, b]
    linarith
  have hbound := (div_le_iff₀ ha).mp h
  dsimp only [a, b] at hbound
  linarith

section Banach

variable [CompleteSpace E] [CompleteSpace Y]

/-- The minimum attainable norm, expressed as an infimum without assuming
attainment, varies continuously with the operator and the image vector. -/
theorem continuous_operatorPreimageNorm :
    Continuous (operatorPreimageNorm (E := E) (Y := Y)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C, hC, hCnear⟩ := exists_eventually_operatorFiber_preimage_norm_le p
  have hCp := hCnear.self_of_nhds
  let B := C * (‖p.2‖ + 1)
  have hbound (q : SurjectiveOperators E Y × Y)
      (hq : ∀ y, ∃ x, q.1.val x = y ∧ ‖x‖ ≤ C * ‖y‖) :
      operatorPreimageNorm q ≤ C * ‖q.2‖ := by
    obtain ⟨x, hx, hnx⟩ := hq q.2
    exact (operatorPreimageNorm_le_of_mem (p := q) hx).trans hnx
  have hpB : operatorPreimageNorm p ≤ B := (hbound p hCp).trans (by dsimp only [B]; gcongr; linarith)
  have hlarge : ∀ᶠ q : SurjectiveOperators E Y × Y in 𝓝 p, ‖q.2‖ < ‖p.2‖ + 1 :=
    continuous_snd.norm.continuousAt.tendsto.eventually_lt_const (lt_add_one _)
  have hlocal : ∀ᶠ q : SurjectiveOperators E Y × Y in 𝓝 p,
      dist (operatorPreimageNorm q) (operatorPreimageNorm p) ≤
        C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * B) := by
    filter_upwards [hCnear, hlarge] with q hq hq'
    have hqB : operatorPreimageNorm q ≤ B :=
      (hbound q hq).trans (mul_le_mul_of_nonneg_left hq'.le hC.le)
    have hpq := operatorPreimageNorm_le_add_of_preimage_bound p q hC.le hq
    have hqp := operatorPreimageNorm_le_add_of_preimage_bound q p hC.le hCp
    rw [dist_comm p.2 q.2, norm_sub_rev p.1.val q.1.val] at hqp
    rw [Real.dist_eq, abs_le]
    constructor
    · have : C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * operatorPreimageNorm q) ≤
          C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * B) := by gcongr
      linarith
    · have : C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * operatorPreimageNorm p) ≤
          C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * B) := by gcongr
      linarith
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hrate : Continuous (fun q : SurjectiveOperators E Y × Y ↦
      C * (dist q.2 p.2 + ‖q.1.val - p.1.val‖ * B)) := by fun_prop
  have hsmall := (hrate.continuousAt (x := p)).tendsto.eventually_lt_const (by simpa using hε)
  filter_upwards [hlocal, hsmall] with q hq hq'
  exact hq.trans_lt hq'

/-- For all surjective bounded linear operators between two fixed real Banach
spaces, a single continuous choice of preimage is optimal up to a factor
`k > 1` and can extend a compatible closed-set prescription. -/
theorem exists_operator_preimage_selection_extend {k : ℝ} (hk : 1 < k)
    {A : Set (SurjectiveOperators E Y × Y)} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ operatorFiber a.val ∧ ‖g a‖ ≤ k * operatorPreimageNorm a.val) :
    ∃ f : C(SurjectiveOperators E Y × Y, E),
      (∀ p, f p ∈ operatorFiber p ∧ ‖f p‖ ≤ k * operatorPreimageNorm p) ∧
      f.restrict A = g := by
  obtain ⟨f, hf, heq⟩ := exists_selection_extend_dist_le_mul_infDist
    lowerHemicontinuous_operatorFiber operatorFiber_nonempty operatorFiber_isClosed operatorFiber_convex
    (ContinuousMap.const _ (0 : E)) continuous_operatorPreimageNorm hk hA
    (by simpa only [ContinuousMap.const_apply, dist_zero_right, operatorPreimageNorm] using hg)
  exact ⟨f, by simpa only [ContinuousMap.const_apply, dist_zero_right, operatorPreimageNorm] using hf,
    heq⟩

/-- A jointly continuous homogeneous right inverse for all real Banach
surjections between two fixed spaces. It preserves the preimage norm up to
the factor `k` and extends a prescribed homogeneous choice on a closed
subset invariant under rescaling of the image vector. -/
theorem exists_homogeneous_operator_preimage_selection_extend {k : ℝ} (hk : 1 < k)
    {A : Set (SurjectiveOperators E Y × Y)} (hA : IsClosed A)
    (hAs : ∀ (a : ℝ) ⦃p⦄, p ∈ A → (p.1, a • p.2) ∈ A) {g : C(A, E)}
    (hg : ∀ p : A, g p ∈ operatorFiber p.val ∧ ‖g p‖ ≤ k * operatorPreimageNorm p.val)
    (hgs : ∀ (a : ℝ) (p : A), g ⟨(p.val.1, a • p.val.2), hAs a p.property⟩ = a • g p) :
    ∃ f : C(SurjectiveOperators E Y × Y, E),
      (∀ p, f p ∈ operatorFiber p ∧ ‖f p‖ ≤ k * operatorPreimageNorm p) ∧
      (∀ (T : SurjectiveOperators E Y) (a : ℝ) (y : Y), f (T, a • y) = a • f (T, y)) ∧
      f.restrict A = g := by
  obtain ⟨s, hs, hsg⟩ := exists_operator_preimage_selection_extend hk hA hg
  let P := SurjectiveOperators E Y × Y
  let R (p : P) := ‖p.2‖ • s (p.1, ‖p.2‖⁻¹ • p.2)
  have hR0 (T : SurjectiveOperators E Y) : R (T, 0) = 0 := by simp [R]
  have hnorm (p : P) : ‖R p‖ ≤ k * operatorPreimageNorm p := by
    rcases p with ⟨T, y⟩
    by_cases hy : y = 0
    · simp [hy, hR0]
    calc
      ‖R (T, y)‖ = ‖y‖ * ‖s (T, ‖y‖⁻¹ • y)‖ := norm_smul_of_nonneg (norm_nonneg _) ..
      _ ≤ ‖y‖ * (k * operatorPreimageNorm (T, ‖y‖⁻¹ • y)) :=
        mul_le_mul_of_nonneg_left (hs _).2 (norm_nonneg _)
      _ = k * operatorPreimageNorm (T, y) := by
        rw [operatorPreimageNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        field_simp [norm_ne_zero_iff.mpr hy]
  have hRmem (T : SurjectiveOperators E Y) (y : Y) : T.val (R (T, y)) = y := by
    by_cases hy : y = 0
    · simp [hy, hR0]
    change T.val (‖y‖ • s (T, ‖y‖⁻¹ • y)) = y
    rw [map_smul, show T.val (s (T, ‖y‖⁻¹ • y)) = ‖y‖⁻¹ • y from (hs (T, ‖y‖⁻¹ • y)).1,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  have hRpos (T : SurjectiveOperators E Y) {a : ℝ} (ha : 0 < a) (y : Y) :
      R (T, a • y) = a • R (T, y) := by
    by_cases hy : y = 0
    · simp [hy, hR0]
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hdir : (a * ‖y‖)⁻¹ • (a • y) = ‖y‖⁻¹ • y := by
      rw [smul_smul]
      congr 1
      field_simp
    dsimp only [R]
    rw [norm_smul, Real.norm_of_nonneg ha.le, hdir, smul_smul]
  have hRcont : Continuous R := by
    rw [continuous_iff_continuousAt]
    rintro ⟨T, y⟩
    by_cases hy : y = 0
    · subst y
      rw [ContinuousAt, hR0]
      apply squeeze_zero_norm hnorm
      simpa only [operatorPreimageNorm_zero, mul_zero] using
        ((continuous_const.mul continuous_operatorPreimageNorm).continuousAt
          (x := (T, (0 : Y)))).tendsto (f := fun p : P ↦ k * operatorPreimageNorm p)
    · have hn : ContinuousAt (fun p : P ↦ ‖p.2‖) (T, y) := continuous_snd.norm.continuousAt
      have hinv := hn.inv₀ (norm_ne_zero_iff.mpr hy)
      exact hn.smul (s.continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk (hinv.smul continuous_snd.continuousAt)))
  have hRagree (p : A) : R p.val = g p := by
    have hsagree (q : A) : s q.val = g q := DFunLike.congr_fun hsg q
    change ‖p.val.2‖ • s (p.val.1, ‖p.val.2‖⁻¹ • p.val.2) = g p
    rw [hsagree ⟨_, hAs _ p.property⟩, hgs, smul_smul]
    by_cases hp : p.val.2 = 0
    · have hp0 : (⟨(p.val.1, (0 : ℝ) • p.val.2), hAs 0 p.property⟩ : A) = p :=
        Subtype.ext (Prod.ext rfl (by simp [hp]))
      have hg0 := hgs 0 p
      rw [hp0, zero_smul] at hg0
      simp [hp, hg0]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
  let f (p : P) := (1 / 2 : ℝ) • (R p - R (p.1, -p.2))
  have hf : Continuous f := continuous_const.smul
    (hRcont.sub (hRcont.comp (continuous_fst.prodMk continuous_snd.neg)))
  have hodd (T : SurjectiveOperators E Y) (y : Y) : f (T, -y) = -f (T, y) := by
    dsimp only [f]
    rw [neg_neg, ← smul_neg, neg_sub]
  have hfpos (T : SurjectiveOperators E Y) {a : ℝ} (ha : 0 < a) (y : Y) :
      f (T, a • y) = a • f (T, y) := by
    dsimp only [f]
    rw [← smul_neg, hRpos T ha y, hRpos T ha (-y), ← smul_sub, smul_comm]
  refine ⟨⟨f, hf⟩, ?_, ?_, ContinuousMap.ext fun p ↦ ?_⟩
  · rintro ⟨T, y⟩
    refine ⟨?_, ?_⟩
    · show T.val (f (T, y)) = y
      dsimp only [f]
      rw [map_smul, map_sub, hRmem, hRmem, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    · change ‖f (T, y)‖ ≤ k * operatorPreimageNorm (T, y)
      dsimp only [f]
      rw [norm_smul_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      have hneg : operatorPreimageNorm (T, -y) = operatorPreimageNorm (T, y) := by
        simpa using operatorPreimageNorm_smul T (-1) y
      have hn := hnorm (T, -y)
      rw [hneg] at hn
      linarith [norm_sub_le (R (T, y)) (R (T, -y)), hnorm (T, y)]
  · intro T a y
    change f (T, a • y) = a • f (T, y)
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have heq : a • y = -((-a) • y) := by rw [neg_smul, neg_neg]
      rw [heq, hodd, hfpos T (neg_pos.mpr ha), neg_smul, neg_neg]
    · simp [f, hR0]
    · exact hfpos T ha y
  · change (1 / 2 : ℝ) • (R p.val - R (p.val.1, -p.val.2)) = g p
    have hneg : (p.val.1, -p.val.2) ∈ A := by simpa using hAs (-1) p.property
    have hgn : g ⟨(p.val.1, -p.val.2), hneg⟩ = -g p := by simpa using hgs (-1) p
    rw [hRagree p, hRagree ⟨_, hneg⟩, hgn, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num

/-- The total space of the kernels of the surjective operators, with the
topology induced from the product of the operator space and the source. -/
abbrev OperatorKernels (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  {p : SurjectiveOperators E Y × E // p.1.val p.2 = 0}

/-- A single homeomorphism identifies every surjection with projection from
its kernel times the common target. It respects the operator coordinate and
the additions and dilations in each kernel. -/
theorem exists_homeomorph_operatorKernels_prod :
    ∃ e : (SurjectiveOperators E Y × E) ≃ₜ (OperatorKernels E Y × Y),
      (∀ T x, (e (T, x)).1.val.1 = T ∧ (e (T, x)).2 = T.val x) ∧
      (∀ k : OperatorKernels E Y, e k.val = (k, 0)) ∧
      (∀ (k : OperatorKernels E Y) (x : E),
        (e (k.val.1, k.val.2 + x)).1.val.2 = k.val.2 + (e (k.val.1, x)).1.val.2) ∧
      ∀ (T : SurjectiveOperators E Y) (a : ℝ) (x : E),
        (e (T, a • x)).1.val.2 = a • (e (T, x)).1.val.2 := by
  obtain ⟨f, hf, hsmul, _⟩ := exists_homogeneous_operator_preimage_selection_extend
    (E := E) (Y := Y) (k := 2) (by norm_num) (A := ∅) isClosed_empty
    (fun _ _ hp ↦ hp.elim) (g := ContinuousMap.const _ (0 : E))
    (fun p ↦ p.property.elim) (fun _ p ↦ p.property.elim)
  have hright (T : SurjectiveOperators E Y) (y : Y) : T.val (f (T, y)) = y := (hf (T, y)).1
  have hz (T : SurjectiveOperators E Y) : f (T, 0) = 0 := by simpa using hsmul T 0 0
  let ev (p : SurjectiveOperators E Y × E) := p.1.val p.2
  have hEv : Continuous ev :=
    (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
  let ker (p : SurjectiveOperators E Y × E) : OperatorKernels E Y :=
    ⟨(p.1, p.2 - f (p.1, ev p)), by
      change p.1.val (p.2 - f (p.1, ev p)) = 0
      rw [map_sub, hright]
      exact sub_self _⟩
  have hKer : Continuous ker :=
    (continuous_fst.prodMk (continuous_snd.sub
      (f.continuous.comp (continuous_fst.prodMk hEv)))).subtype_mk _
  let e : (SurjectiveOperators E Y × E) ≃ₜ (OperatorKernels E Y × Y) :=
    { toFun := fun p ↦ (ker p, ev p)
      invFun := fun q ↦ (q.1.val.1, q.1.val.2 + f (q.1.val.1, q.2))
      left_inv := fun p ↦ Prod.ext rfl (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨k, y⟩
        have hky : ev (k.val.1, k.val.2 + f (k.val.1, y)) = y := by
          change k.val.1.val (k.val.2 + f (k.val.1, y)) = y
          rw [map_add, k.property, hright, zero_add]
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) hky
        change k.val.2 + f (k.val.1, y) - f (k.val.1, ev (k.val.1, k.val.2 + f (k.val.1, y))) =
          k.val.2
        rw [hky, add_sub_cancel_right]
      continuous_toFun := hKer.prodMk hEv
      continuous_invFun := by fun_prop }
  refine ⟨e, fun _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro k
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) k.property
    change k.val.2 - f (k.val.1, k.val.1.val k.val.2) = k.val.2
    rw [k.property, hz, sub_zero]
  · intro k x
    change k.val.2 + x - f (k.val.1, k.val.1.val (k.val.2 + x)) =
      k.val.2 + (x - f (k.val.1, k.val.1.val x))
    rw [map_add, k.property, zero_add, add_sub_assoc]
  · intro T a x
    change a • x - f (T, T.val (a • x)) = a • (x - f (T, T.val x))
    rw [map_smul, hsmul, smul_sub]

end Banach

end UWCommons.MichaelSelections
