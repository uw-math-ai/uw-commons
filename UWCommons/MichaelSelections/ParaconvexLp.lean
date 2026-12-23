module

public import UWCommons.MichaelSelections.ParaconvexNormedPlanes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import UWCommons.MichaelSelections.ParaconvexPolygons
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.SequenceSpace.DirectedTreeShift.Subdigraph

/-!
# Klee's universal paraconvexity bound for finite real ℓᵖ powers

In *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376, p. 373,
<https://doi.org/10.7146/math.scand.a-10583>, Michael credits V. L. Klee,
*Circumspheres and inner products*, Math. Scand. **8** (1960), 363–370,
with the following result. Every subset of a real normed space is
`1`-paraconvex if and only if the norm comes from an inner product or the
space has dimension at most two.

For real ℓᵖ powers on a finite index type, the universal bound holds
exactly when the index type has at most two elements or `p = 2`.
In the negative direction for finite `p`, the
three permutations of `(-2, 1, 1)` have barycenter zero and lie in an open
ball whose radius is strictly smaller than their distance from zero.
Moving the center along the diagonal decreases the radius because the
derivative at zero of `(2 - t)^p + 2 * (1 + t)^p` is nonzero for `p ≠ 2`.
The same three-point obstruction works in every normed space containing
an isometric linear copy of that ℓᵖ power. This yields the same classification
for `lp` on arbitrary index types by extending three coordinates by zero.
-/

public section

open Set
open scoped ENNReal Topology

namespace UWCommons.MichaelSelections

private theorem exists_diagonal_radius_decrease {p : ℝ} (hp : 0 < p) (hp₂ : p ≠ 2) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, (2 - t) ^ p + 2 * (1 + t) ^ p < 2 ^ p + 2 := by
  let f (t : ℝ) := (2 - t) ^ p + 2 * (1 + t) ^ p
  by_contra! h
  have hmin : IsLocalMin f 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with t ht
    simpa [f] using h t ht
  have h₁ : HasDerivAt (fun t : ℝ ↦ (2 - t) ^ p) (-(p * 2 ^ (p - 1))) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (c := (2 : ℝ))).sub (hasDerivAt_id 0)).rpow_const
      (p := p) (Or.inl (by norm_num))
  have h₂ : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (c := (1 : ℝ))).add (hasDerivAt_id 0)).rpow_const
      (p := p) (Or.inl (by norm_num))
  have hz := hmin.hasDerivAt_eq_zero (h₁.add (h₂.const_mul 2))
  have heq : (2 : ℝ) ^ (p - 1) = 2 := by
    apply mul_left_cancel₀ hp.ne'
    linarith
  exact hp₂ (by
    have he := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
      (heq.trans (Real.rpow_one 2).symm)
    linarith)

private theorem sum_three_ite_eq (i : Fin 3) (a b : ℝ) :
    (∑ j : Fin 3, if j = i then a else b) = a + 2 * b := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- A linear isometric copy of the real three-dimensional `ℓᵖ` space, for
finite `p ≠ 2`, supplies a three-point failure of `1`-paraconvexity. -/
theorem exists_three_point_not_isParaconvex_of_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hp₂ : p ≠ 2) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : PiLp p (fun _ : Fin 3 ↦ ℝ) →ₗᵢ[ℝ] E) :
    ∃ S : Set E, S.Finite ∧ S.ncard = 3 ∧ ¬ IsParaconvex 1 S := by
  classical
  let q := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  have hq₂ : q ≠ 2 := by
    intro h
    have he := (ENNReal.ofReal_toReal hp).symm
    change p = ENNReal.ofReal q at he
    exact hp₂ (by simpa [h] using he)
  obtain ⟨t, ht, hdec⟩ := exists_diagonal_radius_decrease hq hq₂
  let v (i : Fin 3) : PiLp p (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp p fun j ↦ if j = i then -2 else 1
  let c : PiLp p (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp p fun _ ↦ -t
  have hv (i : Fin 3) : ‖v i‖ = (2 ^ q + 2) ^ (1 / q) := by
    rw [PiLp.norm_eq_sum hq]
    congr 1
    change (∑ j : Fin 3, (fun a : ℝ ↦ ‖a‖ ^ q) (if j = i then -2 else 1)) = _
    rw [Finset.sum_congr rfl (fun j _ ↦ apply_ite (fun a : ℝ ↦ ‖a‖ ^ q) _ _ _)]
    rw [sum_three_ite_eq]
    norm_num [Real.norm_eq_abs]
  have hc (i : Fin 3) : ‖v i - c‖ = ((2 - t) ^ q + 2 * (1 + t) ^ q) ^ (1 / q) := by
    rw [PiLp.norm_eq_sum hq]
    congr 1
    have hcoord (j : Fin 3) : ‖(v i - c) j‖ ^ q =
        if j = i then (2 - t) ^ q else (1 + t) ^ q := by
      simp only [PiLp.sub_apply, v, c]
      split_ifs
      · rw [show (-2 : ℝ) - -t = -(2 - t) by ring, norm_neg, Real.norm_of_nonneg]
        linarith [ht.2]
      · rw [sub_neg_eq_add, Real.norm_of_nonneg]
        linarith [ht.1]
    change (∑ j : Fin 3, ‖(v i - c) j‖ ^ q) = _
    rw [Finset.sum_congr rfl (fun j _ ↦ hcoord j), sum_three_ite_eq]
  have hbase : 0 ≤ (2 - t) ^ q + 2 * (1 + t) ^ q := by
    have ht₁ : 0 ≤ 2 - t := by linarith [ht.2]
    have ht₂ : 0 ≤ 1 + t := by linarith [ht.1]
    positivity
  obtain ⟨r, hcr, hrv⟩ := exists_between ((Real.rpow_lt_rpow_iff hbase
    (by positivity) (one_div_pos.mpr hq)).mpr hdec)
  let w (i : Fin 3) := e (v i)
  let S := range w
  have hw : Function.Injective w := by
    intro i j hij
    by_contra hne
    have he := congrArg (fun x : PiLp p (fun _ : Fin 3 ↦ ℝ) ↦ x i) (e.injective hij)
    norm_num [v, hne] at he
  refine ⟨S, finite_range w, by simp [S, ncard_range_of_injective hw], ?_⟩
  intro hS
  have hball (i : Fin 3) : w i ∈ S ∩ Metric.ball (e c) r := by
    refine ⟨mem_range_self _, Metric.mem_ball.mpr ?_⟩
    change dist (e (v i)) (e c) < r
    rw [e.isometry.dist_eq, dist_eq_norm, hc]
    exact hcr
  have hsum : (∑ i : Fin 3, (1 / 3 : ℝ) • w i) = 0 := by
    suffices (∑ i : Fin 3, (1 / 3 : ℝ) • v i) = 0 by
      simpa only [w, map_sum, map_smul, map_zero] using congrArg e this
    apply PiLp.ext
    intro j
    change (WithLp.ofLp (∑ i : Fin 3, (1 / 3 : ℝ) • v i)) j = 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ i : Fin 3, (1 / 3 : ℝ) * (if j = i then -2 else 1)) = 0
    simp only [← Finset.mul_sum, eq_comm (a := j)]
    rw [sum_three_ite_eq]
    norm_num
  have hz := (convex_convexHull ℝ (S ∩ Metric.ball (e c) r)).sum_mem
    (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (t := Finset.univ)
    (fun _ _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])
    (fun i _ ↦ subset_convexHull ℝ _ (hball i))
  rw [hsum] at hz
  have hdist : (2 ^ q + 2) ^ (1 / q) ≤ Metric.infDist 0 S :=
    (Metric.le_infDist (range_nonempty w)).mpr fun _ hy ↦ by
      obtain ⟨i, rfl⟩ := hy
      change _ ≤ dist 0 (e (v i))
      rw [dist_zero_left, e.norm_map, hv]
  exact hrv.not_ge (hdist.trans (by simpa using hS (e c) r ⟨_, hball 0⟩ 0 hz))

/-- Klee's characterization for finite real `ℓᵖ` powers, including the
supremum norm. It applies at `p = 1` as well as at nonintegral exponents. -/
theorem forall_isParaconvex_one_piLp_iff {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (∀ S : Set (PiLp p (fun _ : ι ↦ ℝ)), IsParaconvex 1 S) ↔ Fintype.card ι ≤ 2 ∨ p = 2 := by
  constructor
  · intro h
    by_contra! hfail
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card ι by simpa using Nat.succ_le_of_lt hfail.1)
    let e := LinearIsometry.piLpExtendByZero p ℝ ℝ f
    by_cases hp : p = ∞
    · subst p
      let eSup : (Fin 3 → ℝ) →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
        { (WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)).symm.toLinearMap with
          norm_map' := PiLp.norm_toLp }
      obtain ⟨S, _, _, hS⟩ := exists_finite_not_isParaconvex_supremumNorm (n := 3)
        (by decide) (α := 1) (by norm_num)
      exact hS (IsParaconvex.of_linearIsometry_image (e.comp eSup) (h ((e.comp eSup) '' S)))
    · obtain ⟨S, _, _, hS⟩ := exists_three_point_not_isParaconvex_of_piLp hp hfail.2 e
      exact hS (h S)
  · rintro (h | rfl) S
    · apply isParaconvex_one_of_finrank_le_two
      have he := (WithLp.linearEquiv p ℝ (ι → ℝ)).finrank_eq
      rwa [he, Module.finrank_fintype_fun_eq_card]
    · exact isParaconvex_one_of_innerProductSpace S

private noncomputable def piLpEquivLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PiLp p (fun _ : ι ↦ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p where
  toFun x := ⟨WithLp.ofLp x, Memℓp.all _⟩
  invFun x := WithLp.toLp p x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' x := by
    by_cases h : p = ∞
    · subst p
      rw [lp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      rfl
    · have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) h
      rw [lp.norm_eq_tsum_rpow hp, PiLp.norm_eq_sum hp, tsum_fintype]
      rfl

/-- Klee's bound for real `ℓᵖ` on an arbitrary index type. The first
alternative says that the index type has at most two distinct elements. -/
theorem forall_isParaconvex_one_lp_iff {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (∀ S : Set (lp (fun _ : ι ↦ ℝ) p), IsParaconvex 1 S) ↔ ¬ Nonempty (Fin 3 ↪ ι) ∨ p = 2 := by
  constructor
  · intro h
    by_contra! hfail
    obtain ⟨f⟩ := hfail.1
    let e := (SequenceSpace.lpExtendByZeroLI ℝ p f).comp (piLpEquivLp p).toLinearIsometry
    have hp := (forall_isParaconvex_one_piLp_iff (ι := Fin 3) (p := p)).mp
      (fun S ↦ IsParaconvex.of_linearIsometry_image e (h (e '' S)))
    exact hfail.2 (by simpa using hp)
  · rintro (h | rfl) S
    · have : Finite ι := by
        rcases finite_or_infinite ι with hfin | hinf
        · exact hfin
        · exact (h ⟨Fin.valEmbedding.trans (Infinite.natEmbedding ι)⟩).elim
      let := Fintype.ofFinite ι
      have hn : Fintype.card ι ≤ 2 := by
        rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin] at h
        omega
      let e := (piLpEquivLp (ι := ι) p).symm.toLinearIsometry
      exact IsParaconvex.of_linearIsometry_image e
        ((forall_isParaconvex_one_piLp_iff.mpr (Or.inl hn)) (e '' S))
    · exact isParaconvex_one_of_innerProductSpace S

end UWCommons.MichaelSelections
