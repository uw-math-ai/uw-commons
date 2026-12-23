module

public import UWCommons.MichaelSelections.ParaconvexSelections
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Module

/-!
# Klee's paraconvexity bound in real normed planes

Ernest Michael, *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376, p. 373,
<https://doi.org/10.7146/math.scand.a-10583>, cites V. L. Klee,
*Circumspheres and inner products*, Math. Scand. **8** (1960), 363–370,
for the following bound. In every real normed plane, every subset is
`1`-paraconvex. In fact, if `z` belongs to the convex hull of
`S ∩ ball c r`, some point of that intersection has distance strictly
less than `r` from `z`.

The argument uses a contractive linear projection along the line through
`c - z`. In dimension two one constructs such a projection by taking a
minimum-norm representative of a nonzero coset modulo that line. In
every dimension the projection property is equivalent to the universal
bound of one. Weak-star compactness gives the projections from the
finite-set test for the bound.

In dimension three the supremum norm admits a three-point counterexample.
More generally, for the supremum norm on `Fin n → ℝ`, with `n ≥ 2`, the
optimal constant valid for every subset is `2 * (1 - 1 / n)`. To prove the
upper bound, orient each coordinate toward the ball center from the
convex-combination point. All points outside the proposed distance
bound have positive sum over the same group of oriented coordinates.
The lower bound uses the barycenter of a permutation orbit of a vector
with one positive coordinate and all other coordinates equal.
-/

public section

open Filter Metric Set
open scoped Pointwise Topology

namespace UWCommons.MichaelSelections

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A paraconvex image under a linear isometry gives a paraconvex set in
the source. Only ambient balls centered at points of the image are needed. -/
theorem IsParaconvex.of_linearIsometry_image {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {α : ℝ} {S : Set D} (e : D →ₗᵢ[ℝ] E) (h : IsParaconvex α (e '' S)) : IsParaconvex α S := by
  intro c r hne z hz
  have heq : e '' (S ∩ ball c r) = (e '' S) ∩ ball (e c) r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ hx.1, by simpa only [mem_ball, e.isometry.dist_eq] using hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by simpa only [mem_ball, e.isometry.dist_eq] using hy⟩, rfl⟩
  rw [← Metric.infDist_image (x := z) (t := S) e.isometry]
  apply h (e c) r
  · rw [← heq]
    exact hne.image _
  · rw [← heq]
    change e z ∈ convexHull ℝ (e.toLinearMap '' (S ∩ ball c r))
    rw [← e.toLinearMap.image_convexHull]
    exact mem_image_of_mem _ hz

/-- Every line in a real normed space of dimension at most two is the
kernel of a contractive projection. The projection has the form
`x ↦ x - L x • v`, where the linear functional `L` takes value one on
the generator `v`. -/
theorem exists_contracting_projection_along_line [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2) {v : E} (hv : v ≠ 0) :
    ∃ L : E →ₗ[ℝ] ℝ, L v = 1 ∧ ∀ x : E, ‖x - L x • v‖ ≤ ‖x‖ := by
  let P := ℝ ∙ v
  let coord := LinearEquiv.coord ℝ E v hv
  suffices ∃ Q : Submodule ℝ E, IsCompl P Q ∧
      ∀ q ∈ Q, ∀ p ∈ P, ‖q‖ ≤ ‖q + p‖ by
    obtain ⟨Q, hPQ, hmin⟩ := this
    let L := coord.toLinearMap.comp (P.projectionOnto Q hPQ)
    refine ⟨L, ?_, fun x ↦ ?_⟩
    · exact (congrArg coord
        (Submodule.projectionOnto_apply_left hPQ ⟨v, Submodule.mem_span_singleton_self v⟩)).trans
        (LinearEquiv.coord_self ℝ E v hv)
    have hproj : L x • v = P.projection Q hPQ x :=
      LinearEquiv.coord_apply_smul ℝ E v hv (P.projectionOnto Q hPQ x)
    rw [hproj]
    simpa only [sub_add_cancel] using
      hmin (x - P.projection Q hPQ x) (Submodule.sub_projection_mem hPQ x)
        (P.projection Q hPQ x) (P.projectionOnto Q hPQ x).property
  by_cases hP : P = ⊤
  · refine ⟨⊥, hP.symm ▸ isCompl_top_bot, fun q hq _ _ ↦ ?_⟩
    have hqzero : q = 0 := by simpa using hq
    rw [hqzero, norm_zero]
    exact norm_nonneg _
  obtain ⟨w, hw⟩ := SetLike.exists_notMem_of_ne_top P hP
  obtain ⟨p₀, hp₀, hp₀dist⟩ := P.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, P.zero_mem⟩ w
  let u := w - p₀
  have hu : u ∉ P := fun h ↦ hw ((sub_add_cancel w p₀) ▸ P.add_mem h hp₀)
  let Q := ℝ ∙ u
  have hspan : P ⊔ Q = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    exact hdim.trans (by
      rw [Submodule.finrank_sup_span_singleton hu, finrank_span_singleton hv])
  have hmin (p : E) (hp : p ∈ P) : ‖u‖ ≤ ‖u + p‖ := by
    have h := infDist_le_dist_of_mem (x := w) (P.sub_mem hp₀ hp)
    rwa [hp₀dist, dist_eq_norm, dist_eq_norm,
      show w - (p₀ - p) = u + p by dsimp [u]; abel] at h
  refine ⟨Q, ⟨Submodule.disjoint_span_singleton_of_notMem hu, codisjoint_iff.mpr hspan⟩,
    fun q hq p hp ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hq
  by_cases hb : b = 0
  · simp [hb]
  have h := mul_le_mul_of_nonneg_left (hmin (b⁻¹ • p) (P.smul_mem _ hp)) (norm_nonneg b)
  rw [← norm_smul, ← norm_smul, smul_add, smul_inv_smul₀ hb] at h
  exact h

/-- If the projection along `v` is contractive, a vector in the opposite
half-space is at most as far from the origin as from `v`. The vector
lies on the segment between its projection and its translate by `-v`. -/
theorem norm_le_norm_sub_of_contracting_projection {v x : E} {L : E →ₗ[ℝ] ℝ}
    (hL : L v = 1) (hP : ∀ y : E, ‖y - L y • v‖ ≤ ‖y‖) (hx : L x ≤ 0) :
    ‖x‖ ≤ ‖x - v‖ := by
  let a := L x
  let b := (-a) / (1 - a)
  let d := 1 / (1 - a)
  have ha : a ≤ 0 := hx
  have hden : 0 < 1 - a := by linarith
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr ha) hden.le
  have hd : 0 ≤ d := div_nonneg zero_le_one hden.le
  have hsum : b + d = 1 := by
    dsimp [b, d]
    field_simp
    ring
  have hm : b + d * a = 0 := by
    dsimp [b, d]
    field_simp
    ring
  have heq : b • (x - v) + d • (x - a • v) = x := by
    rw [smul_sub, smul_sub, smul_smul, sub_add_sub_comm, ← add_smul, ← add_smul,
      hsum, hm, one_smul, zero_smul, sub_zero]
  have hproj : ‖x - a • v‖ ≤ ‖x - v‖ := by
    have h := hP (x - v)
    rw [map_sub, hL] at h
    convert h using 2
    dsimp [a]
    module
  have hmem := (convex_closedBall (0 : E) ‖x - v‖)
    (by simp : x - v ∈ closedBall 0 ‖x - v‖)
    (by simpa using hproj : x - a • v ∈ closedBall 0 ‖x - v‖) hb hd hsum
  simpa [heq] using hmem

/-- If there is a contractive projection along each line, a point of
the convex hull of a set within an open ball is at distance less than
the radius from some member of that set. -/
theorem exists_dist_lt_of_mem_convexHull_inter_ball_of_contracting_projections
    (proj : ∀ v : E, v ≠ 0 → ∃ L : E →ₗ[ℝ] ℝ,
      L v = 1 ∧ ∀ x : E, ‖x - L x • v‖ ≤ ‖x‖)
    {S : Set E} {c z : E} {r : ℝ} (hz : z ∈ convexHull ℝ (S ∩ ball c r)) :
    ∃ y ∈ S ∩ ball c r, dist y z < r := by
  by_cases h : c = z
  · obtain ⟨y, hy⟩ := (convexHull_nonempty_iff.mp ⟨z, hz⟩)
    exact ⟨y, hy, h ▸ hy.2⟩
  obtain ⟨L, hL, hP⟩ := proj (c - z) (sub_ne_zero.mpr h)
  obtain ⟨y, hy, hLy⟩ : ∃ y ∈ S ∩ ball c r, L y ≤ L z := by
    by_contra! hnone
    have hsubset : S ∩ ball c r ⊆ L ⁻¹' Ioi (L z) := fun y hy ↦ hnone y hy
    exact (lt_irrefl (L z))
      (convexHull_min hsubset ((convex_Ioi _).linear_preimage L) hz)
  have hy' : L (y - z) ≤ 0 := by rwa [map_sub, sub_nonpos]
  have hdist := norm_le_norm_sub_of_contracting_projection hL hP hy'
  rw [sub_sub_sub_cancel_right] at hdist
  exact ⟨y, hy, (by simpa only [dist_eq_norm] using hdist : dist y z ≤ dist y c).trans_lt hy.2⟩

/-- The normed-plane direction of Klee's observation on p. 373 of
Michael's *Paraconvex Sets*. The result applies to every subset. -/
theorem isParaconvex_one_of_finrank_le_two [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2) (S : Set E) : IsParaconvex 1 S := by
  intro c r _ z hz
  obtain ⟨y, hy, hdist⟩ :=
    exists_dist_lt_of_mem_convexHull_inter_ball_of_contracting_projections
      (fun _ hv ↦ exists_contracting_projection_along_line hdim hv) hz
  rw [one_mul]
  exact (infDist_le_dist_of_mem hy.1).trans (dist_comm y z ▸ hdist.le)

/-- The part of the open ball centered at `w` outside the closed unit
ball lies in an open linear half-space when all finite sets are
`1`-paraconvex. -/
private theorem exists_separator_of_finite_paraconvexity
    (hpara : ∀ S : Set E, S.Finite → IsParaconvex 1 S)
    {w : E} (hw : w ≠ 0) (hwn : ‖w‖ < 2) :
    ∃ L : E →L[ℝ] ℝ, L w = 1 ∧ ∀ x : E, ‖x - w‖ < 1 → 1 < ‖x‖ → 0 < L x := by
  let D := {x : E | ‖x - w‖ < 1 ∧ 1 < ‖x‖}
  have ho : IsOpen D := (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  have hd : (0 : E) ∉ convexHull ℝ D := by
    rw [convexHull_eq_union_convexHull_finite_subsets]
    simp only [mem_iUnion, not_exists]
    intro F hFD hF
    have hne : (↑F : Set E).Nonempty := convexHull_nonempty_iff.mp ⟨0, hF⟩
    have hinside : (↑F : Set E) ⊆ ball w 1 := fun x hx ↦
      mem_ball.mpr (by simpa only [dist_eq_norm] using (hFD hx).1)
    have heq : (↑F : Set E) ∩ ball w 1 = F := inter_eq_left.mpr hinside
    have hnear := hpara (↑F) F.finite_toSet w 1 (by rwa [heq]) 0 (by rwa [heq])
    obtain ⟨x, hx, he⟩ := F.finite_toSet.isCompact.exists_infDist_eq_dist hne (0 : E)
    have hx' := (hFD hx).2
    rw [one_mul, he, dist_zero_left] at hnear
    exact hx'.not_ge hnear
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ D)
    ho.convexHull hd
  let b : ℝ := ‖w‖⁻¹ + 1 / 2
  have hwpos := norm_pos_iff.mpr hw
  have hbn : b * ‖w‖ = 1 + ‖w‖ / 2 := by dsimp [b]; field_simp
  have hb : 0 < b := by positivity
  have hb1 : 0 ≤ b - 1 := by
    apply nonneg_of_mul_nonneg_right _ hwpos
    rw [mul_comm, sub_mul, one_mul, hbn]
    linarith
  have hbw : b • w ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [show b • w - w = (b - 1) • w by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg hb1,
        sub_mul, one_mul, hbn]
      linarith
    · rw [norm_smul, Real.norm_of_nonneg hb.le, hbn]
      linarith
  have hfw : 0 < f w := by
    have h := hf (b • w) (subset_convexHull ℝ D hbw)
    rw [map_zero, map_smul, smul_eq_mul] at h
    exact pos_of_mul_pos_right h hb.le
  refine ⟨(f w)⁻¹ • f, ?_, fun x hball hnorm ↦ ?_⟩
  · simp [hfw.ne']
  · have h := hf x (subset_convexHull ℝ D ⟨hball, hnorm⟩)
    rw [map_zero] at h
    exact mul_pos (inv_pos.mpr hfw) h

/-- A strict separation condition for a translated ball makes the
projection along that translation contractive up to an error of twice
the translation length on the unit ball. -/
private theorem norm_sub_smul_le_of_separates_unit_ball {w : E} {L : E →L[ℝ] ℝ}
    (hL : L w = 1) (hsep : ∀ x : E, ‖x - w‖ < 1 → 1 < ‖x‖ → 0 < L x)
    {x : E} (hx : ‖x‖ ≤ 1) : ‖x - L x • w‖ ≤ 1 + 2 * ‖w‖ := by
  have hstep (y : E) (hy : ‖y‖ ≤ 1) (hside : L (y + w) < 0) : ‖y + w‖ ≤ 1 := by
    let K := {y : E | ‖y + w‖ ≤ 1} ∪ {y | 0 ≤ L (y + w)}
    have hclosed : IsClosed K :=
      (isClosed_le (continuous_id.add continuous_const).norm continuous_const).union
        (isClosed_le continuous_const (L.continuous.comp (continuous_id.add continuous_const)))
    have hsub : ball (0 : E) 1 ⊆ K := by
      intro q hq
      by_cases hqn : ‖q + w‖ ≤ 1
      · exact Or.inl hqn
      · exact Or.inr (hsep _ (by simpa using hq : ‖q + w - w‖ < 1) (lt_of_not_ge hqn)).le
    have hmem : y ∈ closure (ball (0 : E) 1) := by
      simpa [closure_ball _ one_ne_zero] using hy
    exact (closure_minimal hsub hclosed hmem).resolve_right hside.not_ge
  suffices hminus : ∀ y : E, ‖y‖ ≤ 1 → L y ≤ 0 → ‖y - L y • w‖ ≤ 1 + 2 * ‖w‖ by
    by_cases hxsign : L x ≤ 0
    · exact hminus x hx hxsign
    · have h := hminus (-x) (by simpa using hx) (by rw [map_neg]; linarith [lt_of_not_ge hxsign])
      rwa [map_neg, neg_smul, show -x - -(L x • w) = -(x - L x • w) by abel, norm_neg] at h
  intro y hy hyL
  let a := -L y
  let k := ⌊a⌋₊ - 1
  have ha : 0 ≤ a := neg_nonneg.mpr hyL
  have hk : (k : ℝ) ≤ a := (by exact_mod_cast Nat.sub_le ⌊a⌋₊ 1 :
    (k : ℝ) ≤ (⌊a⌋₊ : ℝ)).trans (Nat.floor_le ha)
  have hrem : a - (k : ℝ) ≤ 2 := by
    have he : ⌊a⌋₊ ≤ k + 1 := by dsimp [k]; omega
    have heR : (⌊a⌋₊ : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast he
    linarith [Nat.lt_floor_add_one a]
  have hwalk (n : ℕ) (hn : n ≤ k) : ‖y + (n : ℝ) • w‖ ≤ 1 := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have hns : (n : ℝ) + 1 < a := by
        have hf : n + 2 ≤ ⌊a⌋₊ := by dsimp [k] at hn; omega
        have hfR : (n : ℝ) + 2 ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hf
        linarith [Nat.floor_le ha]
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      refine hstep _ (ih (Nat.le_of_succ_le hn)) ?_
      rw [map_add, map_add, map_smul, hL, smul_eq_mul, mul_one]
      linarith
  rw [sub_eq_add_neg, ← neg_smul, ← show (k : ℝ) + (a - (k : ℝ)) = -L y by dsimp [a]; ring,
    add_smul, ← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hwalk k le_rfl) (by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk)]
    exact mul_le_mul_of_nonneg_right hrem (norm_nonneg w)))

/-- In a real normed space where every finite set is `1`-paraconvex,
every line is the kernel of a contractive projection. Take a weak-star
cluster point of the half-space functionals for small translations
along the line. -/
theorem exists_contracting_projection_of_finite_paraconvexity
    (hpara : ∀ S : Set E, S.Finite → IsParaconvex 1 S) {v : E} (hv : v ≠ 0) :
    ∃ L : E →L[ℝ] ℝ, L v = 1 ∧ ∀ x : E, ‖x - L x • v‖ ≤ ‖x‖ := by
  classical
  let t (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / ‖v‖
  let w (n : ℕ) : E := t n • v
  have hvpos := norm_pos_iff.mpr hv
  have htpos (n : ℕ) : 0 < t n := by positivity
  have hwn (n : ℕ) : ‖w n‖ = 1 / ((n : ℝ) + 1) := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (htpos n).le]
    exact div_mul_cancel₀ _ hvpos.ne'
  have hwle (n : ℕ) : ‖w n‖ ≤ 1 := by
    rw [hwn, div_le_iff₀ (by positivity)]
    simp
  have hwne (n : ℕ) : w n ≠ 0 := smul_ne_zero (htpos n).ne' hv
  choose f hf hsep using fun n ↦
    exists_separator_of_finite_paraconvexity hpara (hwne n) ((hwle n).trans_lt one_lt_two)
  let F (n : ℕ) : E →L[ℝ] ℝ := t n • f n
  have hscale (n : ℕ) (x : E) : F n x • v = f n x • w n := by
    simp only [F, w, smul_apply, smul_eq_mul, smul_smul, mul_comm]
  have hF (n : ℕ) : F n v = 1 := by simpa [F, w, smul_eq_mul] using hf n
  have hunit (n : ℕ) {x : E} (hx : ‖x‖ ≤ 1) : ‖x - F n x • v‖ ≤ 1 + 2 * ‖w n‖ := by
    rw [hscale]
    exact norm_sub_smul_le_of_separates_unit_ball (hf n) (hsep n) hx
  have hbound (n : ℕ) (x : E) : ‖x - F n x • v‖ ≤ (1 + 2 * ‖w n‖) * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hnpos := norm_pos_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
    have hx' : ‖x‖ • u = x := smul_inv_smul₀ hnpos.ne' x
    have he : ‖x‖ • (u - F n u • v) = x - F n x • v := by
      rw [smul_sub, hx', smul_smul, ← smul_eq_mul, ← map_smul, hx']
    rw [← he, norm_smul, Real.norm_of_nonneg hnpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit n hu.le) hnpos.le
  have hFbound (n : ℕ) : ‖F n‖ ≤ 4 / ‖v‖ := by
    apply (F n).opNorm_le_bound (by positivity)
    intro x
    have hb := calc
      ‖F n x • v‖ = ‖x - (x - F n x • v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - F n x • v‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + (1 + 2 * ‖w n‖) * ‖x‖ := add_le_add_right (hbound n x) _
      _ ≤ 4 * ‖x‖ := by nlinarith [mul_le_mul_of_nonneg_right (hwle n) (norm_nonneg x)]
    rw [norm_smul] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hvpos]
    exact hb
  let A : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall 0 (4 / ‖v‖)
  let seq (n : ℕ) : WeakDual ℝ E × ℝ := (StrongDual.toWeakDual (F n), ‖w n‖)
  have hcompact : IsCompact (A ×ˢ Icc (0 : ℝ) 1) :=
    (WeakDual.isCompact_closedBall 0 _).prod isCompact_Icc
  obtain ⟨⟨L, r⟩, _, hlim⟩ := hcompact.exists_mapClusterPt (f := atTop) (u := seq)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall (fun n ↦
      ⟨mem_closedBall_zero_iff.mpr (hFbound n), norm_nonneg _, hwle n⟩ :
      ∀ n, seq n ∈ A ×ˢ Icc (0 : ℝ) 1))))
  have hr0 : r = 0 := by
    have hw0 : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) := by
      simpa only [hwn] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hrc : MapClusterPt r atTop (fun n ↦ ‖w n‖) :=
      hlim.continuousAt_comp continuous_snd.continuousAt
    by_contra h
    exact (hrc.clusterPt.mono hw0).ne (disjoint_nhds_nhds.mpr h).eq_bot
  have hev (x : E) : Continuous (fun p : WeakDual ℝ E × ℝ ↦ p.1 x) :=
    (WeakDual.eval_continuous x).comp continuous_fst
  refine ⟨L.toStrongDual, ?_, fun x ↦ ?_⟩
  · have hclosed : IsClosed {p : WeakDual ℝ E × ℝ | p.1 v = 1} :=
      isClosed_eq (hev v) continuous_const
    exact hclosed.mem_of_mapClusterPt hlim (Eventually.of_forall hF)
  · have hclosed : IsClosed
        {p : WeakDual ℝ E × ℝ | ‖x - p.1 x • v‖ ≤ (1 + 2 * p.2) * ‖x‖} :=
      isClosed_le (continuous_const.sub ((hev x).smul continuous_const)).norm
        ((continuous_const.add (continuous_const.mul continuous_snd)).mul continuous_const)
    have hL := hclosed.mem_of_mapClusterPt hlim (Eventually.of_forall fun n ↦ hbound n x)
    change ‖x - L x • v‖ ≤ (1 + 2 * r) * ‖x‖ at hL
    simpa [hr0] using hL

/-- Universal `1`-paraconvexity is equivalent to the existence of a
contractive linear projection along every line in a real normed space.
For the forward implication it is enough to test finite sets. -/
theorem forall_isParaconvex_one_iff_exists_contracting_projections :
    (∀ S : Set E, IsParaconvex 1 S) ↔
      ∀ v : E, v ≠ 0 → ∃ L : E →L[ℝ] ℝ, L v = 1 ∧ ∀ x : E, ‖x - L x • v‖ ≤ ‖x‖ := by
  constructor
  · intro h v hv
    exact exists_contracting_projection_of_finite_paraconvexity (fun S _ ↦ h S) hv
  · intro h S c r _ z hz
    obtain ⟨y, hy, hd⟩ := exists_dist_lt_of_mem_convexHull_inter_ball_of_contracting_projections
      (fun v hv ↦ by
        obtain ⟨L, hL, hnorm⟩ := h v hv
        exact ⟨L.toLinearMap, hL, hnorm⟩) hz
    rw [one_mul]
    exact (infDist_le_dist_of_mem hy.1).trans (dist_comm y z ▸ hd.le)

end Projection

section SupremumNorm

open scoped BigOperators

/-- For the supremum norm on `ℝⁿ`, every subset is
`2 * (1 - 1 / n)`-paraconvex when `n ≥ 2`. -/
theorem isParaconvex_supremumNorm {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n → ℝ)) :
    IsParaconvex (2 * (1 - 1 / (n : ℝ))) S := by
  intro c r h z hz
  let a : ℝ := 2 * (1 - 1 / (n : ℝ))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have : 1 / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hnpos).mpr (by linarith)
    linarith
  have ha2 : a ≤ 2 := by dsimp [a]; have := one_div_nonneg.mpr hnpos.le; linarith
  have hr := nonempty_ball.mp (h.mono inter_subset_right)
  change infDist z S ≤ a * r
  by_contra! hfar
  let sign (i : Fin n) : ℝ := if z i ≤ c i then 1 else -1
  let center (i : Fin n) : ℝ := sign i * (c i - z i)
  let I := Finset.univ.filter fun i ↦ (a - 1) * r < center i
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i ∈ I, sign i • LinearMap.proj i
  have hcenter (i : Fin n) : 0 ≤ center i := by
    dsimp [center, sign]
    split_ifs with hi
    · simp [sub_nonneg.mpr hi]
    · linarith
  have habs (i : Fin n) (t : ℝ) : |sign i * t| = |t| := by
    dsimp [sign]
    split_ifs <;> simp
  have hpositive (y : Fin n → ℝ) (hy : y ∈ S ∩ ball c r) : L z < L y := by
    let d (i : Fin n) : ℝ := sign i * (y i - z i)
    have hopen (i : Fin n) : |d i - center i| < r := by
      have hball : ‖y - c‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hy.2
      simpa only [d, center, ← mul_sub, sub_sub_sub_cancel_right, habs, Pi.sub_apply,
        Real.norm_eq_abs] using (pi_norm_lt_iff hr).mp hball i
    have hdy : a * r < ‖y - z‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hfar.trans_le (infDist_le_dist_of_mem hy.1)
    have hnonneg : 0 ≤ a * r := mul_nonneg (zero_le_one.trans ha1) hr.le
    have hcoord : ∃ i : Fin n, a * r < |d i| := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, d, habs, not_le] using
        not_forall.mp (mt (pi_norm_le_iff_of_nonneg hnonneg).mpr hdy.not_ge)
    obtain ⟨i, hi⟩ := hcoord
    have hhigh : a * r < d i := by
      have hb := (abs_lt.mp (hopen i)).1
      have hm : 0 ≤ (a - 1) * r := mul_nonneg (sub_nonneg.mpr ha1) hr.le
      rcases lt_abs.mp hi with hip | hin
      · exact hip
      · linarith [hcenter i]
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      linarith [(abs_lt.mp (hopen i)).2]⟩
    have hsmall (j : Fin n) (hj : j ∈ I.erase i) : (a - 2) * r ≤ d j := by
      have hjc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      linarith [(abs_lt.mp (hopen j)).1]
    have hcard : ((I.erase i).card : ℝ) ≤ (n : ℝ) - 1 := by
      have hle : I.card ≤ n := by
        simpa using Finset.card_le_card (Finset.subset_univ I)
      have he := Finset.card_erase_add_one hiI
      have hiNat : (I.erase i).card + 1 ≤ n := he.trans_le hle
      have hiReal : ((I.erase i).card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hiNat
      linarith
    have hzero : ((n : ℝ) - 1) * ((a - 2) * r) + a * r = 0 := by
      dsimp [a]
      field_simp
      ring
    have hsum : 0 < ∑ j ∈ I, d j := by
      rw [← Finset.sum_erase_add I d hiI]
      calc
        0 = ((n : ℝ) - 1) * ((a - 2) * r) + a * r := hzero.symm
        _ ≤ ((I.erase i).card : ℝ) * ((a - 2) * r) + a * r :=
          add_le_add_left (mul_le_mul_of_nonpos_right hcard
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha2) hr.le)) _
        _ < (∑ j ∈ I.erase i, d j) + d i := by
          refine add_lt_add_of_le_of_lt ?_ hhigh
          simpa only [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum hsmall
    have hsum_eq : L y - L z = ∑ j ∈ I, d j := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, ← Finset.sum_sub_distrib, d, mul_sub]
    linarith
  exact (lt_irrefl (L z))
    (convexHull_min (show S ∩ ball c r ⊆ L ⁻¹' Ioi (L z) from hpositive)
      ((convex_Ioi (L z)).linear_preimage L) hz)

/-- The supremum-norm estimate is sharp, witnessed by a set of `n` points.
The barycenter is the origin and each point's norm equals the bound. -/
theorem exists_finite_not_isParaconvex_supremumNorm {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α < 2 * (1 - 1 / (n : ℝ))) :
    ∃ S : Set (Fin n → ℝ), S.Finite ∧ S.ncard = n ∧ ¬ IsParaconvex α S := by
  classical
  let a : ℝ := 2 * (1 - 1 / (n : ℝ))
  let b : ℝ := 2 / (n : ℝ)
  let p (i j : Fin n) : ℝ := if i = j then a else -b
  let c : Fin n → ℝ := fun _ ↦ 1 - b
  let S := range p
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hb : 0 ≤ b := div_nonneg (by norm_num) hnpos.le
  have hb1 : b ≤ 1 := (div_le_iff₀ hnpos).mpr (by simpa using hnR)
  have hab : a + b = 2 := by dsimp [a, b]; ring
  have hb_le : b ≤ a := by linarith
  have ha : 0 ≤ a := hb.trans hb_le
  have hi : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hi⟩⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have he := congrFun hij i
    have hne' : j ≠ i := fun h ↦ hne h.symm
    simp only [p, ite_eq_left rfl, ite_eq_right hne'] at he
    linarith
  have hcard : S.ncard = n := by simpa [S] using ncard_range_of_injective hp_inj
  refine ⟨S, finite_range p, hcard, fun hS ↦ ?_⟩
  have hdist (i : Fin n) : a ≤ dist 0 (p i) := by
    rw [dist_zero_left]
    simpa only [p, ite_eq_left rfl, Real.norm_of_nonneg ha] using norm_le_pi_norm (p i) i
  have hInf : a ≤ infDist 0 S :=
    (le_infDist (s := S) (range_nonempty p)).mpr fun _ hy ↦ by
      obtain ⟨i, rfl⟩ := hy
      exact hdist i
  have hsum : (∑ i : Fin n, (n : ℝ)⁻¹ • p i) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have he (i : Fin n) (hij : i ∈ Finset.univ.erase j) : p i j = -b :=
      ite_eq_right (Finset.ne_of_mem_erase hij)
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, p, ite_eq_left rfl]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp [a, b]
    field_simp
    ring
  have hall (r : ℝ) (hr : 1 < r) : a ≤ α * r := by
    have hp (i : Fin n) : p i ∈ S ∩ ball c r := by
      refine ⟨mem_range_self _, mem_ball.mpr ?_⟩
      rw [dist_eq_norm, pi_norm_lt_iff (zero_lt_one.trans hr)]
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hij : |p i j - c j| = 1 := by
        by_cases h : i = j
        · have : p i j - c j = 1 := by simp [p, c, h]; linarith
          rw [this, abs_one]
        · have : p i j - c j = -1 := by simp [p, c, h]; ring
          rw [this, abs_neg, abs_one]
      rwa [hij]
    have hw : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hnpos.ne']
    have hz := (convex_convexHull ℝ (S ∩ ball c r)).sum_mem
      (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (t := Finset.univ)
      (fun _ _ ↦ inv_nonneg.mpr hnpos.le) hw
      (fun i _ ↦ subset_convexHull ℝ _ (hp i))
    rw [hsum] at hz
    exact hInf.trans (hS c r ⟨_, hp ⟨0, hi⟩⟩ 0 hz)
  have hclosed : IsClosed {r : ℝ | a ≤ α * r} :=
    isClosed_le continuous_const (continuous_const.mul continuous_id)
  have hone : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by simp [closure_Ioi]
  have hle := closure_minimal (fun _ hr ↦ hall _ hr) hclosed hone
  change a ≤ α * 1 at hle
  exact hα.not_ge (by simpa [a] using hle)

/-- The constants valid for every subset of a supremum-norm power of the
real line are exactly those at least `2 * (1 - 1 / n)`. In particular the
threshold is one in dimension two and four thirds in dimension three. -/
theorem forall_isParaconvex_supremumNorm_iff {n : ℕ} (hn : 2 ≤ n) {α : ℝ} :
    (∀ S : Set (Fin n → ℝ), IsParaconvex α S) ↔ 2 * (1 - 1 / (n : ℝ)) ≤ α := by
  constructor
  · intro h
    by_contra! hα
    obtain ⟨S, _, _, hS⟩ := exists_finite_not_isParaconvex_supremumNorm hn hα
    exact hS (h S)
  · intro hα S c r h z hz
    have hr := nonempty_ball.mp (h.mono inter_subset_right)
    exact (isParaconvex_supremumNorm hn S c r h z hz).trans
      (mul_le_mul_of_nonneg_right hα hr.le)

end SupremumNorm

end UWCommons.MichaelSelections
