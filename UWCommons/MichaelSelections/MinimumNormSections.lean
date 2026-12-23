module

public import Mathlib.Analysis.Complex.Basic
public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.Semicontinuity.KatetovTong
import TauCeti.Analysis.Convex.Topology

/-!
# Minimum-norm lifts of Banach-space quotients

Proposition 7.2 of Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>,
gives a continuous homogeneous right inverse for every continuous linear
surjection of Banach spaces. The right inverse can have a uniform norm
bound arbitrarily close to the best bound for individual lifts.

There is a three-dimensional real Banach space and a quotient onto the
Euclidean plane for which every vector has a lift of the same norm, but
no continuous right inverse attains this bound. More precisely, a
contractive linear surjection carries its closed unit ball onto the
target closed unit ball, has a continuous real-homogeneous right inverse
of norm bound `1 + ε` for every `ε > 0`, and has no continuous
norm-nonincreasing right inverse. The source dimension is minimal:
individual norm-preserving lifts suffice for a linear isometric right
inverse when the source has dimension at most two.

Take the convex hull of the upper half of the Euclidean unit disk at
height one and the lower half at height minus one. This is a symmetric
convex neighborhood of zero, so its gauge gives a norm. The projection
onto the plane carries this unit ball onto the disk. Strict convexity of
the disk forces the only unit-ball lift of a strictly upper circular
point to have height one, and forces height minus one on the strictly
lower arc. The two arcs approach the same boundary point. Rescaling the
arcs rules out a continuous minimum-norm section on a neighborhood of
each nonzero real point. Every choice of minimum-norm representatives
on the whole plane is continuous precisely at zero and at points off
the real axis.

For a continuous map from a normal space to the Euclidean plane, a
continuous minimum-norm lift exists exactly when the closures of the
inverse images of the two open half-planes intersect only at zeros of
the map. If a minimum-norm lift is prescribed on a closed subset, it
extends exactly when the same closure condition holds and the height of
the prescription equals the forced height wherever the subset meets
either closure. This applies the real-interval selection principle of
§3 with the closed-set prescription of Example 1.3*.
-/

public section

open Filter Metric Set Topology

namespace UWCommons.MichaelSelections

/-- In source dimension at most two, the existence of individual
norm-preserving lifts implies existence of a linear isometric section. -/
theorem exists_linearIsometry_rightInverse_of_finrank_le_two
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) (hE : Module.finrank ℝ E ≤ 2)
    (h : ∀ y, ∃ x, T x = y ∧ ‖x‖ = ‖y‖) :
    ∃ R : Y →ₗᵢ[ℝ] E, Function.RightInverse R T := by
  have hT : Function.Surjective T := fun y ↦ (h y).imp fun _ hx ↦ hx.1
  have : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective T.toLinearMap hT
  have hdim := T.toLinearMap.finrank_le_finrank_of_surjective hT
  by_cases hzero : Module.finrank ℝ Y = 0
  · have hy := (finrank_zero_iff_forall_zero.mp hzero)
    let R : Y →ₗᵢ[ℝ] E :=
      ⟨0, fun y ↦ by simp [hy y]⟩
    exact ⟨R, fun y ↦ by simp [R, hy y]⟩
  by_cases hone : Module.finrank ℝ Y = 1
  · obtain ⟨y₀, hy₀⟩ : ∃ y : Y, y ≠ 0 := by
      by_contra! hzero'
      exact hzero (finrank_zero_iff_forall_zero.mpr hzero')
    obtain ⟨x₀, hx₀, hn₀⟩ := h y₀
    let L := LinearMap.toSpanSingleton ℝ Y y₀
    have hL : Function.Bijective L := ⟨smul_left_injective ℝ hy₀,
      exists_smul_eq_of_finrank_eq_one hone hy₀⟩
    let e := LinearEquiv.ofBijective L hL
    let R₀ := (LinearMap.toSpanSingleton ℝ E x₀).comp e.symm.toLinearMap
    have hcalc (y : Y) : y = e.symm y • y₀ := (e.apply_symm_apply y).symm
    let R : Y →ₗᵢ[ℝ] E :=
      ⟨R₀, fun y ↦ by
        change ‖e.symm y • x₀‖ = ‖y‖
        rw [norm_smul, hn₀, ← norm_smul, ← hcalc y]⟩
    refine ⟨R, fun y ↦ ?_⟩
    change T (e.symm y • x₀) = y
    rw [map_smul, hx₀, ← hcalc y]
  · have hdim' : Module.finrank ℝ E = Module.finrank ℝ Y := by omega
    have hinj : Function.Injective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hT
    let e := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hT⟩
    have he (y : Y) : T (e.symm y) = y := e.apply_symm_apply y
    have hn (y : Y) : ‖e.symm y‖ = ‖y‖ := by
      obtain ⟨x, hx, hnx⟩ := h y
      rw [hinj ((he y).trans hx.symm), hnx]
    exact ⟨⟨e.symm.toLinearMap, hn⟩, he⟩

private noncomputable def upperHalfDisk : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}
private noncomputable def lowerHalfDisk : Set ℂ := closedBall 0 1 ∩ {z | z.im ≤ 0}

private theorem isCompact_upperHalfDisk : IsCompact upperHalfDisk :=
  (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const Complex.continuous_im)

private theorem isCompact_lowerHalfDisk : IsCompact lowerHalfDisk :=
  (isCompact_closedBall 0 1).inter_right (isClosed_le Complex.continuous_im continuous_const)

private theorem convex_upperHalfDisk : Convex ℝ upperHalfDisk :=
  (convex_closedBall 0 1).inter (convex_halfSpace_im_ge 0)

private theorem convex_lowerHalfDisk : Convex ℝ lowerHalfDisk :=
  (convex_closedBall 0 1).inter (convex_halfSpace_im_le 0)

private noncomputable def liftedDisk : Set (ℂ × ℝ) :=
  convexJoin ℝ (upperHalfDisk ×ˢ {1}) (lowerHalfDisk ×ˢ {-1})

private theorem isCompact_liftedDisk : IsCompact liftedDisk :=
  (isCompact_upperHalfDisk.prod isCompact_singleton).convexJoin
    (isCompact_lowerHalfDisk.prod isCompact_singleton)

private theorem convex_liftedDisk : Convex ℝ liftedDisk :=
  (convex_upperHalfDisk.prod (convex_singleton _)).convexJoin
    (convex_lowerHalfDisk.prod (convex_singleton _))

private theorem neg_mem_liftedDisk {p : ℂ × ℝ} (hp : p ∈ liftedDisk) : -p ∈ liftedDisk := by
  obtain ⟨u, hu, v, hv, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hp
  have hv' : -v ∈ upperHalfDisk ×ˢ ({1} : Set ℝ) := by
    rcases hv with ⟨⟨hv, hvi⟩, hvt⟩
    exact ⟨⟨by simpa only [mem_closedBall_zero_iff, Prod.fst_neg, norm_neg] using hv,
      by simpa only [mem_ofPred_eq, Prod.fst_neg, Complex.neg_im, neg_nonneg] using hvi⟩,
      by simpa using congrArg Neg.neg (mem_singleton_iff.mp hvt)⟩
  have hu' : -u ∈ lowerHalfDisk ×ˢ ({-1} : Set ℝ) := by
    rcases hu with ⟨⟨hu, hui⟩, hut⟩
    exact ⟨⟨by simpa only [mem_closedBall_zero_iff, Prod.fst_neg, norm_neg] using hu,
      by simpa only [mem_ofPred_eq, Prod.fst_neg, Complex.neg_im, neg_nonpos] using hui⟩,
      by simpa using congrArg Neg.neg (mem_singleton_iff.mp hut)⟩
  exact mem_convexJoin.mpr ⟨-v, hv', -u, hu', b, a, hb, ha, by linarith, by
    rw [smul_neg, smul_neg, ← neg_add_rev]⟩

private theorem ball_subset_liftedDisk : ball (0 : ℂ × ℝ) (1 / 8) ⊆ liftedDisk := by
  rintro ⟨z, t⟩ h
  have hnorm : ‖z‖ < 1 / 8 ∧ ‖t‖ < 1 / 8 := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using h
  have ht : |t| < 1 / 8 := hnorm.2
  have hi : |z.im| < 1 / 8 := Complex.abs_im_le_norm z |>.trans_lt hnorm.1
  let a : ℝ := (1 + t) / 2
  let b : ℝ := (1 - t) / 2
  have ha : 1 / 4 ≤ a := by dsimp [a]; linarith [(abs_lt.mp ht).1]
  have hb : 1 / 4 ≤ b := by dsimp [b]; linarith [(abs_lt.mp ht).2]
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have ha₁ : a ≤ 1 := by linarith
  have hb₁ : b ≤ 1 := by linarith
  let u := z + (b / 2) • Complex.I
  let v := z - (a / 2) • Complex.I
  have hu : u ∈ upperHalfDisk := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · calc
        ‖u‖ ≤ ‖z‖ + ‖(b / 2) • Complex.I‖ := norm_add_le _ _
        _ ≤ 1 := by
          rw [norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
          linarith [hnorm.1]
    · change 0 ≤ (z + (b / 2) • Complex.I).im
      simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
      linarith [(abs_lt.mp hi).1]
  have hv : v ∈ lowerHalfDisk := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · calc
        ‖v‖ ≤ ‖z‖ + ‖(a / 2) • Complex.I‖ := norm_sub_le _ _
        _ ≤ 1 := by
          rw [norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
          linarith [hnorm.1]
    · change (z - (a / 2) • Complex.I).im ≤ 0
      simp only [Complex.sub_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
      linarith [(abs_lt.mp hi).2]
  apply mem_convexJoin.mpr
  refine ⟨(u, 1), ⟨hu, by simp⟩, (v, -1), ⟨hv, by simp⟩, a, b,
    by positivity, by positivity, hab, ?_⟩
  apply Prod.ext
  · change a • u + b • v = z
    simp only [u, v, smul_add, smul_sub, smul_smul]
    rw [show a * (b / 2) = b * (a / 2) by ring]
    calc
      _ = a • z + b • z := by abel
      _ = z := by rw [← add_smul, hab, one_smul]
  · change a * 1 + b * (-1) = t
    dsimp [a, b]
    ring

private theorem liftedDisk_subset_closedBall : liftedDisk ⊆ closedBall 0 1 := by
  refine convexJoin_subset ?_ ?_ (convex_closedBall 0 1)
  · rintro ⟨z, t⟩ ⟨⟨hz, _⟩, ht⟩
    have htz : t = 1 := ht
    subst t
    simpa [Prod.norm_def, mem_closedBall_zero_iff] using hz
  · rintro ⟨z, t⟩ ⟨⟨hz, _⟩, ht⟩
    have htz : t = -1 := ht
    subst t
    simpa [Prod.norm_def, mem_closedBall_zero_iff] using hz

private theorem liftedDisk_nhds : liftedDisk ∈ 𝓝 0 :=
  mem_of_superset (ball_mem_nhds 0 (by norm_num)) ball_subset_liftedDisk

private theorem liftedDisk_absorbent : Absorbent ℝ liftedDisk :=
  absorbent_nhds_zero liftedDisk_nhds

private theorem gauge_liftedDisk_le_one {p : ℂ × ℝ} :
    gauge liftedDisk p ≤ 1 ↔ p ∈ liftedDisk := by
  rw [gauge_le_one_iff_mem_closure convex_liftedDisk liftedDisk_nhds,
    isCompact_liftedDisk.isClosed.closure_eq]

private theorem upper_lift_mem_liftedDisk {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : 0 ≤ z.im) :
    (z, (1 : ℝ)) ∈ liftedDisk := by
  apply subset_convexJoin_left
    (show (lowerHalfDisk ×ˢ ({-1} : Set ℝ)).Nonempty from ⟨(0, -1), by simp [lowerHalfDisk]⟩)
  exact ⟨⟨mem_closedBall_zero_iff.mpr hz, hi⟩, by simp⟩

private theorem lower_lift_mem_liftedDisk {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : z.im ≤ 0) :
    (z, (-1 : ℝ)) ∈ liftedDisk := by
  have h : (-z, (1 : ℝ)) ∈ liftedDisk :=
    upper_lift_mem_liftedDisk (by simpa using hz) (by simpa using hi)
  simpa using neg_mem_liftedDisk h

private theorem lift_height_of_im_pos {z : ℂ} {t : ℝ} (hz : ‖z‖ = 1)
    (hi : 0 < z.im) (h : (z, t) ∈ liftedDisk) : t = 1 := by
  obtain ⟨u, ⟨⟨hu, hui⟩, hut⟩, v, ⟨⟨hv, hvi⟩, hvt⟩, a, b, ha, hb, hab, hp⟩ :=
    mem_convexJoin.mp h
  have hz' : a • u.1 + b • v.1 = z := congrArg Prod.fst hp
  have ht' : a * u.2 + b * v.2 = t := congrArg Prod.snd hp
  have hne : z ≠ v.1 := by
    have hv₀ : v.1.im ≤ 0 := hvi
    intro heq
    rw [heq] at hi
    exact (not_lt_of_ge hv₀) hi
  have hb₀ : b = 0 := by
    by_contra hb₀
    have ha₀ : 0 < a := by
      by_contra! h
      have ha' : a = 0 := le_antisymm h ha
      have hb' : b = 1 := by linarith
      apply hne
      simpa [ha', hb'] using hz'.symm
    have huv : u.1 ≠ v.1 := by
      intro huv
      apply hne
      simpa only [huv, ← add_smul, hab, one_smul] using hz'.symm
    have hInt := strictConvex_closedBall ℝ (0 : ℂ) 1 hu hv huv ha₀
      (lt_of_le_of_ne hb (Ne.symm hb₀)) hab
    rw [hz', interior_closedBall (0 : ℂ) one_ne_zero, mem_ball_zero_iff, hz] at hInt
    exact (lt_irrefl _) hInt
  have ha₁ : a = 1 := by linarith
  simpa [ha₁, hb₀, show u.2 = 1 from hut] using ht'.symm

private theorem lift_height_of_im_neg {z : ℂ} {t : ℝ} (hz : ‖z‖ = 1)
    (hi : z.im < 0) (h : (z, t) ∈ liftedDisk) : t = -1 := by
  have hneg : (-z, -t) ∈ liftedDisk := neg_mem_liftedDisk h
  have hm : -t = 1 :=
    lift_height_of_im_pos (by simpa using hz) (by simpa using hi) hneg
  linarith

/-- The real product `ℂ × ℝ` normed by the gauge of the convex hull of
the two lifted half disks. -/
@[expose] def LiftedDiskSpace := ℂ × ℝ

instance : AddCommGroup LiftedDiskSpace := inferInstanceAs (AddCommGroup (ℂ × ℝ))

noncomputable instance : Module ℝ LiftedDiskSpace := inferInstanceAs (Module ℝ (ℂ × ℝ))

private noncomputable def liftedDiskGauge : Seminorm ℝ (ℂ × ℝ) :=
  gaugeSeminorm ((balanced_iff_neg_mem convex_liftedDisk).mpr (fun _ ↦ neg_mem_liftedDisk))
    convex_liftedDisk liftedDisk_absorbent

noncomputable section

private local instance : Norm LiftedDiskSpace := ⟨gauge liftedDisk⟩

private theorem liftedDiskSpace_core : NormedSpace.Core ℝ LiftedDiskSpace where
  norm_nonneg x := gauge_nonneg x
  norm_smul a x := by
    change gauge liftedDisk (a • (x : ℂ × ℝ)) = ‖a‖ * gauge liftedDisk (x : ℂ × ℝ)
    exact liftedDiskGauge.smul' a x
  norm_triangle x y := by
    change gauge liftedDisk ((x : ℂ × ℝ) + (y : ℂ × ℝ)) ≤
      gauge liftedDisk (x : ℂ × ℝ) + gauge liftedDisk (y : ℂ × ℝ)
    exact liftedDiskGauge.add_le' x y
  norm_eq_zero_iff x := by
    change gauge liftedDisk (x : ℂ × ℝ) = 0 ↔ (x : ℂ × ℝ) = 0
    exact gauge_eq_zero liftedDisk_absorbent
      ((NormedSpace.isVonNBounded_closedBall ℝ (ℂ × ℝ) 1).subset liftedDisk_subset_closedBall)

@[no_expose] noncomputable instance : NormedAddCommGroup LiftedDiskSpace := by
  exact NormedAddCommGroup.ofCore liftedDiskSpace_core

@[no_expose] noncomputable instance : NormedSpace ℝ LiftedDiskSpace := by
  exact NormedSpace.ofCore liftedDiskSpace_core

end

private noncomputable def liftCoordinates : LiftedDiskSpace →ₗ[ℝ] ℂ × ℝ where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ LiftedDiskSpace :=
  FiniteDimensional.of_injective liftCoordinates fun _ _ h ↦ h

instance : CompleteSpace LiftedDiskSpace := FiniteDimensional.completeSpace ℝ _

private theorem liftCoordinates_norm_le (x : LiftedDiskSpace) : ‖liftCoordinates x‖ ≤ ‖x‖ := by
  change ‖liftCoordinates x‖ ≤ gauge liftedDisk (liftCoordinates x)
  rw [← div_one ‖liftCoordinates x‖, ← gauge_closedBall zero_le_one]
  exact gauge_mono liftedDisk_absorbent liftedDisk_subset_closedBall _

private noncomputable def liftCoordinatesCLM : LiftedDiskSpace →L[ℝ] ℂ × ℝ :=
  liftCoordinates.mkContinuous 1 fun x ↦ by simpa using liftCoordinates_norm_le x

/-- Projection of the lifted-disk normed space onto the Euclidean plane. -/
noncomputable def liftedDiskProjection : LiftedDiskSpace →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp liftCoordinatesCLM

/-- The vertical coordinate of the lifted-disk normed space. -/
noncomputable def liftedDiskHeight : LiftedDiskSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp liftCoordinatesCLM

private theorem liftedDiskProjection_norm_le (x : LiftedDiskSpace) :
    ‖liftedDiskProjection x‖ ≤ ‖x‖ := by
  exact (norm_fst_le (liftCoordinates x)).trans (liftCoordinates_norm_le x)

private theorem liftedDiskProjection_exists_norm_eq (z : ℂ) :
    ∃ x : LiftedDiskSpace, liftedDiskProjection x = z ∧ ‖x‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, liftedDiskProjection.map_zero, by simp⟩
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hz₀.ne']
  have hlift : ∃ x : LiftedDiskSpace, liftedDiskProjection x = u ∧ ‖x‖ ≤ 1 := by
    rcases le_total 0 u.im with hi | hi
    · exact ⟨(u, 1), rfl, gauge_liftedDisk_le_one.mpr (upper_lift_mem_liftedDisk hu.le hi)⟩
    · exact ⟨(u, -1), rfl, gauge_liftedDisk_le_one.mpr (lower_lift_mem_liftedDisk hu.le hi)⟩
  obtain ⟨x, hx, hnorm⟩ := hlift
  have hpre : liftedDiskProjection (‖z‖ • x) = z := by
    rw [map_smul, hx, smul_smul, mul_inv_cancel₀ hz₀.ne', one_smul]
  refine ⟨‖z‖ • x, hpre, le_antisymm ?_ ?_⟩
  swap
  · simpa only [hpre] using liftedDiskProjection_norm_le (‖z‖ • x)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z)]
  simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)

/-- The lifted-disk quotient has no minimum-norm section continuous at one,
even if the section and norm bound are required only near that point. -/
theorem liftedDiskProjection_not_continuousAt_minimumNorm_section_one
    (s : ℂ → LiftedDiskSpace) (hsec : ∀ᶠ z in 𝓝 (1 : ℂ),
      liftedDiskProjection (s z) = z ∧ ‖s z‖ ≤ ‖z‖) : ¬ ContinuousAt s 1 := by
  intro hs
  let p (t : ℝ) : ℂ := 1 + t • Complex.I
  have hp_re (t : ℝ) : (p t).re = 1 := by simp [p]
  have hp_im (t : ℝ) : (p t).im = t := by simp [p]
  have hp_ne (t : ℝ) : p t ≠ 0 := by
    intro h
    have h' := hp_re t
    rw [h, Complex.zero_re] at h'
    norm_num at h'
  let u (t : ℝ) := ‖p t‖⁻¹ • p t
  have hu : Continuous u := by
    have hpc : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    exact (hpc.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hp_ne t)).smul hpc
  have hun (t : ℝ) : ‖u t‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (hp_ne t))]
  have huim (t : ℝ) : (u t).im = ‖p t‖⁻¹ * t := by simp [u, hp_im]
  have hu₀ : u 0 = 1 := by simp [u, p]
  have htu : Tendsto u (𝓝 0) (𝓝 1) := hu₀ ▸ hu.continuousAt.tendsto
  have hmem : ∀ᶠ t in 𝓝 0, (u t, liftedDiskHeight (s (u t))) ∈ liftedDisk := by
    filter_upwards [htu.eventually hsec] with t ht
    have hm : liftCoordinates (s (u t)) ∈ liftedDisk :=
      gauge_liftedDisk_le_one.mp (ht.2.trans_eq (hun t))
    have he : liftCoordinates (s (u t)) = (u t, liftedDiskHeight (s (u t))) :=
      Prod.ext ht.1 rfl
    rwa [he] at hm
  let h (t : ℝ) := liftedDiskHeight (s (u t))
  have hs' : ContinuousAt s (u 0) := hu₀.symm ▸ hs
  have hc : ContinuousAt h 0 :=
    liftedDiskHeight.continuous.continuousAt.comp (hs'.comp hu.continuousAt)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = 1 := by
    filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds] with t ht hm
    have ht' : 0 < t := ht
    apply lift_height_of_im_pos (hun t) _ hm
    rw [huim]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hp_ne t))) ht'
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), h t = -1 := by
    filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds] with t ht hm
    have ht' : t < 0 := ht
    apply lift_height_of_im_neg (hun t) _ hm
    rw [huim]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hp_ne t))) ht'
  have h₁ : h 0 = 1 := tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi 0))
    (tendsto_const_nhds.congr' (hpos.mono fun _ ht ↦ ht.symm))
  have h₂ : h 0 = -1 := tendsto_nhds_unique (hc.continuousWithinAt (s := Iio 0))
    (tendsto_const_nhds.congr' (hneg.mono fun _ ht ↦ ht.symm))
  linarith

/-- Rescaling gives the same local obstruction at each nonzero real target. -/
theorem liftedDiskProjection_not_continuousAt_minimumNorm_section_ofReal
    {r : ℝ} (hr : r ≠ 0) (s : ℂ → LiftedDiskSpace)
    (hsec : ∀ᶠ z in 𝓝 (r : ℂ), liftedDiskProjection (s z) = z ∧ ‖s z‖ ≤ ‖z‖) :
    ¬ ContinuousAt s (r : ℂ) := by
  intro hs
  let f : ℂ → LiftedDiskSpace := fun z ↦ r⁻¹ • s (r • z)
  have h₁ : r • (1 : ℂ) = (r : ℂ) := by simp [Algebra.smul_def]
  have hcont : ContinuousAt (fun z : ℂ ↦ r • z) 1 := continuous_id.const_smul r |>.continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ r • z) (𝓝 1) (𝓝 (r : ℂ)) :=
    h₁ ▸ hcont.tendsto
  have hs' : ContinuousAt s (r • (1 : ℂ)) := h₁.symm ▸ hs
  have hsf : ContinuousAt f 1 := (hs'.comp hcont).const_smul r⁻¹
  refine liftedDiskProjection_not_continuousAt_minimumNorm_section_one f ?_ hsf
  filter_upwards [hlim.eventually hsec] with z hz
  change liftedDiskProjection (r⁻¹ • s (r • z)) = z ∧ ‖r⁻¹ • s (r • z)‖ ≤ ‖z‖
  refine ⟨by rw [map_smul, hz.1, smul_smul, inv_mul_cancel₀ hr, one_smul], ?_⟩
  calc
    ‖r⁻¹ • s (r • z)‖ = ‖r⁻¹‖ * ‖s (r • z)‖ := norm_smul _ _
    _ ≤ ‖r⁻¹‖ * ‖r • z‖ := mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _)
    _ = ‖z‖ := by rw [norm_smul r z, ← mul_assoc, norm_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr), one_mul]

private noncomputable def liftCoordinatesEquiv : LiftedDiskSpace ≃ₗ[ℝ] ℂ × ℝ :=
  LinearEquiv.ofBijective liftCoordinates ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩

private noncomputable def intoLiftedDisk : (ℂ × ℝ) →L[ℝ] LiftedDiskSpace :=
  liftCoordinatesEquiv.symm.toLinearMap.mkContinuous 8 fun x ↦ by
    have heq : (liftCoordinatesEquiv.symm x : ℂ × ℝ) = x :=
      liftCoordinatesEquiv.apply_symm_apply x
    change gauge liftedDisk (liftCoordinatesEquiv.symm x : ℂ × ℝ) ≤ 8 * ‖x‖
    rw [heq]
    have h := mul_gauge_le_norm (x := x) ball_subset_liftedDisk
    linarith

private theorem minimumNorm_lift_height {x : LiftedDiskSpace} {z : ℂ}
    (hx : liftedDiskProjection x = z) (hxnorm : ‖x‖ ≤ ‖z‖) :
    (0 < z.im → liftedDiskHeight x = ‖z‖) ∧
    (z.im < 0 → liftedDiskHeight x = -‖z‖) := by
  by_cases hz : z = 0
  · simp [hz]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let k : ℝ := ‖z‖⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  have hkr : k * ‖z‖ = 1 := inv_mul_cancel₀ hr.ne'
  have hnorm : ‖k • z‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hk.le, hkr]
  have hmem : (k • z, k * liftedDiskHeight x) ∈ liftedDisk := by
    have hs : ‖k • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hk.le, ← hkr]
      exact mul_le_mul_of_nonneg_left hxnorm hk.le
    have h := gauge_liftedDisk_le_one.mp hs
    have heq : liftCoordinates (k • x) = (k • z, k * liftedDiskHeight x) :=
      Prod.ext (by change liftedDiskProjection (k • x) = k • z; rw [map_smul, hx])
        (by change liftedDiskHeight (k • x) = k * liftedDiskHeight x; rw [map_smul]; rfl)
    exact heq ▸ h
  constructor
  · intro hi
    have h := lift_height_of_im_pos hnorm (by rw [Complex.smul_im]; exact mul_pos hk hi) hmem
    exact mul_left_cancel₀ hk.ne' (h.trans hkr.symm)
  · intro hi
    have h := lift_height_of_im_neg hnorm
      (by rw [Complex.smul_im]; exact mul_neg_of_pos_of_neg hk hi) hmem
    exact mul_left_cancel₀ hk.ne' (by rw [h, mul_neg, hkr])

/-- Every exact minimum-norm section of the lifted-disk projection has the
same continuity locus. Its values approach zero at zero. At a point off
the real axis the sign of the imaginary part gives the lift locally. -/
theorem liftedDiskProjection_continuousAt_minimumNorm_section_iff
    {s : ℂ → LiftedDiskSpace} (hs : Function.RightInverse s liftedDiskProjection)
    (hb : ∀ z, ‖s z‖ ≤ ‖z‖) (z : ℂ) :
    ContinuousAt s z ↔ z = 0 ∨ z.im ≠ 0 := by
  constructor
  · intro hc
    by_contra! h
    have heq : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h.2])
    have hr : z.re ≠ 0 := fun hr ↦ h.1 (by simpa [hr] using heq.symm)
    exact liftedDiskProjection_not_continuousAt_minimumNorm_section_ofReal hr s
      (Filter.Eventually.of_forall fun w ↦ ⟨hs w, hb w⟩) (heq.symm ▸ hc)
  · rintro (rfl | him)
    · have hzero : s 0 = 0 := norm_le_zero_iff.mp (by simpa using hb 0)
      change Tendsto s (𝓝 0) (𝓝 (s 0))
      rw [hzero, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hb (by simpa using
        (continuous_norm.continuousAt : ContinuousAt (fun w : ℂ ↦ ‖w‖) 0).tendsto)
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · have hevent : ∀ᶠ w in 𝓝 z, w.im < 0 :=
          (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg
        have heq : s =ᶠ[𝓝 z] fun w ↦ intoLiftedDisk (w, -‖w‖) :=
          hevent.mono fun w hw ↦ by
            apply liftCoordinatesEquiv.injective
            change liftCoordinates (s w) = liftCoordinatesEquiv (liftCoordinatesEquiv.symm _)
            rw [liftCoordinatesEquiv.apply_symm_apply]
            exact Prod.ext (hs w) ((minimumNorm_lift_height (hs w) (hb w)).2 hw)
        exact ((intoLiftedDisk.continuous.comp
          (continuous_id.prodMk continuous_norm.neg)).continuousAt).congr_of_eventuallyEq heq
      · have hevent : ∀ᶠ w in 𝓝 z, 0 < w.im :=
          (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos
        have heq : s =ᶠ[𝓝 z] fun w ↦ intoLiftedDisk (w, ‖w‖) :=
          hevent.mono fun w hw ↦ by
            apply liftCoordinatesEquiv.injective
            change liftCoordinates (s w) = liftCoordinatesEquiv (liftCoordinatesEquiv.symm _)
            rw [liftCoordinatesEquiv.apply_symm_apply]
            exact Prod.ext (hs w) ((minimumNorm_lift_height (hs w) (hb w)).1 hw)
        exact ((intoLiftedDisk.continuous.comp
          (continuous_id.prodMk continuous_norm)).continuousAt).congr_of_eventuallyEq heq

private theorem liftedDisk_norm_le_of_height (z : ℂ) (t : ℝ)
    (ht : |t| ≤ ‖z‖) (hp : 0 < z.im → t = ‖z‖) (hn : z.im < 0 → t = -‖z‖) :
    ‖intoLiftedDisk (z, t)‖ ≤ ‖z‖ := by
  by_cases hz : z = 0
  · have ht₀ : t = 0 := abs_nonpos_iff.mp (by simpa [hz] using ht)
    subst z
    subst t
    change ‖intoLiftedDisk 0‖ ≤ ‖(0 : ℂ)‖
    simp
  let k : ℝ := ‖z‖⁻¹
  have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hkr : k * ‖z‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have hzu : ‖k • z‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hk.le, hkr]
  have hm : (k • z, k * t) ∈ liftedDisk := by
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · rw [hn hneg, mul_neg, hkr]
      exact lower_lift_mem_liftedDisk hzu.le (by
        rw [Complex.smul_im]
        exact mul_nonpos_of_nonneg_of_nonpos hk.le hneg.le)
    · have hi : (k • z).im = 0 := by rw [Complex.smul_im, hzero, smul_zero]
      have hu := upper_lift_mem_liftedDisk hzu.le hi.ge
      have hl := lower_lift_mem_liftedDisk hzu.le hi.le
      have hb : |k * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos hk, ← hkr]
        exact mul_le_mul_of_nonneg_left ht hk.le
      let a : ℝ := (1 + k * t) / 2
      let b : ℝ := (1 - k * t) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp hb).1]
      have hb₀ : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp hb).2]
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have heq : a • (k • z, (1 : ℝ)) + b • (k • z, (-1 : ℝ)) = (k • z, k * t) := by
        refine Prod.ext ?_ ?_
        · change a • (k • z) + b • (k • z) = k • z
          rw [← add_smul, hab, one_smul]
        · change a * 1 + b * (-1) = k * t
          dsimp [a, b]
          ring
      exact heq ▸ convex_liftedDisk hu hl ha hb₀ hab
    · rw [hp hpos, hkr]
      exact upper_lift_mem_liftedDisk hzu.le (by
        rw [Complex.smul_im]
        exact mul_nonneg hk.le hpos.le)
  have heq : liftCoordinates (k • intoLiftedDisk (z, t)) = (k • z, k * t) := by
    rw [map_smul]
    change k • liftCoordinatesEquiv (liftCoordinatesEquiv.symm (z, t)) = _
    rw [liftCoordinatesEquiv.apply_symm_apply]
    rfl
  have hnorm : ‖k • intoLiftedDisk (z, t)‖ ≤ 1 := by
    apply gauge_liftedDisk_le_one.mpr
    change liftCoordinates (k • intoLiftedDisk (z, t)) ∈ liftedDisk
    rwa [heq]
  rw [norm_smul, Real.norm_of_nonneg hk.le, ← hkr] at hnorm
  exact le_of_mul_le_mul_left hnorm hk

section Relative

variable {X : Type*} [TopologicalSpace X]

open Classical in
private noncomputable def heightFloor (K : Set X) (r : X → ℝ) (x : X) : ℝ :=
  if x ∈ K then r x else -r x

omit [TopologicalSpace X] in
private theorem heightFloor_le {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) (K : Set X) (x : X) :
    heightFloor K r x ≤ r x := by
  classical
  by_cases h : x ∈ K
  · simp [heightFloor, h]
  · simp [heightFloor, h, neg_le_self (hr x)]

omit [TopologicalSpace X] in
private theorem neg_le_heightFloor {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) (K : Set X) (x : X) :
    -r x ≤ heightFloor K r x := by
  classical
  by_cases h : x ∈ K
  · simp [heightFloor, h, neg_le_self (hr x)]
  · simp [heightFloor, h]

private theorem upperSemicontinuous_heightFloor {K : Set X} (hK : IsClosed K) {r : X → ℝ}
    (hr : Continuous r) (hr₀ : ∀ x, 0 ≤ r x) : UpperSemicontinuous (heightFloor K r) := by
  classical
  intro x c hc
  by_cases hx : x ∈ K
  · have hc' : r x < c := by simpa [heightFloor, hx] using hc
    have hh : ∀ᶠ y in 𝓝 x, r y < c := (isOpen_lt hr continuous_const).mem_nhds hc'
    exact hh.mono fun y hy ↦ (heightFloor_le hr₀ K y).trans_lt hy
  · have hc' : -r x < c := by simpa [heightFloor, hx] using hc
    filter_upwards [hK.isOpen_compl.mem_nhds hx, (isOpen_lt hr.neg continuous_const).mem_nhds hc']
      with y hy hb
    simpa [heightFloor, (show y ∉ K from hy)] using hb

open Classical in
private noncomputable def prescribeHeight {A : Set X}
    (f : X → ℝ) (s : C(A, ℝ)) (x : X) : ℝ :=
  if hx : x ∈ A then s ⟨x, hx⟩ else f x

private theorem upperSemicontinuous_prescribeHeight {A : Set X} (hA : IsClosed A)
    {f : X → ℝ} (hf : UpperSemicontinuous f) (s : C(A, ℝ)) (hs : ∀ a : A, f a ≤ s a) :
    UpperSemicontinuous (prescribeHeight f s) := by
  classical
  intro x c hc
  by_cases hx : x ∈ A
  · have hsc : s ⟨x, hx⟩ < c := by simpa [prescribeHeight, hx] using hc
    have hfo := hf x c ((hs ⟨x, hx⟩).trans_lt hsc)
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (isOpen_lt s.continuous continuous_const
      (f := (s : A → ℝ)) (g := fun _ ↦ c))
    have hxU : x ∈ U := show (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' U from hUeq ▸ hsc
    filter_upwards [hU.mem_nhds hxU, hfo] with y hy hyf
    by_cases hya : y ∈ A
    · have hh : (⟨y, hya⟩ : A) ∈ {a | s a < c} := by rw [← hUeq]; exact hy
      simpa [prescribeHeight, hya] using hh
    · simpa [prescribeHeight, hya] using hyf
  · have hfc : f x < c := by simpa [prescribeHeight, hx] using hc
    filter_upwards [hA.isOpen_compl.mem_nhds hx, hf x c hfc] with y hy hyf
    simpa [prescribeHeight, (show y ∉ A from hy)] using hyf

/-- A continuous map into the quotient plane has a minimum-norm lift
extending a prescription on a closed set exactly when the two forced
height functions agree on their intersecting closures and with the
prescription. The criterion applies to an arbitrary normal domain. -/
theorem exists_minimumNorm_lift_extend_liftedDiskProjection_iff [NormalSpace X]
    (g : C(X, ℂ)) {A : Set X} (hA : IsClosed A) (s : C(A, LiftedDiskSpace))
    (hs : ∀ a : A, liftedDiskProjection (s a) = g a ∧ ‖s a‖ ≤ ‖g a‖) :
    let P := closure {x : X | 0 < (g x).im}
    let N := closure {x : X | (g x).im < 0}
    (∃ f : C(X, LiftedDiskSpace), f.restrict A = s ∧
      ∀ x, liftedDiskProjection (f x) = g x ∧ ‖f x‖ ≤ ‖g x‖) ↔
    (∀ x ∈ P ∩ N, g x = 0) ∧
      ∀ a : A, (a.val ∈ P → liftedDiskHeight (s a) = ‖g a‖) ∧
        (a.val ∈ N → liftedDiskHeight (s a) = -‖g a‖) := by
  classical
  intro P N
  let r (x : X) := ‖g x‖
  have hr : Continuous r := g.continuous.norm
  have hr₀ (x : X) : 0 ≤ r x := norm_nonneg _
  constructor
  · rintro ⟨f, hfs, hf⟩
    have hP (x) (hx : x ∈ P) : liftedDiskHeight (f x) = r x :=
      closure_minimal (fun y hy ↦ (minimumNorm_lift_height (hf y).1 (hf y).2).1 hy)
        (isClosed_eq (liftedDiskHeight.continuous.comp f.continuous) hr) hx
    have hN (x) (hx : x ∈ N) : liftedDiskHeight (f x) = -r x :=
      closure_minimal (fun y hy ↦ (minimumNorm_lift_height (hf y).1 (hf y).2).2 hy)
        (isClosed_eq (liftedDiskHeight.continuous.comp f.continuous) hr.neg) hx
    refine ⟨fun x hx ↦ norm_eq_zero.mp ?_, fun a ↦ ?_⟩
    · have he := (hP x hx.1).symm.trans (hN x hx.2)
      change r x = 0
      linarith
    · have he : f a = s a := DFunLike.congr_fun hfs a
      exact ⟨fun ha ↦ he ▸ hP a ha, fun ha ↦ he ▸ hN a ha⟩
  · rintro ⟨hPN, hsg⟩
    let v : C(A, ℝ) := ⟨liftedDiskHeight ∘ s, liftedDiskHeight.continuous.comp s.continuous⟩
    have hv (a : A) : |v a| ≤ r a :=
      (norm_snd_le (liftCoordinates (s a))).trans ((liftCoordinates_norm_le (s a)).trans (hs a).2)
    have hPlo (a : A) : heightFloor P r a ≤ v a := by
      by_cases ha : a.val ∈ P
      · rw [heightFloor, ite_eq_left ha]
        exact ((hsg a).1 ha).ge
      · rw [heightFloor, ite_eq_right ha]
        exact (abs_le.mp (hv a)).1
    have hNlo (a : A) : heightFloor N r a ≤ (-v) a := by
      by_cases ha : a.val ∈ N
      · have he : v a = -r a := (hsg a).2 ha
        simp [heightFloor, ha, he]
      · have hh := (abs_le.mp (hv a)).2
        simpa [heightFloor, ha] using neg_le_neg hh
    let lo := prescribeHeight (heightFloor P r) v
    let hi := prescribeHeight (heightFloor N r) (-v)
    have hlo : UpperSemicontinuous lo :=
      upperSemicontinuous_prescribeHeight hA (upperSemicontinuous_heightFloor isClosed_closure hr hr₀)
        v hPlo
    have hhi : UpperSemicontinuous hi :=
      upperSemicontinuous_prescribeHeight hA (upperSemicontinuous_heightFloor isClosed_closure hr hr₀)
        (-v) hNlo
    have hle : lo ≤ -hi := by
      intro x
      by_cases ha : x ∈ A
      · simp [lo, hi, prescribeHeight, ha]
      · simp only [lo, hi, prescribeHeight, dite_eq_right ha, Pi.neg_apply, heightFloor]
        by_cases hp : x ∈ P <;> by_cases hn : x ∈ N <;> simp [hp, hn]
        · simp [r, hPN x ⟨hp, hn⟩]
        · linarith [hr₀ x]
    obtain ⟨u, hlu, huh⟩ := exists_continuous_between_of_normalSpace lo (-hi) hlo hhi.neg hle
    let f : C(X, LiftedDiskSpace) :=
      ⟨fun x ↦ intoLiftedDisk (g x, u x),
        intoLiftedDisk.continuous.comp (g.continuous.prodMk u.continuous)⟩
    have hcoord (x : X) : liftCoordinates (f x) = (g x, u x) :=
      liftCoordinatesEquiv.apply_symm_apply _
    have hfix (a : A) : f a = s a := by
      have hul : v a ≤ u a := by simpa [lo, prescribeHeight, a.property] using hlu a
      have huu : u a ≤ v a := by simpa [hi, prescribeHeight, a.property] using huh a
      apply liftCoordinatesEquiv.injective
      change liftCoordinates (f a) = liftCoordinates (s a)
      rw [hcoord]
      exact Prod.ext (hs a).1.symm (le_antisymm huu hul)
    refine ⟨f, ContinuousMap.ext hfix, fun x ↦ ⟨congrArg Prod.fst (hcoord x), ?_⟩⟩
    by_cases hx : x ∈ A
    · rw [show f x = s ⟨x, hx⟩ from hfix ⟨x, hx⟩]
      exact (hs ⟨x, hx⟩).2
    · have hlow : heightFloor P r x ≤ u x := by
        simpa [lo, prescribeHeight, hx] using hlu x
      have hupp : u x ≤ -heightFloor N r x := by
        simpa [hi, prescribeHeight, hx] using huh x
      have hrad : |u x| ≤ r x := abs_le.mpr
        ⟨(neg_le_heightFloor hr₀ P x).trans hlow,
          hupp.trans (neg_le.mp (neg_le_heightFloor hr₀ N x))⟩
      change ‖intoLiftedDisk (g x, u x)‖ ≤ ‖g x‖
      refine liftedDisk_norm_le_of_height (g x) (u x) hrad ?_ ?_
      · intro hp
        exact le_antisymm (abs_le.mp hrad).2 (by simpa [heightFloor,
          (show x ∈ P from subset_closure hp)] using hlow)
      · intro hn
        exact le_antisymm (by simpa [heightFloor,
          (show x ∈ N from subset_closure hn)] using hupp) (abs_le.mp hrad).1

/-- Without prescribed values, only the intersection of the two
half-plane closures obstructs a continuous minimum-norm lift. -/
theorem exists_minimumNorm_lift_liftedDiskProjection_iff [NormalSpace X] (g : C(X, ℂ)) :
    (∃ f : C(X, LiftedDiskSpace),
      ∀ x, liftedDiskProjection (f x) = g x ∧ ‖f x‖ ≤ ‖g x‖) ↔
      ∀ x ∈ closure {x : X | 0 < (g x).im} ∩ closure {x : X | (g x).im < 0}, g x = 0 := by
  let s : C((∅ : Set X), LiftedDiskSpace) := 0
  have hs (a : (∅ : Set X)) : liftedDiskProjection (s a) = g a ∧ ‖s a‖ ≤ ‖g a‖ :=
    a.property.elim
  have h := exists_minimumNorm_lift_extend_liftedDiskProjection_iff g isClosed_empty s hs
  constructor
  · rintro ⟨f, hf⟩
    exact (h.mp ⟨f, ContinuousMap.ext fun a ↦ a.property.elim, hf⟩).1
  · intro hg
    obtain ⟨f, _, hf⟩ := h.mpr ⟨hg, fun a ↦ a.property.elim⟩
    exact ⟨f, hf⟩

end Relative

/-- A finite-dimensional Banach quotient can attain the best bound in
every fiber and still have no continuous right inverse attaining it.
For every positive slack it has a continuous homogeneous right inverse
with that slack in the norm bound. -/
theorem liftedDiskProjection_hasAlmostNormPreservingSection_noNormPreservingSection :
    Module.finrank ℝ LiftedDiskSpace = 3 ∧
    liftedDiskProjection '' closedBall 0 1 = closedBall 0 1 ∧
    (∀ x, ‖liftedDiskProjection x‖ ≤ ‖x‖) ∧
    (∀ z, ∃ x, liftedDiskProjection x = z ∧ ‖x‖ = ‖z‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ s : C(ℂ, LiftedDiskSpace),
      Function.RightInverse s liftedDiskProjection ∧
      (∀ (a : ℝ) (z : ℂ), s (a • z) = a • s z) ∧
      ∀ z, ‖s z‖ ≤ (1 + ε) * ‖z‖) ∧
    ¬ ∃ s : C(ℂ, LiftedDiskSpace), Function.RightInverse s liftedDiskProjection ∧
      ∀ z, ‖s z‖ ≤ ‖z‖ := by
  have hdim : Module.finrank ℝ LiftedDiskSpace = 3 := by
    let e := LinearEquiv.ofBijective liftCoordinates ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
    rw [e.finrank_eq, Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  have hball : liftedDiskProjection '' closedBall 0 1 = closedBall 0 1 := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((liftedDiskProjection_norm_le x).trans
        (mem_closedBall_zero_iff.mp hx))
    · intro hz
      obtain ⟨x, hx, hnorm⟩ := liftedDiskProjection_exists_norm_eq z
      exact ⟨x, mem_closedBall_zero_iff.mpr (hnorm.trans_le (mem_closedBall_zero_iff.mp hz)), hx⟩
  refine ⟨hdim, hball, liftedDiskProjection_norm_le, liftedDiskProjection_exists_norm_eq, ?_, ?_⟩
  swap
  · rintro ⟨s, hs, hb⟩
    exact liftedDiskProjection_not_continuousAt_minimumNorm_section_one s
      (Filter.Eventually.of_forall fun z ↦ ⟨hs z, hb z⟩) s.continuous.continuousAt
  intro ε hε
  have hT : Function.Surjective liftedDiskProjection := fun z ↦
    (liftedDiskProjection_exists_norm_eq z).imp fun _ h ↦ h.1
  refine exists_continuous_linearSurjection_rightInverse_of_bound liftedDiskProjection hT
    (k := 1) (C := 1 + ε) (by positivity) (by linarith) fun z ↦ ?_
  obtain ⟨x, hx, hnorm⟩ := liftedDiskProjection_exists_norm_eq z
  exact ⟨x, hx, by simp [hnorm]⟩

end UWCommons.MichaelSelections
