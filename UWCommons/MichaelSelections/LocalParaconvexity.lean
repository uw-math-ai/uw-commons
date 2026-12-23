module

public import UWCommons.MichaelSelections.ParaconvexPolygons
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Topology.Metrizable.HilbertCube

import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Pointwise paraconvexity and failure of continuous selection

Michael's *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376,
Theorem 2.1, assumes a uniform constant strictly below one. Example 1.1,
p. 373, gives the letter V and notes that its optimal constant approaches
one as the angle narrows. <https://doi.org/10.7146/math.scand.a-10583>

There is a lower hemicontinuous family of nonempty compact subsets of the
Euclidean plane over the one-point compactification of a countable
disjoint union of unit intervals, with every fiber paraconvex for some
constant below one, and with no continuous selection even on a neighborhood
of the point at infinity. At the two endpoints of each interval, prescribe
the opposite tips of a narrowing V. In the interior of the interval use the
whole V. At infinity both tips converge to the same nonzero point. A
continuous selection on the interval must pass through the vertex at zero,
which prevents continuity at infinity.

On the disjoint union itself the same fibers satisfy the local uniform
hypothesis, with continuous selections extending any closed prescription.
The optimal constants on the interior of the intervals tend to one.
The failure of local selection also occurs on the Hilbert cube. Embed the
compactification as a closed subset of the cube and put the whole closed
unit disk in each fiber off that subset. The construction of Example 1.3*
and Proposition 2.3 of *Continuous Selections. I* applies to this closed-set
replacement. <https://doi.org/10.2307/1969615>
-/

public section

open Set Filter Topology TopologicalSpace unitInterval Complex
open scoped OnePoint

namespace UWCommons.MichaelSelections

private noncomputable def armTip (positive : Bool) (a : ℝ) : ℂ :=
  ⟨a, if positive then Real.sqrt (1 - a ^ 2) else -Real.sqrt (1 - a ^ 2)⟩

private theorem armTip_mem_letterV (positive : Bool) (a : ℝ) : armTip positive a ∈ letterV a := by
  rw [letterV_eq_union_segments]
  cases positive
  · exact Or.inr (right_mem_segment ℝ (0 : ℂ) (armTip false a))
  · exact Or.inl (right_mem_segment ℝ (0 : ℂ) (armTip true a))

private theorem armTip_im_ne_zero (positive : Bool) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (armTip positive a).im ≠ 0 := by
  have hs : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos_of_pos (by nlinarith)
  cases positive <;> simp [armTip, hs.ne']

private theorem eq_zero_of_mem_letterV_of_im_eq_zero {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : z ∈ letterV a) (hzim : z.im = 0) : z = 0 := by
  have hseg (b : Bool) (hz : z ∈ segment ℝ 0 (armTip b a)) : z = 0 := by
    rw [segment_eq_image'] at hz
    obtain ⟨t, _, ht⟩ := hz
    have ht' : t • armTip b a = z := by simpa using ht
    have hprod : t * (armTip b a).im = 0 := by
      change t • (armTip b a).im = 0
      rw [← Complex.smul_im, ht', hzim]
    have ht0 := (mul_eq_zero.mp hprod).resolve_right (armTip_im_ne_zero b ha ha1)
    rw [ht0, zero_smul] at ht'
    exact ht'.symm
  rw [letterV_eq_union_segments, mem_union] at hz
  rcases hz with hz | hz
  · exact hseg true hz
  · exact hseg false hz

private noncomputable def veeFiber (a : ℝ) (t : I) : Set ℂ :=
  if t = 0 then {armTip true a} else if t = 1 then {armTip false a} else letterV a

private theorem veeFiber_subset (a : ℝ) (t : I) : veeFiber a t ⊆ letterV a := by
  unfold veeFiber
  split_ifs with h₀ h₁
  · exact singleton_subset_iff.mpr (armTip_mem_letterV true a)
  · exact singleton_subset_iff.mpr (armTip_mem_letterV false a)
  · exact Subset.rfl

private theorem letterV_subset_unitDisk {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    letterV a ⊆ Metric.closedBall (0 : ℂ) 1 := by
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith
  have htip (b : Bool) : armTip b a ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖armTip b a‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      cases b <;> simp only [armTip, Bool.false_eq_true, ite_false, ite_true] <;>
        nlinarith only [Real.sq_sqrt hs]
    nlinarith [norm_nonneg (armTip b a)]
  have hseg (b : Bool) : segment ℝ (0 : ℂ) (armTip b a) ⊆ Metric.closedBall 0 1 :=
    (convex_closedBall (0 : ℂ) 1).segment_subset (Metric.mem_closedBall_self zero_le_one) (htip b)
  rw [letterV_eq_union_segments, union_subset_iff]
  exact ⟨hseg true, hseg false⟩

private theorem lowerHemicontinuous_veeFiber (a : ℝ) : LowerHemicontinuous (veeFiber a) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U _
  rw [isOpen_iff_mem_nhds]
  intro t ht
  change (veeFiber a t ∩ U).Nonempty at ht
  by_cases h₀ : t = 0
  · have htip : armTip true a ∈ U := by simpa [veeFiber, h₀] using ht
    filter_upwards [isOpen_compl_singleton.mem_nhds (show t ≠ 1 by simp [h₀])] with s hs
    have htipS : armTip true a ∈ veeFiber a s := by
      by_cases hs₀ : s = 0
      · simp [veeFiber, hs₀]
      · simpa [veeFiber, hs₀, show s ≠ 1 from hs] using armTip_mem_letterV true a
    exact ⟨armTip true a, htipS, htip⟩
  by_cases h₁ : t = 1
  · have htip : armTip false a ∈ U := by simpa [veeFiber, h₀, h₁] using ht
    filter_upwards [isOpen_compl_singleton.mem_nhds h₀] with s hs
    have htipS : armTip false a ∈ veeFiber a s := by
      by_cases hs₁ : s = 1
      · simp [veeFiber, hs₁]
      · simpa [veeFiber, show s ≠ 0 from hs, hs₁] using armTip_mem_letterV false a
    exact ⟨armTip false a, htipS, htip⟩
  · filter_upwards [isOpen_compl_singleton.mem_nhds h₀, isOpen_compl_singleton.mem_nhds h₁]
      with s hs₀ hs₁
    simpa only [veeFiber, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right (show s ≠ 0 from hs₀),
      ite_eq_right (show s ≠ 1 from hs₁)] using ht

private noncomputable def narrowingBound (n : ℕ) : ℝ := 1 - 1 / (n + 2 : ℝ)

private theorem narrowingBound_pos (n : ℕ) : 0 < narrowingBound n := by
  have h : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact sub_pos.mpr (div_lt_one (zero_lt_one.trans h) |>.mpr h)

private theorem narrowingBound_lt_one (n : ℕ) : narrowingBound n < 1 := by
  exact sub_lt_self _ (by positivity)

private theorem tendsto_narrowingBound : Tendsto narrowingBound atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr ?_
    intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have h : Tendsto (fun n : ℕ ↦ 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hinv
  rwa [sub_zero] at h

private theorem tendsto_narrowingTip (b : Bool) :
    Tendsto (fun n ↦ armTip b (narrowingBound n)) atTop (𝓝 1) := by
  have harm : Continuous (armTip b) := by
    have him : Continuous (fun a : ℝ ↦ if b then Real.sqrt (1 - a ^ 2) else -Real.sqrt (1 - a ^ 2)) := by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk him)
  have hone : armTip b 1 = 1 := by
    apply Complex.ext <;> simp [armTip]
  rw [← hone]
  exact harm.continuousAt.tendsto.comp tendsto_narrowingBound

private noncomputable def narrowingV (x : OnePoint (ℕ × I)) : Set ℂ :=
  x.elim {1} (fun p ↦ veeFiber (narrowingBound p.1) p.2)

private theorem narrowingV_subset_unitDisk (x : OnePoint (ℕ × I)) :
    narrowingV x ⊆ Metric.closedBall (0 : ℂ) 1 := by
  induction x using OnePoint.rec with
  | infty => exact singleton_subset_iff.mpr (by simp [Metric.mem_closedBall])
  | coe p =>
    exact (veeFiber_subset _ _).trans
      (letterV_subset_unitDisk (narrowingBound_pos p.1) (narrowingBound_lt_one p.1))

private theorem lowerHemicontinuous_narrowingV : LowerHemicontinuous narrowingV := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  let W := {x | (narrowingV x ∩ U).Nonempty}
  have hpre : IsOpen (((↑) : ℕ × I → OnePoint (ℕ × I)) ⁻¹' W) := by
    rw [isOpen_prod_iff]
    intro n t ht
    let V := {s | (veeFiber (narrowingBound n) s ∩ U).Nonempty}
    refine ⟨{n}, V, isOpen_discrete _, ?_, rfl, ht, ?_⟩
    · exact lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (lowerHemicontinuous_veeFiber _) U hU
    · rintro ⟨m, s⟩ ⟨hm, hs⟩
      have hmn : m = n := hm
      subst m
      exact hs
  change IsOpen W
  by_cases hinfty : (∞ : OnePoint (ℕ × I)) ∈ W
  · have hU₁ : (1 : ℂ) ∈ U := by simpa [W, narrowingV] using hinfty
    have htip₁ := (tendsto_narrowingTip true).eventually (hU.mem_nhds hU₁)
    have htip₂ := (tendsto_narrowingTip false).eventually (hU.mem_nhds hU₁)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htip₁.and htip₂)
    rw [OnePoint.isOpen_iff_of_mem hinfty]
    refine ⟨hpre.isClosed_compl, ((finite_lt_nat N).isCompact.prod isCompact_univ).of_isClosed_subset
      hpre.isClosed_compl ?_⟩
    intro p hp
    refine ⟨?_, mem_univ _⟩
    change p.1 < N
    apply lt_of_not_ge
    intro hn
    apply hp
    have h₁ := (hN p.1 hn).1
    have h₂ := (hN p.1 hn).2
    change (veeFiber (narrowingBound p.1) p.2 ∩ U).Nonempty
    by_cases hp₀ : p.2 = 0
    · simpa [veeFiber, hp₀] using h₁
    by_cases hp₁ : p.2 = 1
    · simpa [veeFiber, hp₀, hp₁] using h₂
    · rw [veeFiber, ite_eq_right hp₀, ite_eq_right hp₁]
      exact ⟨_, armTip_mem_letterV true _, h₁⟩
  · exact (OnePoint.isOpen_iff_of_notMem hinfty).mpr hpre

private theorem narrowingV_compact_and_paraconvex (x : OnePoint (ℕ × I)) :
    (narrowingV x).Nonempty ∧ IsCompact (narrowingV x) ∧
      ∃ a ∈ Ico (0 : ℝ) 1, IsParaconvex a (narrowingV x) := by
  have hs (z : ℂ) : ({z} : Set ℂ).Nonempty ∧ IsCompact ({z} : Set ℂ) ∧
      ∃ a ∈ Ico (0 : ℝ) 1, IsParaconvex a ({z} : Set ℂ) :=
    ⟨singleton_nonempty _, isCompact_singleton, 0, ⟨le_rfl, zero_lt_one⟩,
      isParaconvex_of_convex (convex_singleton _) le_rfl⟩
  induction x using OnePoint.rec with
  | infty => exact hs 1
  | coe p =>
    change (veeFiber (narrowingBound p.1) p.2).Nonempty ∧
      IsCompact (veeFiber (narrowingBound p.1) p.2) ∧ _
    simp only [narrowingV, OnePoint.elim_some]
    unfold veeFiber
    split_ifs
    · exact hs _
    · exact hs _
    · exact ⟨⟨_, armTip_mem_letterV true _⟩, isCompact_letterV _,
        exists_isParaconvex_letterV (narrowingBound_pos _) (narrowingBound_lt_one _)⟩

private theorem exists_zero_of_narrowingV_selection (n : ℕ) {f : I → ℂ}
    (hf : Continuous f) (hs : ∀ t, f t ∈ veeFiber (narrowingBound n) t) : ∃ t, f t = 0 := by
  have h₀ : f 0 = armTip true (narrowingBound n) := by simpa [veeFiber] using hs 0
  have h₁ : f 1 = armTip false (narrowingBound n) := by simpa [veeFiber] using hs 1
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) (0 : I) (continuous_im.comp hf)
    (show (0 : ℝ) ∈ Icc (f 1).im (f 0).im by
      rw [h₀, h₁]
      simp [armTip, Real.sqrt_nonneg])
  exact ⟨t, eq_zero_of_mem_letterV_of_im_eq_zero (narrowingBound_pos n) (narrowingBound_lt_one n)
    (veeFiber_subset _ _ (hs t)) ht⟩

private theorem no_neighborhood_selection_narrowingV (V : Set (OnePoint (ℕ × I)))
    (hV : V ∈ 𝓝 (∞ : OnePoint (ℕ × I))) :
    ¬ ∃ f : C(V, ℂ), ∀ x : V, f x ∈ narrowingV x.val := by
  intro hselect
  obtain ⟨f, hf⟩ := hselect
  have hinfty : (∞ : OnePoint (ℕ × I)) ∈ V := mem_of_mem_nhds hV
  have hfinfty : f ⟨∞, hinfty⟩ = 1 := hf ⟨∞, hinfty⟩
  let W : Set V := f ⁻¹' Metric.ball (1 : ℂ) 1
  have hW : W ∈ 𝓝 (⟨∞, hinfty⟩ : V) :=
    (Metric.isOpen_ball.preimage f.continuous).mem_nhds (by simp [hfinfty])
  have himage : Subtype.val '' W ∈ 𝓝 (∞ : OnePoint (ℕ × I)) := by
    rw [← nhdsWithin_eq_nhds.mpr hV]
    exact mem_nhds_subtype_iff_nhdsWithin.mp hW
  obtain ⟨U, hUW, hU, hinftyU⟩ := mem_nhds_iff.mp himage
  have hK := ((OnePoint.isOpen_iff_of_mem hinftyU).mp hU).2
  have hfinite := isCompact_iff_finite.mp (hK.image continuous_fst)
  obtain ⟨n, hn⟩ := hfinite.bddAbove
  have hnU (t : I) : ((n + 1, t) : OnePoint (ℕ × I)) ∈ U := by
    by_contra hnot
    exact Nat.not_succ_le_self n (hn ⟨(n + 1, t), hnot, rfl⟩)
  have hnV (t : I) : ((n + 1, t) : OnePoint (ℕ × I)) ∈ V := by
    obtain ⟨x, _, hx⟩ := hUW (hnU t)
    exact hx ▸ x.property
  let k (t : I) : V := ⟨((n + 1, t) : OnePoint (ℕ × I)), hnV t⟩
  have hk : Continuous k :=
    (OnePoint.continuous_coe.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  obtain ⟨t, ht⟩ := exists_zero_of_narrowingV_selection (n + 1) (f.continuous.comp hk)
    (fun s ↦ hf (k s))
  obtain ⟨x, hx, hxk⟩ := hUW (hnU t)
  have heq : x = k t := Subtype.ext hxk
  have hball : f (k t) ∈ Metric.ball (1 : ℂ) 1 := heq ▸ hx
  change f (k t) = 0 at ht
  simp [ht] at hball

/-- In Michael's Theorem 2.1, even compact fibers with individually valid
paraconvexity constants below one can fail to admit a local selection at a
point. The domain of this example is compact Hausdorff and metrizable. -/
theorem exists_pointwiseParaconvex_no_neighborhood_selection :
    ∃ F : OnePoint (ℕ × I) → Set ℂ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ ∃ a ∈ Ico (0 : ℝ) 1, IsParaconvex a (F x)) ∧
      ∀ V : Set (OnePoint (ℕ × I)), V ∈ 𝓝 (∞ : OnePoint (ℕ × I)) →
        ¬ ∃ f : C(V, ℂ), ∀ x : V, f x ∈ F x.val :=
  ⟨narrowingV, lowerHemicontinuous_narrowingV, narrowingV_compact_and_paraconvex,
    no_neighborhood_selection_narrowingV⟩

/-- On the disjoint union of intervals, the narrowing V fibers admit
relative selection with only local bounds. There is no uniform bound
below one for the family. -/
theorem exists_locallyParaconvex_selection_extensions_without_uniform_bound :
    ∃ F : ℕ × I → Set ℂ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x)) ∧
      (∀ x, ∃ a < 1, ∀ᶠ y in 𝓝 x, IsParaconvex a (F y)) ∧
      (∀ a < 1, ∃ x, ¬ IsParaconvex a (F x)) ∧
      ∀ (A : Set (ℕ × I)), IsClosed A → ∀ g : C(A, ℂ), (∀ x : A, g x ∈ F x.val) →
        ∃ f : C(ℕ × I, ℂ), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let F (p : ℕ × I) := narrowingV p
  have hF : LowerHemicontinuous F := lowerHemicontinuous_narrowingV.comp OnePoint.continuous_coe
  have hcompact (x : ℕ × I) : (F x).Nonempty ∧ IsCompact (F x) :=
    ⟨(narrowingV_compact_and_paraconvex x).1, (narrowingV_compact_and_paraconvex x).2.1⟩
  have hlocal (x : ℕ × I) : ∃ a < 1, ∀ᶠ y in 𝓝 x, IsParaconvex a (F y) := by
    refine ⟨narrowingBound x.1, narrowingBound_lt_one _, ?_⟩
    have hN : {y : ℕ × I | y.1 = x.1} ∈ 𝓝 x :=
      ((isOpen_discrete ({x.1} : Set ℕ)).preimage continuous_fst).mem_nhds rfl
    filter_upwards [hN] with y hy
    change y.1 = x.1 at hy
    change IsParaconvex (narrowingBound x.1) (veeFiber (narrowingBound y.1) y.2)
    rw [hy]
    unfold veeFiber
    split_ifs
    · exact isParaconvex_of_convex (convex_singleton _) (narrowingBound_pos _).le
    · exact isParaconvex_of_convex (convex_singleton _) (narrowingBound_pos _).le
    · exact isParaconvex_letterV (narrowingBound_pos _) (narrowingBound_lt_one _)
  refine ⟨F, hF, hcompact, hlocal, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn⟩ := ((tendsto_order.mp tendsto_narrowingBound).1 _ ha).exists
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hm0 : mid ≠ 0 := by intro h; have h' := congrArg Subtype.val h; norm_num [mid] at h'
    have hm1 : mid ≠ 1 := by intro h; have h' := congrArg Subtype.val h; norm_num [mid] at h'
    refine ⟨(n, mid), fun hp ↦ hn.not_ge ?_⟩
    change IsParaconvex a (veeFiber (narrowingBound n) mid) at hp
    rw [veeFiber, ite_eq_right hm0, ite_eq_right hm1] at hp
    exact le_of_isParaconvex_letterV (narrowingBound_pos _) (narrowingBound_lt_one _) hp
  · intro A hA g hg
    exact exists_selection_extend_of_locallyParaconvex hF (fun x ↦ (hcompact x).1)
      (fun x ↦ (hcompact x).2.isClosed) hlocal hA hg

/-- The closed-set construction of Example 1.3* transfers the obstruction
to the Hilbert cube, a connected compact metrizable domain. All fibers lie
in the closed unit disk and all are individually paraconvex. -/
theorem exists_pointwiseParaconvex_no_neighborhood_selection_hilbertCube :
    ∃ (F : HilbertCube → Set ℂ) (p : HilbertCube), LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ F x ⊆ Metric.closedBall (0 : ℂ) 1 ∧
        ∃ a ∈ Ico (0 : ℝ) 1, IsParaconvex a (F x)) ∧
      ∀ V : Set HilbertCube, V ∈ 𝓝 p → ¬ ∃ f : C(V, ℂ), ∀ x : V, f x ∈ F x.val := by
  classical
  let X := OnePoint (ℕ × I)
  obtain ⟨e, he⟩ := exists_isEmbedding_hilbertCube X
  let A := range e
  have hA : IsClosed A := (isCompact_range he.continuous).isClosed
  let j : X ≃ₜ A := he.toHomeomorph
  let D := Metric.closedBall (0 : ℂ) 1
  let F (x : HilbertCube) := if h : x ∈ A then narrowingV (j.symm ⟨x, h⟩) else D
  have hF : LowerHemicontinuous F := lowerHemicontinuous_replaceOn_closed
    LowerHemicontinuous.const hA (lowerHemicontinuous_narrowingV.comp j.symm.continuous)
    (fun x ↦ narrowingV_subset_unitDisk (j.symm x))
  refine ⟨F, e ∞, hF, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A
    · rw [show F x = narrowingV (j.symm ⟨x, hx⟩) from dite_eq_left hx]
      obtain ⟨hne, hc, ha⟩ := narrowingV_compact_and_paraconvex (j.symm ⟨x, hx⟩)
      exact ⟨hne, hc, narrowingV_subset_unitDisk _, ha⟩
    · rw [show F x = D from dite_eq_right hx]
      exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall _ _, Subset.rfl,
        0, ⟨le_rfl, zero_lt_one⟩, isParaconvex_of_convex (convex_closedBall _ _) le_rfl⟩
  · intro V hV h
    obtain ⟨f, hf⟩ := h
    have hpre : e ⁻¹' V ∈ 𝓝 (∞ : X) := he.continuous.continuousAt.preimage_mem_nhds hV
    let i (x : e ⁻¹' V) : V := ⟨e x.val, x.property⟩
    have hi : Continuous i := (he.continuous.comp continuous_subtype_val).subtype_mk _
    refine no_neighborhood_selection_narrowingV _ hpre ⟨f.comp ⟨i, hi⟩, fun x ↦ ?_⟩
    have hx := hf (i x)
    change f (i x) ∈ F (e x.val) at hx
    rw [show F (e x.val) = narrowingV x.val by
      rw [show F (e x.val) = narrowingV (j.symm ⟨e x.val, mem_range_self _⟩) from
        dite_eq_left (mem_range_self _), he.toHomeomorph_symm_apply]] at hx
    exact hx

end UWCommons.MichaelSelections
