module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A nonmetrizable compact convex range with no extension

Michael's *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Proposition 6.1, p. 801,
<https://doi.org/10.2140/pjm.1953.3.789>, states that in the product of
continuum many closed unit intervals there is a closed convex subset that is
the continuous image of no open subset of the product. Michael credits the
proof jointly to Victor L. Klee and credits a suggestion to I. E. Segal.
Corollary 6.2, p. 802, gives a compact Hausdorff convex subset of a locally
convex space that is an absolute extensor for metrizable spaces and fails to
be an absolute neighborhood retract for compact Hausdorff spaces.

The example uses the coordinate image of the closed unit ball of a real
Hilbert space. In the product topology, every finite group of squared
coordinates has sum at most one. The cube is separable because every finite
group of indices can be distinguished by finite binary prefixes. In the ball,
requiring a coordinate to exceed three quarters gives an uncountable family
of pairwise disjoint nonempty open sets.

Applying the closed-set prescription of Example 1.3* in *Continuous
Selections. I*, <https://doi.org/10.2307/1969615>, to the identity on the ball
gives a lower hemicontinuous correspondence with nonempty compact convex
values. A selection on any open neighborhood of the ball would give a
retraction. This tests the metrizability assumption in compact-range variants
of the selection theorem.
-/

public section

open Set Function Topology TopologicalSpace
open scoped Cardinal lp

namespace UWCommons.MichaelSelections

private noncomputable def binaryPrefix (n : ℕ) (s : Set ℕ) : Fin n → Bool := by
  classical
  exact fun k ↦ decide (k.val ∈ s)

private theorem exists_injective_prefix {ι : Type*} (e : ι ↪ Set ℕ) (s : Finset ι) :
    ∃ n : ℕ, Injective (fun i : s ↦ binaryPrefix n (e i.val)) := by
  classical
  have separates (p : s × s) : p.1 ≠ p.2 →
      ∃ k : ℕ, decide (k ∈ e p.1.val) ≠ decide (k ∈ e p.2.val) := by
    intro hp
    by_contra! h
    apply hp
    apply Subtype.ext
    apply e.injective
    ext k
    simpa only [decide_eq_decide] using h k
  let witness (p : s × s) : ℕ :=
    if h : p.1 ≠ p.2 then (separates p h).choose else 0
  refine ⟨Finset.univ.sup witness + 1, ?_⟩
  intro i j hij
  by_contra hne
  have hlt : witness (i, j) < Finset.univ.sup witness + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := witness) (Finset.mem_univ (i, j)))
  have hsame := congr_fun hij (⟨witness (i, j), hlt⟩ : Fin _)
  change decide (witness (i, j) ∈ e i.val) = decide (witness (i, j) ∈ e j.val) at hsame
  rw [show witness (i, j) = (separates (i, j) hne).choose from dite_eq_left hne] at hsame
  exact (separates (i, j) hne).choose_spec hsame

/-- Products of copies of a separable space remain separable when there are at
most continuum many factors. -/
theorem separableSpace_pi_const_of_mk_le_continuum {ι Y : Type*} [TopologicalSpace Y]
    [SeparableSpace Y] (hι : #ι ≤ 𝔠) : SeparableSpace (ι → Y) := by
  classical
  by_cases hy : Nonempty Y
  swap
  · let : IsEmpty Y := not_nonempty_iff.mp hy
    let : Subsingleton (ι → Y) := ⟨fun f g ↦ funext fun i ↦ isEmptyElim (f i)⟩
    infer_instance
  let := hy
  obtain ⟨e⟩ : Nonempty (ι ↪ Set ℕ) := by
    apply Cardinal.lift_mk_le'.mp
    simpa only [Cardinal.lift_uzero, Cardinal.mk_set_nat, Cardinal.lift_continuum] using hι
  let sample (w : Σ n : ℕ, (Fin n → Bool) → ℕ) : ι → Y :=
    fun i ↦ denseSeq Y (w.2 (binaryPrefix w.1 (e i)))
  refine SeparableSpace.of_denseRange sample ?_
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
  obtain ⟨s, V, hV, hVU⟩ := isOpen_pi_iff.mp hU x hxU
  obtain ⟨n, hn⟩ := exists_injective_prefix e s
  have hhit (i : s) : ∃ k : ℕ, denseSeq Y k ∈ V i := by
    have hd : Dense (range (denseSeq Y)) := denseRange_denseSeq Y
    obtain ⟨y, hy, hk⟩ := Dense.exists_mem_open hd
      (hV i i.property).1 ⟨x i, (hV i i.property).2⟩
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k, hk⟩
  choose k hk using hhit
  let code := Function.extend (fun i : s ↦ binaryPrefix n (e i.val)) k (fun _ ↦ 0)
  have hcode : code ∘ (fun i : s ↦ binaryPrefix n (e i.val)) = k :=
    Function.extend_comp hn k (fun _ ↦ 0)
  refine ⟨sample ⟨n, code⟩, hVU ?_, mem_range_self _⟩
  intro i hi
  change denseSeq Y (code (binaryPrefix n (e i))) ∈ V i
  rw [show code (binaryPrefix n (e i)) = k ⟨i, hi⟩ from congr_fun hcode ⟨i, hi⟩]
  exact hk ⟨i, hi⟩

/-- The real product cube in its natural coordinate representation. -/
def realCoordinateCube (ι : Type*) : Set (ι → ℝ) :=
  univ.pi fun _ ↦ Icc (-1) 1

/-- The coordinate representation of the real Hilbert closed unit ball. -/
def hilbertCoordinateBall (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ s : Finset ι, ∑ i ∈ s, (x i)^2 ≤ 1}

theorem hilbertCoordinateBall_eq_image_normBall (ι : Type*) :
    hilbertCoordinateBall ι = (fun f : ℓ²(ι, ℝ) ↦ (f : ι → ℝ)) '' Metric.closedBall 0 1 := by
  have hp : 0 < ENNReal.toReal 2 := by norm_num
  have norm_rpow (x : ℝ) : ‖x‖ ^ ENNReal.toReal 2 = x^2 := by
    rw [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  ext x
  constructor
  · intro hx
    let f : ℓ²(ι, ℝ) := ⟨x, memℓp_gen' (p := 2) (C := 1) (fun s ↦ by
      simpa only [norm_rpow] using hx s)⟩
    have hfnorm : ‖f‖ ≤ 1 :=
      lp.norm_le_of_forall_sum_le hp zero_le_one fun s ↦ by
        simpa only [norm_rpow, Real.one_rpow] using hx s
    exact ⟨f, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hfnorm), rfl⟩
  · rintro ⟨f, hf, rfl⟩ s
    have hfnorm : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    calc
      ∑ i ∈ s, (f i)^2 = ∑ i ∈ s, ‖f i‖ ^ ENNReal.toReal 2 := by simp only [norm_rpow]
      _ ≤ ‖f‖ ^ ENNReal.toReal 2 := lp.sum_rpow_le_norm_rpow hp f s
      _ ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg f) hfnorm hp.le

theorem isCompact_realCoordinateCube (ι : Type*) : IsCompact (realCoordinateCube ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem separableSpace_realCoordinateCube {ι : Type*} (hι : #ι ≤ 𝔠) :
    SeparableSpace (realCoordinateCube ι) := by
  let := separableSpace_pi_const_of_mk_le_continuum (Y := Icc (-1 : ℝ) 1) hι
  let e : (ι → Icc (-1 : ℝ) 1) → realCoordinateCube ι :=
    fun x ↦ ⟨fun i ↦ (x i).val, fun i _ ↦ (x i).property⟩
  have he : Continuous e :=
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  have hs : Surjective e := fun x ↦
    ⟨fun i ↦ ⟨x.val i, x.property i (mem_univ _)⟩, Subtype.ext rfl⟩
  exact hs.denseRange.separableSpace he

theorem isClosed_hilbertCoordinateBall (ι : Type*) : IsClosed (hilbertCoordinateBall ι) := by
  rw [hilbertCoordinateBall, ofPred_forall]
  exact isClosed_iInter fun s ↦
    isClosed_le (continuous_finsetSum s fun i _ ↦ (continuous_apply i).pow 2) continuous_const

theorem hilbertCoordinateBall_subset_cube (ι : Type*) :
    hilbertCoordinateBall ι ⊆ realCoordinateCube ι := by
  intro x hx i _
  have h : (x i)^2 ≤ 1 := by simpa using hx {i}
  exact ⟨by nlinarith, by nlinarith⟩

theorem convex_hilbertCoordinateBall (ι : Type*) : Convex ℝ (hilbertCoordinateBall ι) := by
  intro x hx y hy a b ha hb hab s
  calc
    ∑ i ∈ s, ((a • x + b • y) i)^2 ≤ ∑ i ∈ s, (a * (x i)^2 + b * (y i)^2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change (a * x i + b * y i)^2 ≤ a * (x i)^2 + b * (y i)^2
      exact (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).2
        (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    _ = a * (∑ i ∈ s, (x i)^2) + b * (∑ i ∈ s, (y i)^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 1 := by
      calc
        _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx s) ha) (mul_le_mul_of_nonneg_left (hy s) hb)
        _ = 1 := by simpa using hab

theorem isCompact_hilbertCoordinateBall (ι : Type*) : IsCompact (hilbertCoordinateBall ι) :=
  (isCompact_realCoordinateCube ι).of_isClosed_subset
    (isClosed_hilbertCoordinateBall ι) (hilbertCoordinateBall_subset_cube ι)

theorem hilbertCoordinateBall_nonempty (ι : Type*) : (hilbertCoordinateBall ι).Nonempty :=
  ⟨0, by intro s; simp⟩

/-- Each coordinate produces a different nonempty open slice disjoint from
all the other slices, which prevents separability for an uncountable index. -/
theorem not_separableSpace_hilbertCoordinateBall (ι : Type*) [Uncountable ι] :
    ¬ SeparableSpace (hilbertCoordinateBall ι) := by
  classical
  intro h
  let := h
  let U (i : ι) : Set (hilbertCoordinateBall ι) :=
    {x | (3 / 4 : ℝ) < x.val i}
  have ho (i : ι) : IsOpen (U i) :=
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hne (i : ι) : (U i).Nonempty := by
    let x : ι → ℝ := fun j ↦ if j = i then 1 else 0
    have hx : x ∈ hilbertCoordinateBall ι := by
      intro s
      simpa [x, Finset.sum_ite_eq'] using (show (if i ∈ s then (1 : ℝ) else 0) ≤ 1 by split <;> norm_num)
    exact ⟨⟨x, hx⟩, by change (3 / 4 : ℝ) < x i; norm_num [x]⟩
  have hd : Pairwise (Disjoint on U) := by
    intro i j hij
    change Disjoint (U i) (U j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    change (3 / 4 : ℝ) < x.val i at hxi
    change (3 / 4 : ℝ) < x.val j at hxj
    have hsum : (x.val i)^2 + (x.val j)^2 ≤ 1 := by
      simpa [hij] using x.property ({i, j} : Finset ι)
    nlinarith [sq_nonneg (x.val i - 3 / 4), sq_nonneg (x.val j - 3 / 4)]
  exact (not_countable_iff.mpr (inferInstance : Uncountable ι)) (hd.countable_of_isOpen_disjoint ho hne)

/-- No open part of the cube can map onto the coordinate ball when the
number of coordinates is uncountable and at most continuum. -/
theorem not_exists_open_surjection_hilbertCoordinateBall {ι : Type*} [Uncountable ι]
    (hι : #ι ≤ 𝔠) {U : Set (realCoordinateCube ι)} (hU : IsOpen U) :
    ¬ ∃ f : C(U, hilbertCoordinateBall ι), Surjective f := by
  rintro ⟨f, hf⟩
  let : SeparableSpace (realCoordinateCube ι) := separableSpace_realCoordinateCube hι
  let : SeparableSpace U := hU.isOpenEmbedding_subtypeVal.separableSpace
  exact not_separableSpace_hilbertCoordinateBall _ (hf.denseRange.separableSpace f.continuous)

/-- The closed coordinate ball included into the cube with the same indices. -/
def hilbertCoordinateBallInclusion (ι : Type*) :
    C(hilbertCoordinateBall ι, realCoordinateCube ι) :=
  ⟨fun x ↦ ⟨x.val, hilbertCoordinateBall_subset_cube ι x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

@[simp]
theorem hilbertCoordinateBallInclusion_val {ι : Type*} (x : hilbertCoordinateBall ι) :
    (hilbertCoordinateBallInclusion ι x).val = x.val := by
  unfold hilbertCoordinateBallInclusion
  rfl

theorem isClosedEmbedding_hilbertCoordinateBallInclusion (ι : Type*) :
    IsClosedEmbedding (hilbertCoordinateBallInclusion ι) := by
  let : CompactSpace (hilbertCoordinateBall ι) :=
    isCompact_iff_compactSpace.mp (isCompact_hilbertCoordinateBall ι)
  exact (hilbertCoordinateBallInclusion ι).continuous.isClosedEmbedding
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : realCoordinateCube ι ↦ x.val) h))

private theorem uncountable_set_nat : Uncountable (Set ℕ) :=
  Cardinal.aleph0_lt_mk_iff.mp (Cardinal.mk_set_nat ▸ Cardinal.aleph0_lt_continuum)

/-- Michael and Klee, Proposition 6.1, p. 801. The continuum cube has a
closed convex subset that is a continuous image of no open subset of the cube. -/
theorem exists_closedConvex_cube_not_open_image :
    ∃ K : Set (Set ℕ → ℝ), IsClosed K ∧ Convex ℝ K ∧
      K ⊆ realCoordinateCube (Set ℕ) ∧
      ∀ U : Set (realCoordinateCube (Set ℕ)), IsOpen U →
        ¬ ∃ f : C(U, K), Surjective f := by
  let := uncountable_set_nat
  exact ⟨hilbertCoordinateBall (Set ℕ), isClosed_hilbertCoordinateBall _,
    convex_hilbertCoordinateBall _, hilbertCoordinateBall_subset_cube _,
    fun _ ↦ not_exists_open_surjection_hilbertCoordinateBall (by rw [Cardinal.mk_set_nat])⟩

/-- Michael, Corollary 6.2, p. 802. A compact convex subset of the real
product space is an absolute extensor for metrizable spaces, but its closed
embedding in a compact Hausdorff cube admits no neighborhood retraction. -/
theorem exists_compactConvex_metric_extensor_no_neighborhoodRetract :
    ∃ K : Set (Set ℕ → ℝ), IsCompact K ∧ Convex ℝ K ∧ IsAbsoluteExtensorForMetrizable K ∧
      ∃ j : C(K, realCoordinateCube (Set ℕ)), IsClosedEmbedding j ∧
        ∀ (U : Set (realCoordinateCube (Set ℕ))) (_ : IsOpen U) (hU : range j ⊆ U),
          ¬ ∃ r : C(U, K), LeftInverse r (fun k ↦ (⟨j k, hU (mem_range_self k)⟩ : U)) := by
  let := uncountable_set_nat
  refine ⟨hilbertCoordinateBall (Set ℕ), isCompact_hilbertCoordinateBall _,
    convex_hilbertCoordinateBall _, isAbsoluteExtensorForMetrizable_of_convex
      (hilbertCoordinateBall_nonempty _) (convex_hilbertCoordinateBall _),
    hilbertCoordinateBallInclusion _, isClosedEmbedding_hilbertCoordinateBallInclusion _, ?_⟩
  intro U hU _
  rintro ⟨r, hr⟩
  exact not_exists_open_surjection_hilbertCoordinateBall (by rw [Cardinal.mk_set_nat])
    hU ⟨r, hr.surjective⟩

end UWCommons.MichaelSelections
