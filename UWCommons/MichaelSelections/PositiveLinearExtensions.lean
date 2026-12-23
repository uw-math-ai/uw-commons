module

public import UWCommons.MichaelSelections.SimultaneousPseudometricExtension
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import PaperLib.Topology.Metrizable.TychonoffCube

/-!
# Positive linear extensions of bounded continuous functions

Richard Arens, *Extensions of functions in fully normal spaces*, Pacific J. Math.
**2** (1952), 11–23, Theorems 5.1 and 5.2, p. 20,
<https://doi.org/10.2140/pjm.1952.2.11>.

Theorem 5.1 states that for a closed subset of a metrizable space, one
positive linear isometry extends all bounded continuous real functions
on that subset. Theorem 5.2 states that for a closed subset of a fully normal
space, each separable closed linear subspace of the bounded continuous
real functions admits a positive linear isometric extension. The norm
is the supremum norm throughout.

Arens's proof of Theorem 5.2 extends evaluation in the weak-star compact
unit ball of the dual of the given subspace. Here the vector-valued form
of Theorem 4.2 gives one extension that takes values in the closed convex
hull of each input's range. That range condition implies positivity for
real-valued functions. The proof works on normal spaces and the subspace
need not be closed.

The example after Theorem 6.1, p. 21, embeds the one-point compactification
of an uncountable discrete space in a cube. For this closed subset there
is no simultaneous positive linear extension of all bounded continuous
functions. In fact, in the cube indexed by the reals there is no bounded
linear extension. Each set where the extension of a singleton indicator
is greater than one half is nonempty and open. These open sets are
point-finite by the operator norm bound. The cube is separable, so it
has no uncountable point-finite family of nonempty open sets.
On this same closed subset no single continuous pseudometric makes every
bounded continuous real function uniformly continuous, as Arens observes
after Theorem 6.1. The compact-domain pseudometric criterion would make the
whole function space separable, giving a positive linear extension by
Theorem 5.2.
-/

public section

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

section RealFunctions

variable {X : Type*} [TopologicalSpace X] {A : Set X}

private theorem nonneg_of_mem_closedConvexHull_of_nonneg {s : Set ℝ}
    (hs : s ⊆ Ici 0) {r : ℝ} (hr : r ∈ closure (convexHull ℝ s)) : 0 ≤ r :=
  (closure_minimal (convexHull_min hs (convex_Ici 0)) isClosed_Ici) hr

/-- Arens's Theorem 5.1, p. 20. One positive linear isometry extends all bounded
continuous scalar functions on a closed subset of a metrizable domain. -/
theorem exists_positive_linearIsometry_bounded_extension_of_metrizableSpace [MetrizableSpace X]
    (hA : IsClosed A) :
    ∃ T : (A →ᵇ ℝ) →ₗᵢ[ℝ] (X →ᵇ ℝ),
      (∀ (f : A →ᵇ ℝ) (a : A), T f a = f a) ∧
      (∀ f, (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ T f x) ∧
      (A.Nonempty → ∀ f, range (T f) ⊆ convexHull ℝ (range f)) := by
  obtain ⟨T, hT, hTr⟩ := exists_linearIsometry_bounded_extension_convexHull (E := ℝ) hA
  refine ⟨T, hT, fun f hf x ↦ ?_, hTr⟩
  rcases A.eq_empty_or_nonempty with h | h
  · have hf₀ : f = 0 := BoundedContinuousFunction.ext fun a ↦ False.elim (by simpa [h] using a.property)
    simp [hf₀]
  · exact convexHull_min (range_subset_iff.mpr hf) (convex_Ici 0)
      (hTr h f (mem_range_self x))

/-- Arens's Theorem 5.2, p. 20. A separable linear subspace of bounded continuous
real functions on a closed subset of a normal space has a positive linear
isometric extension. Each output stays in the closed convex hull of its input's
range when the subset is nonempty. -/
theorem exists_positive_linearIsometry_bounded_extension_of_separable_submodule [NormalSpace X]
    (hA : IsClosed A) (S : Submodule ℝ (A →ᵇ ℝ)) [SeparableSpace S] :
    ∃ T : S →ₗᵢ[ℝ] (X →ᵇ ℝ),
      (∀ (f : S) (a : A), T f a = f.val a) ∧
      (∀ f : S, (∀ a, 0 ≤ f.val a) → ∀ x, 0 ≤ T f x) ∧
      (A.Nonempty → ∀ f : S, range (T f) ⊆ closure (convexHull ℝ (range f.val))) := by
  obtain ⟨T, hT, hRange⟩ := exists_linearIsometry_bounded_extension_of_separable_submodule
    hA S (Or.inr ⟨inferInstance, fun _ ↦ .of_separableSpace _⟩)
  refine ⟨T, hT, fun f hf x ↦ ?_, hRange⟩
  rcases A.eq_empty_or_nonempty with h | h
  · have hf₀ : f = 0 := Subtype.ext (BoundedContinuousFunction.ext fun a ↦
      False.elim (by simpa [h] using a.property))
    rw [hf₀, T.map_zero]
    exact le_rfl
  · exact nonneg_of_mem_closedConvexHull_of_nonneg (range_subset_iff.mpr hf)
      (hRange h f (mem_range_self x))

end RealFunctions

section Obstruction

variable {X : Type*} [TopologicalSpace X] [SeparableSpace X] {A : Set X}

/-- A subspace with uncountably many disjoint nonempty clopen sets admits no bounded
linear simultaneous extension of all its bounded continuous functions to a separable space. -/
theorem not_exists_bounded_linear_extension_of_uncountable_clopens
    {ι : Type*} [Uncountable ι] (C : ι → Set A)
    (hc : ∀ i, IsClopen (C i)) (hne : ∀ i, (C i).Nonempty)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    ¬ ∃ T : (A →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ), ∀ (f : A →ᵇ ℝ) (a : A), T f a = f a := by
  classical
  rintro ⟨T, hT⟩
  let f (i : ι) := BoundedContinuousFunction.indicator (C i) (hc i)
  let U (i : ι) := {x : X | 1 / 2 < T (f i) x}
  have hUo (i : ι) : IsOpen (U i) := isOpen_Ioi.preimage (T (f i)).continuous
  have hUn (i : ι) : (U i).Nonempty := by
    obtain ⟨a, ha⟩ := hne i
    refine ⟨a, ?_⟩
    change 1 / 2 < T (f i) a
    rw [hT]
    have hf : f i a = 1 := by simp [f, ha]
    rw [hf]
    norm_num
  have hnorm (s : Finset ι) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro a
    rw [sum_apply]
    have hf (j : ι) : f j a = if a ∈ C j then 1 else 0 := by simp [f, Set.indicator]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ by rw [hf]; split <;> norm_num)]
    by_cases ha : ∃ j ∈ s, a ∈ C j
    · obtain ⟨i, hi, hai⟩ := ha
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [hf, hai]
      · intro j _ hji
        have hj : a ∉ C j := fun haj ↦ Set.disjoint_left.mp (hd hji) haj hai
        simp [hf, hj]
    · push Not at ha
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [hf, ha j hj]]
      norm_num
  have hfin (x : X) : {i | x ∈ U i}.Finite := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖T‖)
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h n
    have hsum : (n : ℝ) / 2 ≤ ∑ i ∈ s, T (f i) x := by
      calc
        (n : ℝ) / 2 = ∑ _i ∈ s, (1 / 2 : ℝ) := by simp [hcard, div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun i hi ↦ (show 1 / 2 < T (f i) x from hs hi).le
    have hbound : (∑ i ∈ s, T (f i) x) ≤ ‖T‖ := by
      rw [← sum_apply, ← map_sum]
      calc
        T (∑ i ∈ s, f i) x ≤ ‖T (∑ i ∈ s, f i) x‖ := le_abs_self _
        _ ≤ ‖T (∑ i ∈ s, f i)‖ := (T _).norm_coe_le_norm x
        _ ≤ ‖T‖ * ‖∑ i ∈ s, f i‖ := T.le_opNorm _
        _ ≤ ‖T‖ := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hnorm s) (norm_nonneg T)
    linarith
  have hX : Nonempty X := (hUn (Classical.arbitrary ι)).to_subtype.map Subtype.val
  have hcover : (⋃ n : ℕ, {i | denseSeq X n ∈ U i}) = (univ : Set ι) := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_mem_open (hUo i) (hUn i)
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hcount : (univ : Set ι).Countable :=
    hcover ▸ countable_iUnion fun n ↦ (hfin (denseSeq X n)).countable
  exact not_countable (countable_univ_iff.mp hcount)

open scoped unitInterval in
private def arensCubeSubset : Set (ℝ → I) :=
  {p | (∀ i, p i = 0 ∨ p i = 1) ∧ ∀ i j : ℝ, i ≠ j → p i = 0 ∨ p j = 0}

open scoped unitInterval in
private theorem isClosed_arensCubeSubset : IsClosed arensCubeSubset := by
  change IsClosed ({p : ℝ → I | ∀ i, p i = 0 ∨ p i = 1} ∩
    {p : ℝ → I | ∀ i j : ℝ, i ≠ j → p i = 0 ∨ p j = 0})
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ : i ≠ j ↦
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)

open scoped unitInterval in
/-- The coordinate vertices and the origin form a closed subset of the unit cube.
For each coordinate, the corresponding vertex gives a nonempty clopen subset
disjoint from those for the other coordinates. -/
theorem exists_closedSubset_cube_disjoint_clopens :
    ∃ A : Set (ℝ → I), IsClosed A ∧ ∃ C : ℝ → Set A,
      (∀ i, IsClopen (C i)) ∧ (∀ i, (C i).Nonempty) ∧
      Pairwise fun i j ↦ Disjoint (C i) (C j) := by
  classical
  let A := arensCubeSubset
  let C (i : ℝ) : Set A := {a | a.val i = 1}
  have h01 : (0 : I) ≠ 1 := by
    intro h
    exact zero_ne_one (congrArg Subtype.val h)
  have hclopen (i : ℝ) : IsClopen (C i) := by
    have hc : Continuous fun a : A ↦ a.val i := (continuous_apply i).comp continuous_subtype_val
    have hcompl : (C i)ᶜ = {a : A | a.val i = 0} := by
      ext a
      change a.val i ≠ 1 ↔ a.val i = 0
      rcases a.property.1 i with h | h <;> simp [h, h01, Ne.symm h01]
    exact ⟨isClosed_eq hc continuous_const, isClosed_compl_iff.mp
      (hcompl ▸ (isClosed_eq hc continuous_const))⟩
  have hne (i : ℝ) : (C i).Nonempty := by
    let p (j : ℝ) : I := if j = i then 1 else 0
    have hp : p ∈ A := by
      refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · by_cases h : j = i <;> simp [p, h]
      · by_cases h : j = i
        · exact Or.inr (ite_eq_right (fun hk ↦ hjk (h.trans hk.symm)))
        · exact Or.inl (ite_eq_right h)
    exact ⟨⟨p, hp⟩, ite_eq_left rfl⟩
  refine ⟨A, isClosed_arensCubeSubset, C, hclopen, hne, fun i j hij ↦ disjoint_left.mpr fun a hi hj ↦ ?_⟩
  rcases a.property.2 i j hij with h | h
  · exact h01 (h.symm.trans hi)
  · exact h01 (h.symm.trans hj)

open scoped unitInterval in
/-- Arens, p. 21, following Theorem 6.1. The compact unit cube indexed by the reals
has a closed subset for which there is no bounded linear simultaneous extension. -/
theorem exists_closedSubset_cube_no_bounded_linear_extension :
    ∃ A : Set (ℝ → I), IsClosed A ∧
      ¬ ∃ T : (A →ᵇ ℝ) →L[ℝ] ((ℝ → I) →ᵇ ℝ), ∀ (f : A →ᵇ ℝ) (a : A), T f a = f a := by
  let : SeparableSpace (ℝ → I) :=
    separableSpace_pi_unitInterval_of_le_continuum Cardinal.mk_real.le
  obtain ⟨A, hA, C, hclopen, hne, hdisj⟩ := exists_closedSubset_cube_disjoint_clopens
  exact ⟨A, hA, not_exists_bounded_linear_extension_of_uncountable_clopens C hclopen hne hdisj⟩

open scoped unitInterval in
/-- Arens, p. 21, following Theorem 6.1. On a closed subset of the compact
real-indexed unit cube there is no single continuous pseudometric for which
all bounded continuous real functions are uniformly continuous. -/
theorem exists_closedSubset_cube_no_common_continuousPseudometric :
    ∃ A : Set (ℝ → I), IsClosed A ∧
      ¬ ∃ d : PaperLib.TopologicalSpace.ContinuousPseudometric A,
        ∀ (f : A →ᵇ ℝ) ε, 0 < ε → ∃ δ > 0, ∀ a b : A, d a b < δ → dist (f a) (f b) < ε := by
  obtain ⟨A, hA, hNo⟩ := exists_closedSubset_cube_no_bounded_linear_extension
  refine ⟨A, hA, ?_⟩
  rintro ⟨d, hd⟩
  let S : Submodule ℝ (A →ᵇ ℝ) := ⊤
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have : SeparableSpace S :=
    (separableSpace_iff_exists_common_continuousPseudometric_of_compactSpace S).mpr
      ⟨d, fun f ↦ hd f.val⟩
  obtain ⟨T, hT, _, _⟩ := exists_positive_linearIsometry_bounded_extension_of_separable_submodule hA S
  let e : S ≃L[ℝ] (A →ᵇ ℝ) := Submodule.topContEquiv
  exact hNo ⟨T.toContinuousLinearMap.comp e.symm.toContinuousLinearMap, fun f a ↦ hT (e.symm f) a⟩

end Obstruction

end UWCommons.MichaelSelections
