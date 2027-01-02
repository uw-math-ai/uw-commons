module

public import UWCommons.MichaelSelections.ContinuousSelectionsI
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Nat

/-!
# A closed convex correspondence requiring two lower-limit refinements

On the product of two convergent sequences with their limit points, there is a
correspondence into the real plane with nonempty compact convex fibers. The first
refinement by lower limits has nonempty fibers everywhere, but the second has
an empty fiber. In particular the correspondence has no continuous selection.

On row `n`, the finite columns have the same tilted segment from
`(0, 1 / (n + 1))` to `(1, 0)`. The final column has the horizontal unit segment.
Their intersection is the right endpoint. At the limit row all the fibers are
singletons at the origin, which is approximated by the original segments. After
the first refinement, the right endpoints in the final column prevent the origin
from surviving the second refinement. This illustrates the selection criterion
derived from Theorem 3.2″ of Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.
-/

public section

open Filter Set Topology
open scoped OnePoint

namespace UWCommons.MichaelSelections

private abbrev Plane := ℝ × ℝ
private abbrev SequenceSquare := OnePoint ℕ × OnePoint ℕ

private def rightEndpoint : Plane := (1, 0)

private def tiltedSegment (t : ℝ) : Set Plane := segment ℝ (0, t) rightEndpoint

private noncomputable def rowHeight : OnePoint ℕ → ℝ := fun n ↦ n.elim 0 fun n ↦ 1 / ((n : ℝ) + 1)

private theorem continuous_rowHeight : Continuous rowHeight := by
  rw [OnePoint.continuous_iff_from_discrete, Nat.cofinite_eq_atTop]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_nat_to_infty :
    Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) := by
  rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

private noncomputable def exampleFibers (p : SequenceSquare) : Set Plane :=
  p.1.elim {0} fun n ↦ p.2.elim (tiltedSegment 0) fun _ ↦ tiltedSegment (rowHeight n)

private theorem isCompact_tiltedSegment (t : ℝ) : IsCompact (tiltedSegment t) := by
  rw [tiltedSegment, segment_eq_image]
  exact isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const))

private theorem tiltedSegment_mem_snd {t : ℝ} {y : Plane} (hy : y ∈ tiltedSegment t) :
    y.2 = (1 - y.1) * t := by
  rw [tiltedSegment, segment_eq_image] at hy
  rcases hy with ⟨s, _, rfl⟩
  simp [rightEndpoint, smul_eq_mul]

private theorem exampleFibers_compact_convex (p : SequenceSquare) :
    IsCompact (exampleFibers p) ∧ Convex ℝ (exampleFibers p) := by
  rcases p with ⟨a, b⟩
  cases a using OnePoint.rec with
  | infty => exact ⟨isCompact_singleton, convex_singleton _⟩
  | coe n =>
    cases b using OnePoint.rec with
    | infty => exact ⟨isCompact_tiltedSegment _, convex_segment _ _⟩
    | coe m => exact ⟨isCompact_tiltedSegment _, convex_segment _ _⟩

private theorem endpoint_mem_finite_row (n : ℕ) (b : OnePoint ℕ) :
    rightEndpoint ∈ exampleFibers (n, b) := by
  cases b using OnePoint.rec with
  | infty => exact right_mem_segment ℝ _ _
  | coe m => exact right_mem_segment ℝ _ _

private theorem origin_mem_lowerLimit_limit_row (b : OnePoint ℕ) :
    0 ∈ fiberLowerLimit exampleFibers (∞, b) := by
  intro U hU h0
  have hheight := ((continuous_const.prodMk continuous_rowHeight :
    Continuous (fun a ↦ ((0 : ℝ), rowHeight a))).comp continuous_fst).continuousAt
      (x := (∞, b)) (hU.mem_nhds (show ((0 : ℝ), rowHeight ∞) ∈ U from h0))
  filter_upwards [hheight] with p hp
  rcases p with ⟨a, c⟩
  cases a using OnePoint.rec with
  | infty => exact ⟨0, mem_singleton _, h0⟩
  | coe n =>
    cases c using OnePoint.rec with
    | infty => exact ⟨0, left_mem_segment ℝ _ _, h0⟩
    | coe m => exact ⟨(0, rowHeight n), left_mem_segment ℝ _ _, hp⟩

private theorem endpoint_mem_lowerLimit_finite_row (n : ℕ) (b : OnePoint ℕ) :
    rightEndpoint ∈ fiberLowerLimit exampleFibers (n, b) := by
  have hrow : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    rw [← image_singleton]
    exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
  intro U _ hU
  filter_upwards [(hrow.preimage continuous_fst).mem_nhds
    (show (↑n, b) ∈ Prod.fst ⁻¹' {(n : OnePoint ℕ)} from mem_singleton _)] with p hp
  have heq : p.1 = (n : OnePoint ℕ) := mem_singleton_iff.mp hp
  exact ⟨rightEndpoint, (Prod.eta p ▸ (heq ▸ endpoint_mem_finite_row n p.2)), hU⟩

private theorem firstRefinement_nonempty (p : SequenceSquare) :
    (refineByFiberLowerLimit exampleFibers exampleFibers p).Nonempty := by
  rcases p with ⟨a, b⟩
  cases a using OnePoint.rec with
  | infty => exact ⟨0, mem_singleton _, origin_mem_lowerLimit_limit_row b⟩
  | coe n => exact ⟨rightEndpoint, endpoint_mem_finite_row n b,
      endpoint_mem_lowerLimit_finite_row n b⟩

private theorem firstRefinement_end_of_row (n : ℕ) :
    refineByFiberLowerLimit exampleFibers exampleFibers (n, ∞) ⊆ {rightEndpoint} := by
  intro y hy
  have hbound : fiberLowerLimit exampleFibers ((n : OnePoint ℕ), ∞) ⊆
      tiltedSegment (rowHeight n) := by
    exact fiberLowerLimit_subset_of_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_nat_to_infty)
      (isCompact_tiltedSegment _).isClosed (Eventually.of_forall fun _ ↦ Subset.rfl)
  have hy1 := tiltedSegment_mem_snd hy.1
  have hy2 := tiltedSegment_mem_snd (hbound hy.2)
  rw [mul_zero] at hy1
  have ht : rowHeight n ≠ 0 := by
    change 1 / ((n : ℝ) + 1) ≠ 0
    positivity
  have hyfst : y.1 = 1 := by
    rw [hy1, eq_comm, mul_eq_zero, or_iff_left ht, sub_eq_zero] at hy2
    exact hy2.symm
  exact mem_singleton_iff.mpr (Prod.ext hyfst hy1)

private theorem secondRefinement_empty :
    refineByFiberLowerLimit exampleFibers (refineByFiberLowerLimit exampleFibers exampleFibers)
      (∞, ∞) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hbound : fiberLowerLimit (refineByFiberLowerLimit exampleFibers exampleFibers)
      ((∞ : OnePoint ℕ), (∞ : OnePoint ℕ)) ⊆ {rightEndpoint} :=
    fiberLowerLimit_subset_of_tendsto (tendsto_nat_to_infty.prodMk_nhds tendsto_const_nhds)
      isClosed_singleton (Eventually.of_forall firstRefinement_end_of_row)
  have hy0 : y = 0 := mem_singleton_iff.mp hy.1
  have hy1 : y = rightEndpoint := mem_singleton_iff.mp (hbound hy.2)
  have h : (0 : ℝ) = 1 := congrArg Prod.fst (hy0.symm.trans hy1)
  exact zero_ne_one h

/-- Nonemptiness after one lower-limit refinement is insufficient for selection,
even for compact convex values in the plane over a compact metrizable domain. -/
theorem exists_compactConvex_firstRefinement_nonempty_no_selection :
    ∃ F : OnePoint ℕ × OnePoint ℕ → Set (ℝ × ℝ),
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x)) ∧
      (∀ x, (refineByFiberLowerLimit F F x).Nonempty) ∧
      (∃ x, refineByFiberLowerLimit F (refineByFiberLowerLimit F F) x = ∅) ∧
      ¬ ∃ f : C(OnePoint ℕ × OnePoint ℕ, ℝ × ℝ), ∀ x, f x ∈ F x := by
  have hsub : refineByFiberLowerLimit exampleFibers exampleFibers ≤ exampleFibers := inf_le_left
  refine ⟨exampleFibers, fun x ↦ ⟨(firstRefinement_nonempty x).mono (hsub x),
    exampleFibers_compact_convex x⟩, firstRefinement_nonempty, ⟨(∞, ∞), secondRefinement_empty⟩, ?_⟩
  rintro ⟨f, hf⟩
  let K := lowerHemicontinuousKernel exampleFibers
  have h₁ : K ≤ refineByFiberLowerLimit exampleFibers exampleFibers :=
    (lowerHemicontinuousKernel_eq_refinement exampleFibers).le.trans
      ((refineByFiberLowerLimit exampleFibers).monotone (lowerHemicontinuousKernel_le exampleFibers))
  have h₂ : K ≤ refineByFiberLowerLimit exampleFibers (refineByFiberLowerLimit exampleFibers
      exampleFibers) := (lowerHemicontinuousKernel_eq_refinement exampleFibers).le.trans
        ((refineByFiberLowerLimit exampleFibers).monotone h₁)
  have hm := h₂ (∞, ∞) (mem_lowerHemicontinuousKernel_of_selection hf (∞, ∞))
  rw [secondRefinement_empty] at hm
  exact hm

end UWCommons.MichaelSelections
