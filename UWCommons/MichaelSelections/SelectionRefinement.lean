module

public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import UWCommons.MichaelSelections.ContinuousSelectionsI

/-!
# Transfinite refinement of closed convex constraints

Start with a closed-valued correspondence `F`. At a successor stage retain
the points allowed by `F` that belong to the lower limit of the previous stage.
At a limit take the intersection. The process stabilizes at the largest lower
hemicontinuous subcorrespondence of `F`. When the domain is countable and the
target is second countable, stabilization occurs at a countable ordinal. Each
strict step removes the last point in some basic open set of some fiber. The
pair of that fiber and basic open set can witness only one strict step.

In the setting of Michael's Theorem 3.2″, a closed convex correspondence on a
countable paracompact Hausdorff space into a separable real Banach space admits
a continuous selection exactly when the fibers stay nonempty at every countable
stage. This is a consequence of Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>,
and uses Mathlib's ordinal fixed-point approximations.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped Ordinal Cardinal

namespace UWCommons.MichaelSelections

universe u v

variable {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]

/-- The ordinal stages of the lower-limit refinement, starting at `F`. -/
@[expose] noncomputable def selectionRefinementStage (F : X → Set E) :
    Ordinal.{max u v} → X → Set E :=
  OrdinalApprox.gfpApprox (refineByFiberLowerLimit F) F

@[simp] theorem selectionRefinementStage_zero (F : X → Set E) :
    selectionRefinementStage F 0 = F :=
  OrdinalApprox.gfpApprox_zero _

theorem selectionRefinementStage_succ (F : X → Set E) (a : Ordinal.{max u v}) :
    selectionRefinementStage F (a + 1) = refineByFiberLowerLimit F (selectionRefinementStage F a) :=
  OrdinalApprox.gfpApprox_add_one _ inf_le_left a

theorem selectionRefinementStage_limit (F : X → Set E) {a : Ordinal.{max u v}}
    (ha : Order.IsSuccLimit a) (x : X) : selectionRefinementStage F a x =
      ⋂ b : Iio a, selectionRefinementStage F b.val x :=
  congrFun (OrdinalApprox.gfpApprox_of_isSuccLimit (refineByFiberLowerLimit F) ha) x |>.trans
    (by simp only [selectionRefinementStage, iInf_apply, iInf_eq_iInter])

theorem selectionRefinementStage_antitone (F : X → Set E) :
    Antitone (selectionRefinementStage F) :=
  OrdinalApprox.gfpApprox_anti_right _

theorem isClosed_selectionRefinementStage {F : X → Set E} (hF : ∀ x, IsClosed (F x))
    (a : Ordinal.{max u v}) (x : X) : IsClosed (selectionRefinementStage F a x) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [selectionRefinementStage_zero] using hF x
  | add_one a _ =>
    rw [selectionRefinementStage_succ]
    exact (hF x).inter (isClosed_fiberLowerLimit _ x)
  | limit a ha ih =>
    rw [selectionRefinementStage_limit F ha]
    exact isClosed_iInter fun b ↦ ih b.val b.property

/-- Convexity of the original fibers survives every refinement stage. -/
theorem convex_selectionRefinementStage [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {F : X → Set E} (hF : ∀ x, Convex ℝ (F x))
    (a : Ordinal.{max u v}) : ∀ x, Convex ℝ (selectionRefinementStage F a x) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [selectionRefinementStage_zero] using hF
  | add_one a ih =>
    rw [selectionRefinementStage_succ]
    exact fun x ↦ (hF x).inter (convex_fiberLowerLimit ih x)
  | limit a ha ih =>
    intro x
    rw [selectionRefinementStage_limit F ha]
    exact convex_iInter fun b ↦ ih b.val b.property x

theorem lowerHemicontinuousKernel_le_selectionRefinementStage (F : X → Set E)
    (a : Ordinal.{max u v}) : lowerHemicontinuousKernel F ≤ selectionRefinementStage F a :=
  OrdinalApprox.le_gfpApprox_of_mem_fixedPoints (refineByFiberLowerLimit F)
    ((refineByFiberLowerLimit F).isFixedPt_gfp) (lowerHemicontinuousKernel_le F) a

/-- A stationary stage is the largest lower hemicontinuous subcorrespondence. -/
theorem selectionRefinementStage_eq_kernel_of_succ_eq {F : X → Set E} {a : Ordinal.{max u v}}
    (ha : selectionRefinementStage F (a + 1) = selectionRefinementStage F a) :
    selectionRefinementStage F a = lowerHemicontinuousKernel F := by
  apply le_antisymm _ (lowerHemicontinuousKernel_le_selectionRefinementStage F a)
  apply (refineByFiberLowerLimit F).le_gfp
  rw [← selectionRefinementStage_succ]
  exact ha.ge

/-- For countably many parameters and a second-countable target, every closed-valued
correspondence reaches its lower hemicontinuous kernel at some countable ordinal. -/
theorem exists_countable_selectionRefinementStage_eq_kernel [Countable X]
    [SecondCountableTopology E] {F : X → Set E} (hF : ∀ x, IsClosed (F x)) :
    ∃ a : Ordinal.{max u v}, a < ω₁ ∧ selectionRefinementStage F a = lowerHemicontinuousKernel F := by
  classical
  by_contra! h
  let Stage := selectionRefinementStage F
  have hlost (a : Iio (ω₁ : Ordinal.{max u v})) :
      ∃ p : X × countableBasis E, (Stage a.val p.1 ∩ p.2.val).Nonempty ∧
        Disjoint (Stage (a.val + 1) p.1) p.2.val := by
    have hne : Stage (a.val + 1) ≠ Stage a.val := fun heq ↦
      h a.val a.property (selectionRefinementStage_eq_kernel_of_succ_eq heq)
    have hsub : Stage (a.val + 1) ≤ Stage a.val :=
      selectionRefinementStage_antitone F le_self_add
    have hnsub : ¬ Stage a.val ≤ Stage (a.val + 1) := fun h' ↦ hne (hsub.antisymm h')
    simp only [Pi.le_def, not_forall, not_subset] at hnsub
    obtain ⟨x, y, hy, hy'⟩ := hnsub
    obtain ⟨U, hU, hyU, hUc⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open hy'
      (isClosed_selectionRefinementStage hF (a.val + 1) x).isOpen_compl
    exact ⟨⟨x, ⟨U, hU⟩⟩, ⟨y, hy, hyU⟩, disjoint_left.mpr fun _ hz hzU ↦ hUc hzU hz⟩
  choose p hp using hlost
  have hp_ne {a b : Iio (ω₁ : Ordinal.{max u v})} (hab : a < b) : p a ≠ p b := by
    intro heq
    have hab' : a.val + 1 ≤ b.val := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt hab
    obtain ⟨y, hy, hyU⟩ := (hp b).1
    rw [← heq] at hy hyU
    exact (disjoint_left.mp (hp a).2) (selectionRefinementStage_antitone F hab' _ hy) hyU
  have hinj : Function.Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hlt
    · exact (hp_ne hlt hab).elim
    · exact heq
    · exact (hp_ne hlt hab.symm).elim
  have hcount := Cardinal.mk_le_aleph0_iff.mpr hinj.countable
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega] at hcount
  exact Cardinal.aleph0_lt_aleph_one.not_ge (by simpa only [Cardinal.lift_le_aleph0] using hcount)

section Banach

variable {X : Type u} {E : Type v} [TopologicalSpace X] [Countable X] [T2Space X]
  [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

/-- On a countable paracompact Hausdorff domain with a separable Banach target,
selection is equivalent to nonemptiness at all countable refinement stages. -/
theorem exists_selection_iff_nonempty_at_countable_refinement_stages {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : C(X, E), ∀ x, f x ∈ F x) ↔
      ∀ a : Ordinal.{max u v}, a < ω₁ → ∀ x, (selectionRefinementStage F a x).Nonempty := by
  rw [exists_selection_iff_nonempty_lowerHemicontinuousKernel hclosed hconv]
  constructor
  · exact fun h a _ x ↦ (h x).mono (lowerHemicontinuousKernel_le_selectionRefinementStage F a x)
  · intro h
    obtain ⟨a, ha, heq⟩ := exists_countable_selectionRefinementStage_eq_kernel hclosed
    exact heq ▸ h a ha

end Banach

end UWCommons.MichaelSelections
