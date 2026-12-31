module
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Convex.Continuous
public import UWCommons.RockafellarCyclicMonotonicity.ChainPotential
import PaperLib.Analysis.Convex.BrondstedRockafellar
import PaperLib.Optimization.MonotoneOperator.BanachSubdifferential
import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rockafellar's subdifferential characterization on real Banach spaces

For a real normed space and its continuous dual, Rockafellar's 1966 Theorem 1 gives
containment in the subdifferential graph of a proper, lower semicontinuous convex
function exactly for relations satisfying the finite-cycle inequality. This is
the normed-space specialization of the original locally convex statement. The
baseline theorem in `ContinuousDual.lean` includes the empty relation. The maximality and
additive-constant conclusions are the continuous-dual specialization of Rockafellar's 1966
Theorem 3.

Rockafellar's 1966 Theorem 3 characterizes maximal cyclically monotone relations
on the space and its continuous dual as exactly these subdifferential graphs,
with the potential determined up to an additive real constant. Theorem 4 gives
the corresponding Banach-space maximal-monotonicity statement.

We use the negative evaluation cost and the chain potential from Tau Ceti
(revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`,
`TauCeti/MeasureTheory/OptimalTransport/CTransform/Rockafellar.lean`).
The graph and finite-chain construction are factored into
`UWCommons/RockafellarCyclicMonotonicity/ChainPotential.lean`, which can be imported without the
Banach maximal-monotonicity bridge.
For graph statements of ordinary monotonicity we use the UWCommons relation predicates below.
The public `relationFibers` definition and private bridge lemmas connect these graph predicates to
the canonical PaperLib predicates. The Banach
maximal-monotonicity declaration and `TauCeti.brondsted_rockafellar` are provided by PaperLib at
FormalPapers revision `e40841e338ca701766205118b02a9f4339ceef94`. The latter is in
`PaperLib/Analysis/Convex/BrondstedRockafellar.lean`, while the former is in
`PaperLib/Optimization/MonotoneOperator/BanachSubdifferential.lean`.
The pinned source for the approximation declaration is
https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Convex/BrondstedRockafellar.lean#L483-L490.
The checkout's `lake-manifest.json` records this same FormalPapers revision, and the cited
BanachSubdifferential lines contain `MonotoneOperator.isDualMaximalMonotone_subdifferential`.
The Banach uniqueness proof is defined in this module. It uses squared-norm regularization,
Brøndsted–Rockafellar approximation from the pinned FormalPapers revision, and Tau Ceti's
`ConvexOn.sub_eq_sub_of_slope_le`.
The Banach maximal-monotonicity declaration used here is Rockafellar's Theorem A from
R. T. Rockafellar, *On the maximal monotonicity of subdifferential mappings*, Pacific J. Math.
33 (1970), 209–216. The author copy is
https://sites.math.washington.edu/~rtr/papers/rtr031-MaxMonoSubdiff.pdf. The Lean declaration is
available at the commit-pinned source
https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Optimization/MonotoneOperator/BanachSubdifferential.lean#L281-L287.

* R. T. Rockafellar, [Characterization of the subdifferentials of convex functions](
  https://sites.math.washington.edu/~rtr/papers/rtr010-CharSubdiffConvexFn.pdf),
  Pacific J. Math. 17 (1966), 497–510.

The assigned numbered source results are Rockafellar (1966), Theorems 1, 3, and 4. The paper's
intervening Theorem 2 directional-derivative formula via approximate subgradients is not
formalized here because it is outside this assigned theorem scope.
Rockafellar's Theorem 4 is stated for Banach spaces and gives the
maximal-monotonicity characterization in the continuous dual. This module proves that
statement through the pinned PaperLib Banach-space declaration
`MonotoneOperator.isDualMaximalMonotone_subdifferential`; the Hilbert-space module is not used for
this bridge. The complete source statement formalized by this module is
the following. For every real normed
space `E` and relation `Γ ⊆ E × E*`, the finite-cycle inequality is equivalent to the existence
of a function `f : E → EReal` that never takes `⊥`, is finite somewhere, has convex real epigraph,
is lower semicontinuous, and satisfies `Γ ⊆ graph (∂ f)`. When `E` is Banach, a proper closed
convex `f` has a maximal dual-monotone subdifferential graph, and a relation is maximal cyclically
monotone exactly when it is `graph (∂ f)` for such an `f`. If two proper closed convex Banach
potentials have the same continuous-dual subdifferential graph, they differ by one finite real
additive constant. A point in `dualSubdifferentialGraph f` automatically has a finite potential
value at its base point, because subdifferential membership excludes both EReal endpoints. The
total chain-potential definition accepts arbitrary `Γ` and base point `p`.
Its realization, properness, and normalization theorems require a cyclically monotone `Γ` and a
chosen graph point `p ∈ Γ`, while equality with the subdifferential graph also requires maximality.
Theorem 1 supplies the finite-cycle and subdifferential containment equivalence. Theorem 3 gives
the equality `Γ = graph (∂ f)` for maximal cyclically monotone `Γ` and the additive-constant
uniqueness of proper closed convex potentials. Theorem 4 gives the Banach-space maximal-
monotonicity theorem used in that bridge and its consequence for maximal cyclic relations.
The CI `#print axioms` audit for the capstones
`isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq`,
`isMaximalCyclicallyMonotone_dualSubdifferential`,
`dualSubdifferentialGraph_eq_iff_exists_add_const`,
`isMaximalMonotoneRelation_dualSubdifferential`, and
`isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotoneRelation` is checked
in the guarded `#print axioms` commands at the end of this module. Each reports only
`[propext, Classical.choice, Quot.sound]`, as does the pinned upstream declaration
`MonotoneOperator.isDualMaximalMonotone_subdifferential`.
-/

public section

open Set Filter Topology

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! The public interface uses the endpoint formulation of properness.  The Moreau module is a
private implementation dependency, so its equivalent predicate is converted only in private
lemmas. -/

/-- An extended-real potential is proper when it avoids `⊥` everywhere and `⊤` somewhere. -/
def IsProper {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- The endpoint characterization of the local properness predicate. -/
theorem isProper_iff {X : Type*} {f : X → EReal} :
    IsProper f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ :=
  Iff.rfl

/-- A proper potential never takes the bottom endpoint. -/
theorem IsProper.ne_bot {X : Type*} {f : X → EReal} (hf : IsProper f) (x : X) :
    f x ≠ ⊥ := hf.1 x

/-- A proper potential is finite at some point. -/
theorem IsProper.exists_ne_top {X : Type*} {f : X → EReal} (hf : IsProper f) :
    ∃ x, f x ≠ ⊤ := hf.2

private theorem IsProper.toTauCeti {X : Type*} {f : X → EReal} (hf : IsProper f) :
    TauCeti.IsProper f :=
  TauCeti.isProper_iff.mpr hf

private theorem evaluationPairing_eq_topDualPairing_flip_local :
    evaluationPairing E = (topDualPairing ℝ E).flip := by
  ext x y
  simp only [evaluationPairing_apply, LinearMap.flip_apply, topDualPairing_apply]


/-- The set-valued operator whose graph is a relation `Γ`.

This is the public graph-to-fiber bridge used to connect the evaluation-pairing relation API in
this module with PaperLib's canonical dual-paired monotonicity predicates. -/
@[expose] def relationFibers (Γ : Set (E × StrongDual ℝ E)) : E → Set (StrongDual ℝ E) :=
  fun x ↦ {y | (x, y) ∈ Γ}

/-- Membership in a relation fiber is membership of the corresponding ordered pair. -/
@[simp] theorem mem_relationFibers_iff {Γ : Set (E × StrongDual ℝ E)} {x : E}
    {y : StrongDual ℝ E} : y ∈ relationFibers Γ x ↔ (x, y) ∈ Γ :=
  Iff.rfl

/-- Inclusion of relations is equivalent to pointwise inclusion of their fibers. -/
theorem relation_subset_iff_fiber_subset {Γ Δ : Set (E × StrongDual ℝ E)} :
    Γ ⊆ Δ ↔ ∀ x, relationFibers Γ x ⊆ relationFibers Δ x := by
  constructor
  · intro hΓΔ x y hy
    exact hΓΔ hy
  · intro hΓΔ p hp
    exact hΓΔ p.1 hp

/-- Monotonicity of a relation for the evaluation pairing.

The graph-level definition keeps this module's public relation API independent of the implementation
used by the Banach maximal-monotonicity bridge. -/
@[expose] def IsMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
    (x₁, p₁) ∈ Γ → (x₂, p₂) ∈ Γ → 0 ≤ (p₂ - p₁) (x₂ - x₁)

/-- Maximal monotonicity of a relation for the evaluation pairing. -/
@[expose] def IsMaximalMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  IsMonotoneRelation Γ ∧
    ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
      (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄, (y, q) ∈ Γ →
        0 ≤ (q - p₀) (y - x₀)) → (x₀, p₀) ∈ Γ

private theorem isMonotoneRelation_iff_paper
    {Γ : Set (E × StrongDual ℝ E)} :
    IsMonotoneRelation Γ ↔
      MonotoneOperator.IsDualSetMonotone (relationFibers Γ) := by
  rfl

private theorem isMaximalMonotoneRelation_iff_paper
    {Γ : Set (E × StrongDual ℝ E)} :
    IsMaximalMonotoneRelation Γ ↔
      MonotoneOperator.IsDualMaximalMonotone (relationFibers Γ) := by
  rfl

/-- Translating every dual component by one continuous linear functional preserves the finite-cycle
inequality. -/
theorem isCyclicallyMonotone_dualTranslation_iff {Γ : Set (E × StrongDual ℝ E)}
    (q : StrongDual ℝ E) :
    IsCyclicallyMonotone {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ Γ} ↔
      IsCyclicallyMonotone Γ := by
  have hshift {Δ : Set (E × StrongDual ℝ E)} {r : StrongDual ℝ E}
      (hΔ : IsCyclicallyMonotone Δ) :
      IsCyclicallyMonotone {p : E × StrongDual ℝ E | (p.1, p.2 - r) ∈ Δ} := by
    intro n x y hmem
    have hmem' : ∀ i, (x i, y i - r) ∈ Δ := hmem
    have hcycle := hΔ n x (fun i ↦ y i - r) hmem'
    have hrotate : ∑ i : Fin (n + 1), r (x (finRotate (n + 1) i)) =
        ∑ i : Fin (n + 1), r (x i) := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp (finRotate (n + 1)) (fun i ↦ r (x i)))
    have hcancel : ∑ i : Fin (n + 1), r (x i - x (finRotate (n + 1) i)) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [hrotate]
      ring
    have hsum : ∑ i, (y i - r) (x i - x (finRotate (n + 1) i)) =
        ∑ i, y i (x i - x (finRotate (n + 1) i)) := by
      calc
        ∑ i, (y i - r) (x i - x (finRotate (n + 1) i)) =
            (∑ i, y i (x i - x (finRotate (n + 1) i))) -
              ∑ i, r (x i - x (finRotate (n + 1) i)) := by
                simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
                ring
        _ = ∑ i, y i (x i - x (finRotate (n + 1) i)) := by
          rw [hcancel, sub_zero]
    rw [← hsum]
    exact hcycle
  constructor
  · intro h
    have hback := hshift (Δ := {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ Γ})
      (r := -q) h
    simpa [sub_eq_add_neg, add_assoc] using hback
  · intro h
    exact hshift h

/-- Maximal cyclic monotonicity is invariant under translating all dual components by one
continuous linear functional. -/
theorem isMaximalCyclicallyMonotone_dualTranslation_iff
    {Γ : Set (E × StrongDual ℝ E)} (q : StrongDual ℝ E) :
    IsMaximalCyclicallyMonotone {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ Γ} ↔
      IsMaximalCyclicallyMonotone Γ := by
  constructor
  · intro h
    refine ⟨(isCyclicallyMonotone_dualTranslation_iff q).mp h.1, ?_⟩
    intro Δ hΔ hsub
    let Δq : Set (E × StrongDual ℝ E) :=
      {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ Δ}
    have hΔq : IsCyclicallyMonotone Δq :=
      (isCyclicallyMonotone_dualTranslation_iff q).2 hΔ
    have hsubq : {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ Γ} ⊆ Δq := by
      intro p hp
      change (p.1, p.2 - q) ∈ Δ
      apply hsub
      exact hp
    have hback := h.2 Δq hΔq hsubq
    intro p hp
    have hpq : (p.1, p.2 + q) ∈ Δq := by
      change (p.1, (p.2 + q) - q) ∈ Δ
      rw [show (p.2 + q) - q = p.2 by abel]
      exact hp
    have hpq' := hback hpq
    change (p.1, (p.2 + q) - q) ∈ Γ at hpq'
    rw [show (p.2 + q) - q = p.2 by abel] at hpq'
    exact hpq'
  · intro h
    refine ⟨(isCyclicallyMonotone_dualTranslation_iff q).2 h.1, ?_⟩
    intro Δ hΔ hsub
    let Δ₀ : Set (E × StrongDual ℝ E) :=
      {p : E × StrongDual ℝ E | (p.1, p.2 + q) ∈ Δ}
    have hΔ₀ : IsCyclicallyMonotone Δ₀ := by
      simpa only [sub_neg_eq_add] using
        (isCyclicallyMonotone_dualTranslation_iff (-q)).2 hΔ
    have hsub₀ : Γ ⊆ Δ₀ := by
      intro p hp
      have hpq : (p.1, p.2 + q) ∈ Δ := by
        apply hsub
        change (p.1, (p.2 + q) - q) ∈ Γ
        rw [show (p.2 + q) - q = p.2 by abel]
        exact hp
      exact hpq
    have hback := h.2 Δ₀ hΔ₀ hsub₀
    intro p hp
    have hshift : (p.1, p.2 - q) ∈ Δ₀ := by
      change (p.1, (p.2 - q) + q) ∈ Δ
      rw [show (p.2 - q) + q = p.2 by abel]
      exact hp
    have hshift' := hback hshift
    exact hshift'

private theorem IsCyclicallyMonotone.isMonotoneRelation {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) : IsMonotoneRelation Γ := by
  intro x₁ x₂ p₁ p₂ hp₁ hp₂
  have h := hΓ 1 (fun i : Fin 2 => if i = 0 then x₁ else x₂)
    (fun i : Fin 2 => if i = 0 then p₁ else p₂) (by
      intro i
      fin_cases i
      · simpa using hp₁
      · simpa using hp₂)
  simpa [Fin.sum_univ_two, sub_eq_add_neg, map_sub, add_comm] using h


/-- The Banach-space maximal-monotonicity statement in graph notation. This declaration is the
continuous-dual instantiation of the pinned PaperLib theorem
`MonotoneOperator.isDualMaximalMonotone_subdifferential`, which is Rockafellar's Theorem A in
his 1970 paper *On the maximal monotonicity of subdifferential mappings*, Pacific J. Math. 33,
209–216. It supplies the maximal-monotonicity ingredient used for Rockafellar's 1966 Theorem 4.
The PaperLib source is pinned at FormalPapers revision
`e40841e338ca701766205118b02a9f4339ceef94`. -/
theorem isMaximalMonotoneRelation_dualSubdifferential {f : E → EReal} [CompleteSpace E]
    (hf : IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalMonotoneRelation (dualSubdifferentialGraph f) := by
  rw [isMaximalMonotoneRelation_iff_paper]
  change MonotoneOperator.IsDualMaximalMonotone
    (TauCeti.subdifferential (evaluationPairing E) f)
  rw [evaluationPairing_eq_topDualPairing_flip_local]
  exact MonotoneOperator.isDualMaximalMonotone_subdifferential hf.toTauCeti hlsc hconv

/-- Every continuous-dual subdifferential graph is monotone for the evaluation pairing. -/
theorem isMonotoneRelation_dualSubdifferential (f : E → EReal) :
    IsMonotoneRelation (dualSubdifferentialGraph f) := by
  rw [isMonotoneRelation_iff_paper]
  change MonotoneOperator.IsDualSetMonotone
    (TauCeti.subdifferential (evaluationPairing E) f)
  rw [evaluationPairing_eq_topDualPairing_flip_local]
  exact MonotoneOperator.isDualSetMonotone_subdifferential f

private theorem eq_of_monotone_extension {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalMonotoneRelation Γ) (hΔ : IsMonotoneRelation Δ) (hsub : Γ ⊆ Δ) :
    Γ = Δ := by
  have hΓ' : MonotoneOperator.IsDualMaximalMonotone (relationFibers Γ) :=
    isMaximalMonotoneRelation_iff_paper.mp hΓ
  have hΔ' : MonotoneOperator.IsDualSetMonotone (relationFibers Δ) :=
    isMonotoneRelation_iff_paper.mp hΔ
  have hsubfib : ∀ x, relationFibers Γ x ⊆ relationFibers Δ x :=
    relation_subset_iff_fiber_subset.mp hsub
  have hfibers := MonotoneOperator.IsDualMaximalMonotone.eq_of_subset hΓ' hΔ'
    hsubfib
  ext ⟨x, y⟩
  exact Set.ext_iff.mp (congrFun hfibers x) y

/-! The next characterization records maximality both as the pointwise pairing test and as the
absence of a larger monotone graph. -/

/-- Maximal evaluation-pairing monotonicity is equivalent to having no larger monotone relation. -/
theorem isMaximalMonotoneRelation_iff_no_monotone_extension
    {Γ : Set (E × StrongDual ℝ E)} :
    IsMaximalMonotoneRelation Γ ↔
      IsMonotoneRelation Γ ∧
        ∀ Δ : Set (E × StrongDual ℝ E), IsMonotoneRelation Δ → Γ ⊆ Δ → Δ ⊆ Γ := by
  constructor
  · intro hΓ
    refine ⟨hΓ.1, ?_⟩
    intro Δ hΔ hsub
    exact (eq_of_monotone_extension hΓ hΔ hsub).symm.subset
  · rintro ⟨hΓ, hmax⟩
    refine ⟨hΓ, ?_⟩
    intro x₀ p₀ hrelated
    let Δ : Set (E × StrongDual ℝ E) := insert (x₀, p₀) Γ
    have hΔ : IsMonotoneRelation Δ := by
      intro x₁ x₂ p₁ p₂ hp₁ hp₂
      change (x₁, p₁) ∈ Δ at hp₁
      change (x₂, p₂) ∈ Δ at hp₂
      rcases Set.mem_insert_iff.mp hp₁ with h₁ | hp₁
      · have hx₁ : x₁ = x₀ := congrArg Prod.fst h₁
        have hp₁' : p₁ = p₀ := congrArg Prod.snd h₁
        subst x₁
        subst p₁
        rcases Set.mem_insert_iff.mp hp₂ with h₂ | hp₂
        · have hx₂ : x₂ = x₀ := congrArg Prod.fst h₂
          have hp₂' : p₂ = p₀ := congrArg Prod.snd h₂
          subst x₂
          subst p₂
          simp
        · simpa [sub_eq_add_neg, map_sub, add_comm] using hrelated hp₂
      · rcases Set.mem_insert_iff.mp hp₂ with h₂ | hp₂
        · have hx₂ : x₂ = x₀ := congrArg Prod.fst h₂
          have hp₂' : p₂ = p₀ := congrArg Prod.snd h₂
          subst x₂
          subst p₂
          simpa [sub_eq_add_neg, map_sub, add_comm] using hrelated hp₁
        · exact hΓ hp₁ hp₂
    have hΔΓ : Δ ⊆ Γ := hmax Δ hΔ (Set.subset_insert _ _)
    exact hΔΓ (Set.mem_insert _ _)

/-- In graph inclusion form, Rockafellar's 1966 Theorem 4 excludes every strict dual-monotone
extension of a continuous-dual subdifferential graph. -/
theorem isMaximalMonotoneRelation_dualSubdifferentialGraph_eq_of_subset
    {f : E → EReal} [CompleteSpace E] (hf : IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : dualSubdifferentialGraph f ⊆ Γ)
    (hmono : IsMonotoneRelation Γ) :
    Γ = dualSubdifferentialGraph f :=
  (eq_of_monotone_extension
    (isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv) hmono hΓ).symm

private theorem IsMaximalCyclicallyMonotone.eq_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    Γ = dualSubdifferentialGraph f :=
  hsub.antisymm (hΓ.2 _ (dualSubdifferentialGraph_isCyclicallyMonotone f) hsub)

/-- A maximal cyclically monotone relation on a real normed space is a subdifferential graph.
Existence follows from the containment direction of Rockafellar (1966), Theorem 1. The returned
properness statement is `isProper_iff`, namely that the potential never takes `⊥` and is
finite at some point. The graph is the explicit `dualSubdifferentialGraph` definition from
`ChainPotential.lean`, whose membership condition also forces finiteness at every graph base point. -/
theorem IsMaximalCyclicallyMonotone.exists_proper_lsc_convex_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ f : E → EReal, IsProper f ∧
      Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
      Γ = dualSubdifferentialGraph f := by
  obtain ⟨f, hbot, htop, hconv, hlsc, hsub⟩ :=
    (isCyclicallyMonotone_iff_exists_subdifferential Γ).mp hΓ.1
  exact ⟨f, isProper_iff.mpr ⟨hbot, htop⟩, hconv, hlsc, hΓ.eq_subdifferential hsub⟩

/-- The subdifferential graph of a proper lower semicontinuous convex function on a real Banach
space is maximal cyclically monotone, the converse direction of Rockafellar's 1966 Theorem 3. -/
theorem isMaximalCyclicallyMonotone_dualSubdifferential
    {f : E → EReal} [CompleteSpace E] (hf : IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalCyclicallyMonotone (dualSubdifferentialGraph f) := by
  refine ⟨dualSubdifferentialGraph_isCyclicallyMonotone f, fun Δ hΔ hsub ↦ ?_⟩
  exact (isMaximalMonotoneRelation_dualSubdifferentialGraph_eq_of_subset hf hlsc hconv
    hsub hΔ.isMonotoneRelation).subset

/-! The following private equivalence is an internal helper for the public endpoint-expanded and
Fenchel–Young formulations. It is not a separately mapped source result in the completion record. -/

/-- Rockafellar's Theorem 3 existence and converse, in the continuous-dual Banach specialization.
The potential is proper, lower semicontinuous, and convex, and the relation is its full
subdifferential graph. -/
private theorem isMaximalCyclicallyMonotone_iff_exists_proper_lsc_convex_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal, IsProper f ∧
        Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
        LowerSemicontinuous f ∧ Γ = dualSubdifferentialGraph f := by
  constructor
  · intro hΓ
    exact hΓ.exists_proper_lsc_convex_subdifferential
  · rintro ⟨f, hf, hconv, hlsc, hEq⟩
    rw [hEq]
    exact isMaximalCyclicallyMonotone_dualSubdifferential hf hlsc hconv

/-- Rockafellar's Theorem 3 with properness expanded into the two endpoint conditions on `EReal`.
The equivalence is the complete maximal cyclic-monotonicity characterization. -/
theorem isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ = dualSubdifferentialGraph f := by
  rw [isMaximalCyclicallyMonotone_iff_exists_proper_lsc_convex_subdifferential]
  constructor
  · rintro ⟨f, hf, hconv, hlsc, heq⟩
    exact ⟨f, hf.ne_bot, hf.exists_ne_top, hconv, hlsc, heq⟩
  · rintro ⟨f, hbot, htop, hconv, hlsc, heq⟩
    exact ⟨f, isProper_iff.mpr ⟨hbot, htop⟩, hconv, hlsc, heq⟩

/-- Rockafellar's Theorems 3 and 4 imply that maximal cyclic monotonicity is equivalent to cyclic
monotonicity together with maximal monotonicity for the evaluation pairing. -/
theorem isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧ IsMaximalMonotoneRelation Γ := by
  constructor
  · intro hΓ
    refine ⟨hΓ.1, ?_⟩
    obtain ⟨f, hf, hconv, hlsc, heq⟩ := hΓ.exists_proper_lsc_convex_subdifferential
    rw [heq]
    exact isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv
  · rintro ⟨hcyc, hmax⟩
    exact ⟨hcyc, fun Δ hΔ hsub ↦ (eq_of_monotone_extension hmax hΔ.isMonotoneRelation hsub).symm.subset⟩

/-- Adding a finite constant leaves the continuous-dual subdifferential graph unchanged.  This is
the additive-constant observation in Rockafellar's 1966 Theorem 3. -/
theorem dualSubdifferentialGraph_add_const (f : E → EReal) (c : ℝ) :
    dualSubdifferentialGraph (fun x ↦ f x + (c : EReal)) = dualSubdifferentialGraph f := by
  ext ⟨x, y⟩
  change y ∈ TauCeti.subdifferential (evaluationPairing E)
      (fun x ↦ f x + (c : EReal)) x ↔
    y ∈ TauCeti.subdifferential (evaluationPairing E) f x
  simpa only [map_zero, zero_add, sub_zero] using
    (TauCeti.mem_subdifferential_add_affine_iff (evaluationPairing E) (f := f)
      (x := x) (y := y) 0 c)

/-- Fenchel--Young equality is the continuous-dual graph membership criterion. -/
theorem mem_dualSubdifferentialGraph_iff_fenchelYoung
    {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      f x + TauCeti.fenchelConjugate (evaluationPairing E) f y =
        (y x : EReal) := by
  change y ∈ TauCeti.subdifferential (evaluationPairing E) f x ↔ _
  simpa only [evaluationPairing_apply] using
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (B := evaluationPairing E) (f := f) (x := x) (y := y))

/-- The continuous-dual subdifferential graph is the Fenchel--Young equality set. -/
theorem dualSubdifferentialGraph_eq_fenchelYoung
    (f : E → EReal) :
    dualSubdifferentialGraph f =
      {p : E × StrongDual ℝ E |
        f p.1 + TauCeti.fenchelConjugate (evaluationPairing E) f p.2 =
          (p.2 p.1 : EReal)} := by
  ext ⟨x, y⟩
  exact mem_dualSubdifferentialGraph_iff_fenchelYoung

/-- Properness gives the Fenchel--Young inequality for every primal-dual pair. -/
theorem fenchelYoung_le_of_proper
    {f : E → EReal} (hf : IsProper f) (x : E) (y : StrongDual ℝ E) :
    (y x : EReal) ≤ f x + TauCeti.fenchelConjugate (evaluationPairing E) f y := by
  obtain ⟨z, hz⟩ := hf.exists_ne_top
  simpa only [evaluationPairing_apply] using
    (TauCeti.le_add_fenchelConjugate (evaluationPairing E) (hf.ne_bot x)
      (TauCeti.fenchelConjugate_ne_bot (evaluationPairing E) hz y))

/-- Adding a continuous affine functional translates the dual component of a subdifferential graph. -/
theorem dualSubdifferentialGraph_add_affine
    (f : E → EReal) (q : StrongDual ℝ E) (c : ℝ) :
    dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal)) =
      {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ dualSubdifferentialGraph f} := by
  ext ⟨x, y⟩
  change y ∈ TauCeti.subdifferential (evaluationPairing E)
      (fun z ↦ f z + ((q z + c : ℝ) : EReal)) x ↔
    y - q ∈ TauCeti.subdifferential (evaluationPairing E) f x
  simpa only [evaluationPairing_apply] using
    (TauCeti.mem_subdifferential_add_affine_iff (evaluationPairing E) q c)

/-- Membership in an affine-shifted graph is membership in the original graph after translating the
dual component by the affine functional. -/
theorem mem_dualSubdifferentialGraph_add_affine_iff
    {f : E → EReal} {x : E} {y q : StrongDual ℝ E} {c : ℝ} :
    (x, y) ∈ dualSubdifferentialGraph (fun z ↦ f z + ((q z + c : ℝ) : EReal)) ↔
      (x, y - q) ∈ dualSubdifferentialGraph f := by
  rw [dualSubdifferentialGraph_add_affine]
  rfl

/-- Equality of two subdifferential graphs is unchanged by adding the same continuous affine
functional to both potentials. -/
theorem dualSubdifferentialGraph_add_affine_eq_iff
    {f g : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal)) =
        dualSubdifferentialGraph (fun x ↦ g x + ((q x + c : ℝ) : EReal)) ↔
      dualSubdifferentialGraph f = dualSubdifferentialGraph g := by
  constructor
  · intro h
    rw [dualSubdifferentialGraph_add_affine f q c,
      dualSubdifferentialGraph_add_affine g q c] at h
    ext ⟨x, y⟩
    have hshift := Set.ext_iff.mp h (x, y + q)
    change (x, (y + q) - q) ∈ dualSubdifferentialGraph f ↔
      (x, (y + q) - q) ∈ dualSubdifferentialGraph g at hshift
    have hy : (y + q) - q = y := by abel
    rw [hy] at hshift
    exact hshift
  · intro h
    rw [dualSubdifferentialGraph_add_affine f q c,
      dualSubdifferentialGraph_add_affine g q c, h]

private theorem subdifferential_eq_of_graph_eq {f g : E → EReal}
    (h : dualSubdifferentialGraph f = dualSubdifferentialGraph g) (x : E) :
    TauCeti.subdifferential (evaluationPairing E) f x =
      TauCeti.subdifferential (evaluationPairing E) g x :=
  Set.ext fun y ↦ Set.ext_iff.mp h (x, y)

/-- A subgradient bounds every secant slope ending at its base point. -/
private theorem slope_le_of_subgradient {w : E → EReal} (hwbot : ∀ x, w x ≠ ⊥)
    {z k : E} {a b : ℝ} (hab : a < b) {y : StrongDual ℝ E}
    (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) w (z + b • k))
    (hza : w (z + a • k) ≠ ⊤) (hzb : w (z + b • k) ≠ ⊤) :
    slope (fun t => (w (z + t • k)).toReal) a b ≤ y k := by
  have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (evaluationPairing E) hwbot hzb).mp hy
  have hval := hsub (z + a • k) hza
  rw [slope_def_field]
  have hmap : y ((z + a • k) - (z + b • k)) = (a - b) * y k := by
    rw [show (z + a • k) - (z + b • k) = (a - b) • k by module]
    simp [smul_eq_mul]
  simp only [evaluationPairing_apply] at hval
  rw [hmap] at hval
  apply (div_le_iff₀ (sub_pos.mpr hab)).2
  linarith

/-- A subgradient bounds every secant slope starting at its base point. -/
private theorem subgradient_le_slope {w : E → EReal} (hwbot : ∀ x, w x ≠ ⊥)
    {z k : E} {a b : ℝ} (hab : a < b) {y : StrongDual ℝ E}
    (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) w (z + a • k))
    (hza : w (z + a • k) ≠ ⊤) (hzb : w (z + b • k) ≠ ⊤) :
    y k ≤ slope (fun t => (w (z + t • k)).toReal) a b := by
  have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (evaluationPairing E) hwbot hza).mp hy
  have hval := hsub (z + b • k) hzb
  rw [slope_def_field]
  have hmap : y ((z + b • k) - (z + a • k)) = (b - a) * y k := by
    rw [show (z + b • k) - (z + a • k) = (b - a) • k by module]
    simp [smul_eq_mul]
  simp only [evaluationPairing_apply] at hval
  rw [hmap] at hval
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  linarith

/-- Closure transport for any common support witness. The subgradient argument supplies `hcross`
below, while this secant-slope and local-constancy machinery is independent of that witness. -/
private theorem slope_le_slope_of_common_support_closure
    {u v : E → EReal} {Ω D : Set E}
    (hΩ : IsOpen Ω)
    (huc : ContinuousOn (fun x => (u x).toReal) Ω)
    (hvc : ContinuousOn (fun x => (v x).toReal) Ω)
    (hD : Ω ⊆ closure D)
    (hcross : ∀ {z k : E} {a b c : ℝ}, z ∈ D →
      z - b • k + a • k ∈ Ω → z - b • k + b • k ∈ Ω →
      z - b • k + c • k ∈ Ω → a < b → b < c →
      slope (fun t => (u (z - b • k + t • k)).toReal) a b ≤
        slope (fun t => (v (z - b • k + t • k)).toReal) b c)
    {x h : E} {a b c : ℝ} (ha : x + a • h ∈ Ω) (hb : x + b • h ∈ Ω)
    (hc : x + c • h ∈ Ω) (hab : a < b) (hbc : b < c) :
    slope (fun t => (u (x + t • h)).toReal) a b ≤
      slope (fun t => (v (x + t • h)).toReal) b c := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp (hD hb)
  have hcont' {w : E → EReal} (hwc : ContinuousOn (fun x => (w x).toReal) Ω)
      {t : ℝ} (ht : x + t • h ∈ Ω) :
      Tendsto (fun z => (w (z - b • h + t • h)).toReal)
        (𝓝 (x + b • h)) (𝓝 (w (x + t • h)).toReal) := by
    have hpoint : (x + b • h) - b • h + t • h = x + t • h := by module
    have hmem : (x + b • h) - b • h + t • h ∈ Ω := hpoint ▸ ht
    have hh := (ContinuousAt.comp (g := fun z => (w z).toReal)
      (f := fun z => z - b • h + t • h)
      (hwc.continuousAt (hΩ.mem_nhds hmem))
      ((continuous_id.sub continuous_const).add continuous_const).continuousAt).tendsto
    dsimp [Function.comp] at hh
    rw [hpoint] at hh
    exact hh
  have hF : Tendsto (fun z => slope (fun t => (u (z - b • h + t • h)).toReal) a b)
      (𝓝 (x + b • h))
      (𝓝 (slope (fun t => (u (x + t • h)).toReal) a b)) := by
    simp only [slope_def_field]
    simpa only [Function.comp_apply, add_sub_cancel_right] using
      ((hcont' huc hb).sub (hcont' huc ha)).div_const _
  have hG : Tendsto (fun z => slope (fun t => (v (z - b • h + t • h)).toReal) b c)
      (𝓝 (x + b • h))
      (𝓝 (slope (fun t => (v (x + t • h)).toReal) b c)) := by
    simp only [slope_def_field]
    simpa only [Function.comp_apply, add_sub_cancel_right] using
      ((hcont' hvc hc).sub (hcont' hvc hb)).div_const _
  have hmemΩ' {t : ℝ} (ht : x + t • h ∈ Ω) :
      ∀ᶠ z in 𝓝 (x + b • h), z - b • h + t • h ∈ Ω :=
    ((continuous_id.sub continuous_const).add continuous_const).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds (by
        have heq : (x + b • h) - b • h + t • h = x + t • h := by module
        change (x + b • h) - b • h + t • h ∈ Ω
        rw [heq]
        exact ht))
  have hfilter : 𝓝[D] (x + b • h) ≤ 𝓝 (x + b • h) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hF.mono_left hfilter)
    (hG.mono_left hfilter) ?_
  filter_upwards [self_mem_nhdsWithin, (hmemΩ' ha).filter_mono hfilter,
    (hmemΩ' hb).filter_mono hfilter, (hmemΩ' hc).filter_mono hfilter] with z hz hza hzb hzc
  exact hcross hz hza hzb hzc hab hbc



/-- Two proper convex potentials whose common continuous-dual subgradient points are dense on a
connected open region differ there by an additive constant. The proof is Rockafellar's secant-slope
argument, with Brøndsted--Rockafellar density supplying the common points. -/

private theorem exists_add_const_of_common_subgradient_closure
    {u v : E → EReal} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω)
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥)
    (huΩ : ∀ x ∈ Ω, u x ≠ ⊤) (hvΩ : ∀ x ∈ Ω, v x ≠ ⊤)
    (huc : ContinuousOn (fun x => (u x).toReal) Ω)
    (hvc : ContinuousOn (fun x => (v x).toReal) Ω)
    (hD : Ω ⊆ closure {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z}) :
    ∃ c : ℝ, Ω.EqOn u (fun x => v x + (c : EReal)) := by
  let D : Set E := {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z}
  have hD' : Ω ⊆ closure D := by simpa only [D] using hD
  have hcross_uv : ∀ {z k : E} {a b c : ℝ}, z ∈ D →
      z - b • k + a • k ∈ Ω → z - b • k + b • k ∈ Ω →
      z - b • k + c • k ∈ Ω → a < b → b < c →
      slope (fun t => (u (z - b • k + t • k)).toReal) a b ≤
        slope (fun t => (v (z - b • k + t • k)).toReal) b c := by
    intro z k a b c hz hza hzb hzc hab hbc
    obtain ⟨y, hyu, hyv⟩ := hz
    exact (slope_le_of_subgradient hubot hab (by simpa only [sub_add_cancel] using hyu)
      (huΩ _ hza) (huΩ _ hzb)).trans
      (subgradient_le_slope hvbot hbc (by simpa only [sub_add_cancel] using hyv)
        (hvΩ _ hzb) (hvΩ _ hzc))
  have hcross_vu : ∀ {z k : E} {a b c : ℝ}, z ∈ D →
      z - b • k + a • k ∈ Ω → z - b • k + b • k ∈ Ω →
      z - b • k + c • k ∈ Ω → a < b → b < c →
      slope (fun t => (v (z - b • k + t • k)).toReal) a b ≤
        slope (fun t => (u (z - b • k + t • k)).toReal) b c := by
    intro z k a b c hz hza hzb hzc hab hbc
    obtain ⟨y, hyu, hyv⟩ := hz
    exact (slope_le_of_subgradient hvbot hab (by simpa only [sub_add_cancel] using hyv)
      (hvΩ _ hza) (hvΩ _ hzb)).trans
      (subgradient_le_slope hubot hbc (by simpa only [sub_add_cancel] using hyu)
        (huΩ _ hzb) (huΩ _ hzc))
  have hloc : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x,
      (u y).toReal - (v y).toReal = (u x).toReal - (v x).toReal := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hline : (AffineMap.lineMap x y : ℝ → E) = fun t => x + t • (y - x) := by
      funext t
      rw [AffineMap.lineMap_apply_module', add_comm]
    set I := {t : ℝ | x + t • (y - x) ∈ Metric.ball x r}
    have hIo : IsOpen I := Metric.isOpen_ball.preimage (by fun_prop)
    have hIc : Convex ℝ I := by
      have := (convex_ball x r).affine_preimage (AffineMap.lineMap x y)
      rwa [hline] at this
    have hIΩ {t : ℝ} (ht : t ∈ I) : x + t • (y - x) ∈ Ω := hball ht
    have hφ := (TauCeti.convexOn_toReal hu hubot).comp_affineMap
      (AffineMap.lineMap x y)
    have hψ := (TauCeti.convexOn_toReal hv hvbot).comp_affineMap
      (AffineMap.lineMap x y)
    rw [hline] at hφ hψ
    have hφ := hφ.subset (fun t ht => huΩ _ (hIΩ ht)) hIc
    have hψ := hψ.subset (fun t ht => hvΩ _ (hIΩ ht)) hIc
    have hmid {a b c : ℝ} (ha : a ∈ I) (hc : c ∈ I) (hab : a < b) (hbc : b < c) :
        b ∈ I := hIc.ordConnected.out ha hc ⟨hab.le, hbc.le⟩
    have key := hφ.sub_eq_sub_of_slope_le hψ
      (fun a b c ha hc hab hbc => slope_le_slope_of_common_support_closure
        hΩ huc hvc hD' hcross_uv
        (hIΩ ha) (hIΩ (hmid ha hc hab hbc)) (hIΩ hc) hab hbc)
      (fun a b c ha hc hab hbc => slope_le_slope_of_common_support_closure
        hΩ hvc huc hD' hcross_vu
        (hIΩ ha) (hIΩ (hmid ha hc hab hbc)) (hIΩ hc) hab hbc)
      (s := 0) (t := 1) (by rw [hIo.interior_eq]; simpa [I] using hr)
      (by rw [hIo.interior_eq]; simpa [I, dist_eq_norm] using hy)
    simpa using key
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have hpre := isPreconnected_iff_preconnectedSpace.1 hΩc
  have hlc : IsLocallyConstant fun x : Ω => (u x).toReal - (v x).toReal :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (continuous_subtype_val.tendsto x).eventually (hloc x x.2)
  refine ⟨(u x₀).toReal - (v x₀).toReal, fun x hx => ?_⟩
  have hconst : (u x).toReal - (v x).toReal = (u x₀).toReal - (v x₀).toReal :=
    hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  dsimp only
  rw [← hconst]
  calc u x = ((v x).toReal + ((u x).toReal - (v x).toReal) : ℝ) := by
        rw [add_sub_cancel, EReal.coe_toReal (huΩ x hx) (hubot x)]
    _ = v x + ((u x).toReal - (v x).toReal : ℝ) := by
        rw [EReal.coe_add, EReal.coe_toReal (hvΩ x hx) (hvbot x)]



private theorem convex_epigraph_add_real {f : E → EReal} {q : E → ℝ}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hq : ConvexOn ℝ univ q) :
    Convex ℝ {p : E × ℝ | f p.1 + (q p.1 : EReal) ≤ p.2} := by
  intro x hx y hy a b ha hb hab
  change f x.1 + (q x.1 : EReal) ≤ (x.2 : EReal) at hx
  change f y.1 + (q y.1 : EReal) ≤ (y.2 : EReal) at hy
  have hx' : (x.1, x.2 - q x.1) ∈ {p : E × ℝ | f p.1 ≤ p.2} := by
    change f x.1 ≤ ((x.2 - q x.1 : ℝ) : EReal)
    simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub] using
      EReal.sub_le_sub hx (le_refl (q x.1 : EReal))
  have hy' : (y.1, y.2 - q y.1) ∈ {p : E × ℝ | f p.1 ≤ p.2} := by
    change f y.1 ≤ ((y.2 - q y.1 : ℝ) : EReal)
    simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub] using
      EReal.sub_le_sub hy (le_refl (q y.1 : EReal))
  have hf' := hf hx' hy' ha hb hab
  change f (a • x.1 + b • y.1) ≤
    ((a * (x.2 - q x.1) + b * (y.2 - q y.1) : ℝ) : EReal) at hf'
  have hq' := hq.2 (mem_univ x.1) (mem_univ y.1) ha hb hab
  change q (a • x.1 + b • y.1) ≤ a * q x.1 + b * q y.1 at hq'
  change f (a • x.1 + b • y.1) + (q (a • x.1 + b • y.1) : EReal) ≤
    ((a * x.2 + b * y.2 : ℝ) : EReal)
  refine (add_le_add hf' (EReal.coe_le_coe_iff.mpr hq')).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private theorem proper_add_real {X : Type*} {f : X → EReal} (hf : IsProper f) (q : X → ℝ) :
    IsProper (fun x ↦ f x + (q x : EReal)) := by
  obtain ⟨x, hx⟩ := hf.exists_ne_top
  exact ⟨fun y h ↦ (EReal.add_eq_bot_iff.mp h).elim (hf.ne_bot y) (EReal.coe_ne_bot _),
    x, EReal.add_ne_top hx (EReal.coe_ne_top _)⟩

/-! Affine perturbations are retained as an exported package because they transport the
proper closed convex hypotheses and the maximality conclusions used by the Banach theorem. -/

/-- Properness, epigraph convexity, lower semicontinuity, and graph form are preserved by adding a
continuous affine functional to a potential. -/
theorem dualSubdifferentialGraph_add_affine_preserves_characterization
    {f : E → EReal} (hf : IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (q : StrongDual ℝ E) (c : ℝ) :
    IsProper (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ∧
      Convex ℝ {z : E × ℝ | f z.1 + ((q z.1 + c : ℝ) : EReal) ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ∧
      dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal)) =
        {p : E × StrongDual ℝ E | (p.1, p.2 - q) ∈ dualSubdifferentialGraph f} := by
  have hq : Continuous (fun x : E ↦ q x + c) := q.continuous.add continuous_const
  have hqE : Continuous (fun x : E ↦ ((q x + c : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp hq
  refine ⟨proper_add_real hf (fun x ↦ q x + c), ?_, ?_,
    dualSubdifferentialGraph_add_affine f q c⟩
  · simpa only [evaluationPairing_apply] using
      (TauCeti.convex_epigraph_add_affine_iff (evaluationPairing E) q c).2 hfc
  · exact hfl.add' hqE.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- A continuous affine perturbation preserves both maximal cyclic monotonicity and maximal
evaluation-pairing monotonicity of a proper closed convex subdifferential graph. -/
theorem dualSubdifferentialGraph_add_affine_preserves_maximality
    [CompleteSpace E] {f : E → EReal} (hf : IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (q : StrongDual ℝ E) (c : ℝ) :
    IsMaximalCyclicallyMonotone
        (dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal))) ∧
      IsMaximalMonotoneRelation
        (dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal))) := by
  obtain ⟨hf', hfc', hfl', _⟩ :=
    dualSubdifferentialGraph_add_affine_preserves_characterization hf hfl hfc q c
  exact ⟨isMaximalCyclicallyMonotone_dualSubdifferential hf' hfl' hfc',
    isMaximalMonotoneRelation_dualSubdifferential hf' hfl' hfc'⟩

/-- The three proper closed convex hypotheses are equivalent before and after adding a finite
continuous affine function. -/
theorem dualSubdifferentialGraph_add_affine_iff_characterization
    {f : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    (IsProper f ∧ Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous f) ↔
    (IsProper (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ∧
      Convex ℝ {z : E × ℝ |
        f z.1 + ((q z.1 + c : ℝ) : EReal) ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ f x + ((q x + c : ℝ) : EReal))) := by
  constructor
  · rintro ⟨hf, hfc, hfl⟩
    obtain ⟨hf', hfc', hfl', _⟩ :=
      dualSubdifferentialGraph_add_affine_preserves_characterization hf hfl hfc q c
    exact ⟨hf', hfc', hfl'⟩
  · rintro ⟨hf, hfc, hfl⟩
    let g : E → EReal := fun x ↦ f x + ((q x + c : ℝ) : EReal)
    obtain ⟨hg, hgc, hgl, _⟩ :=
      dualSubdifferentialGraph_add_affine_preserves_characterization
        (f := g) hf hfl hfc (-q) (-c)
    have hcancel : (fun x : E ↦ g x + (((-q) x + -c : ℝ) : EReal)) = f := by
      funext x
      change f x + ((q x + c : ℝ) : EReal) +
        (((-q) x + -c : ℝ) : EReal) = f x
      have hreal : (-q) x + -c = -(q x + c) := by
        rw [show (-q) x = -(q x) by simp, neg_add]
      rw [hreal, EReal.coe_neg, add_assoc]
      have hzero : ((q x + c : ℝ) : EReal) + -((q x + c : ℝ) : EReal) = 0 := by
        rw [← EReal.coe_neg, ← EReal.coe_add]
        simp
      rw [hzero, add_zero]
    have hg' : IsProper (fun x : E ↦ g x + (((-q) x + -c : ℝ) : EReal)) := hg
    have hgc' : Convex ℝ {z : E × ℝ |
        (fun x : E ↦ g x + (((-q) x + -c : ℝ) : EReal)) z.1 ≤ (z.2 : EReal)} := hgc
    have hgl' : LowerSemicontinuous
        (fun x : E ↦ g x + (((-q) x + -c : ℝ) : EReal)) := hgl
    rw [hcancel] at hg' hgc' hgl'
    exact ⟨hg', hgc', hgl'⟩

private theorem conjugate_add_norm_sq_bounds {f : E → EReal}
    {a : StrongDual ℝ E} {b : ℝ} (ha : ∀ x, ((a x + b : ℝ) : EReal) ≤ f x)
    {y : StrongDual ℝ E} {N : ℝ} (hN : ‖y - a‖ ≤ N) :
    TauCeti.fenchelConjugate (evaluationPairing E) (fun x ↦ f x + (‖x‖ ^ 2 : ℝ)) y ≤
      ((N ^ 2 / 4 - b : ℝ) : EReal) := by
  apply TauCeti.fenchelConjugate_le
  intro x
  refine (EReal.sub_le_sub le_rfl (add_le_add (ha x) le_rfl)).trans ?_
  rw [evaluationPairing_apply, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hnorm : y x - a x ≤ N * ‖x‖ := by
    calc
      y x - a x = (y - a) x := by simp
      _ ≤ ‖y - a‖ * ‖x‖ := (le_abs_self _).trans ((y - a).le_opNorm x)
      _ ≤ N * ‖x‖ := mul_le_mul_of_nonneg_right hN (norm_nonneg x)
  nlinarith [sq_nonneg (‖x‖ - N / 2)]

private theorem conjugate_add_norm_sq_finite_continuous {f : E → EReal}
    (hf : IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    let F := TauCeti.fenchelConjugate (evaluationPairing E) (fun x ↦ f x + (‖x‖ ^ 2 : ℝ))
    (∀ y, F y ≠ ⊤) ∧ (∀ y, F y ≠ ⊥) ∧ Continuous (fun y ↦ (F y).toReal) := by
  let F := TauCeti.fenchelConjugate (evaluationPairing E) (fun x ↦ f x + (‖x‖ ^ 2 : ℝ))
  obtain ⟨x, hx⟩ := hf.exists_ne_top
  have ht : (((f x).toReal - 1 : ℝ) : EReal) < f x := by
    conv_rhs => rw [← EReal.coe_toReal hx (hf.ne_bot x)]
    exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
  obtain ⟨a, b, hminorant, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hf.ne_bot ht
  have htop (y : StrongDual ℝ E) : F y ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (conjugate_add_norm_sq_bounds hminorant (y := y) le_rfl)
  have hbot (y : StrongDual ℝ E) : F y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (evaluationPairing E)
      (EReal.add_ne_top hx (EReal.coe_ne_top _)) y
  refine ⟨htop, hbot, ?_⟩
  have hconvF : ConvexOn ℝ {y | F y ≠ ⊤} (fun y ↦ (F y).toReal) :=
    TauCeti.convexOn_toReal (f := F)
      (TauCeti.convex_epigraph_fenchelConjugate (evaluationPairing E)
        (fun x ↦ f x + (‖x‖ ^ 2 : ℝ))) hbot
  rw [show {y | F y ≠ ⊤} = univ from Set.eq_univ_of_forall htop] at hconvF
  have hbounded : ∃ x₀ ∈ (univ : Set (StrongDual ℝ E)),
      IsBoundedUnder (· ≤ ·) (𝓝 x₀) (fun y ↦ (F y).toReal) := by
    refine ⟨0, mem_univ _, BddAbove.isBoundedUnder
      (Metric.ball_mem_nhds (0 : StrongDual ℝ E) zero_lt_one) ?_⟩
    refine ⟨(1 + ‖a‖) ^ 2 / 4 - b, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hn : ‖y‖ ≤ 1 := by
      have hy' := (Metric.mem_ball.mp hy).le
      simpa only [dist_zero_right] using hy'
    have hN : ‖y - a‖ ≤ 1 + ‖a‖ := by
      calc
        ‖y - a‖ ≤ ‖y‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ 1 + ‖a‖ := by gcongr
    have h := conjugate_add_norm_sq_bounds hminorant hN
    change F y ≤ _ at h
    rwa [← EReal.coe_toReal (htop y) (hbot y), EReal.coe_le_coe_iff] at h
  have hcontOn : ContinuousOn (fun y ↦ (F y).toReal) univ :=
    ((hconvF.continuousOn_tfae isOpen_univ univ_nonempty).out 4 2).mp hbounded
  exact continuousOn_univ.mp hcontOn

private theorem near_dual_subgradient_of_finite_conjugate
    [CompleteSpace E] {f : E → EReal} (hf : IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {y : StrongDual ℝ E}
    (hy : TauCeti.fenchelConjugate (evaluationPairing E) f y ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : E) (w : StrongDual ℝ E), w ∈ TauCeti.subdifferential (evaluationPairing E) f x ∧
      ‖w - y‖ < δ := by
  let B := evaluationPairing E
  let s := (TauCeti.fenchelConjugate B f y).toReal
  obtain ⟨z, hz⟩ := hf.exists_ne_top
  have hs : (s : EReal) = TauCeti.fenchelConjugate B f y :=
    EReal.coe_toReal hy (TauCeti.fenchelConjugate_ne_bot B hz y)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have happrox : ((s - ε : ℝ) : EReal) < TauCeti.fenchelConjugate B f y := by
    rw [← hs, EReal.coe_lt_coe_iff]
    linarith
  rw [TauCeti.fenchelConjugate_apply, lt_iSup_iff] at happrox
  obtain ⟨x, hx⟩ := happrox
  have hxtop : f x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.sub_top] at hx
    exact not_lt_bot hx
  have hfx := EReal.coe_toReal hxtop (hf.ne_bot x)
  rw [← hfx, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx
  have heps : y ∈ TauCeti.epsSubdifferential B f ε x := by
    refine (TauCeti.mem_epsSubdifferential_iff_forall_sub_le B hfx.symm).mpr fun u ↦ ?_
    refine (TauCeti.sub_le_fenchelConjugate B f u y).trans ?_
    rw [← hs, EReal.coe_le_coe_iff]
    linarith
  have heps' : y ∈ TauCeti.epsSubdifferential (topDualPairing ℝ E).flip f ε x := by
    simpa only [B, TauCeti.mem_epsSubdifferential_iff, evaluationPairing_apply,
      LinearMap.flip_apply, topDualPairing_apply] using heps
  obtain ⟨x', w, -, hw, -, hnorm, -⟩ :=
    TauCeti.brondsted_rockafellar hf.toTauCeti hlsc hconv hε zero_lt_one heps'
  refine ⟨x', w, ?_, hnorm.trans_lt ?_⟩
  · simpa only [TauCeti.mem_subdifferential_iff, evaluationPairing_apply, LinearMap.flip_apply,
      topDualPairing_apply] using hw
  · simpa only [div_one, ε] using half_lt_self hδ

/-- A real Banach space's proper lower-semicontinuous convex potentials have equal continuous-dual
subdifferentials exactly when they differ by a real additive constant on the whole space.  No
additional subgradient-existence hypothesis on the effective domains is required.
Squared-norm regularization makes the dual potentials finite and continuous. The
Brøndsted--Rockafellar approximation and the continuous convex sum rule are the pinned
PaperLib revision `e40841e338ca701766205118b02a9f4339ceef94`, while the secant-slope
constancy theorem is `ConvexOn.sub_eq_sub_of_slope_le` from Tau Ceti revision
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const
    [CompleteSpace E] {f g : E → EReal}
    (hf : IsProper f) (hg : IsProper g)
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hfc : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hgc : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  refine ⟨fun hgraph ↦ ?_, ?_⟩
  swap
  · rintro ⟨c, rfl⟩
    exact dualSubdifferentialGraph_add_const g c
  let q (x : E) : ℝ := ‖x‖ ^ 2
  let f₁ (x : E) := f x + (q x : EReal)
  let g₁ (x : E) := g x + (q x : EReal)
  let B := evaluationPairing E
  let F := TauCeti.fenchelConjugate B f₁
  let G := TauCeti.fenchelConjugate B g₁
  have hqc : ConvexOn ℝ univ q := convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have hql : Continuous q := continuous_norm.pow 2
  have hplus {u : E → EReal} (hu : LowerSemicontinuous u) :
      LowerSemicontinuous (fun x ↦ u x + (q x : EReal)) :=
    hu.add' (continuous_coe_real_ereal.comp hql).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hf₁c := convex_epigraph_add_real hfc hqc
  have hg₁c := convex_epigraph_add_real hgc hqc
  obtain ⟨hFtop, hFbot, hFcont⟩ := conjugate_add_norm_sq_finite_continuous hf hfl hfc
  obtain ⟨hGtop, hGbot, hGcont⟩ := conjugate_add_norm_sq_finite_continuous hg hgl hgc
  have hsum (x : E) : TauCeti.subdifferential B f₁ x = TauCeti.subdifferential B g₁ x := by
    have h := subdifferential_eq_of_graph_eq hgraph x
    change TauCeti.subdifferential (evaluationPairing E) f₁ x =
      TauCeti.subdifferential (evaluationPairing E) g₁ x
    rw [evaluationPairing_eq_topDualPairing_flip_local] at h ⊢
    rw [TauCeti.subdifferential_add_coe_of_continuous hf.toTauCeti hfc hqc hql x,
      TauCeti.subdifferential_add_coe_of_continuous hg.toTauCeti hgc hqc hql x, h]
  have hd : (univ : Set (StrongDual ℝ E)) ⊆ closure {w | ∃ u : StrongDual ℝ (StrongDual ℝ E),
      u ∈ TauCeti.subdifferential (evaluationPairing (StrongDual ℝ E)) F w ∧
      u ∈ TauCeti.subdifferential (evaluationPairing (StrongDual ℝ E)) G w} := by
    intro y _
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨x, w, hw, hdist⟩ :=
      near_dual_subgradient_of_finite_conjugate (proper_add_real hf q)
        (hplus hfl) hf₁c (hFtop y) hδ
    have hdual {v : E → EReal} (hv : w ∈ TauCeti.subdifferential B v x) :
        NormedSpace.inclusionInDoubleDual ℝ E x ∈ TauCeti.subdifferential
          (evaluationPairing (StrongDual ℝ E)) (TauCeti.fenchelConjugate B v) w := by
      have hy := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential B hv
      simpa only [B, TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
        evaluationPairing_apply, NormedSpace.dual_def] using hy
    exact ⟨w, ⟨NormedSpace.inclusionInDoubleDual ℝ E x, hdual hw, hdual (hsum x ▸ hw)⟩,
      by rwa [dist_comm, dist_eq_norm]⟩
  obtain ⟨c, hc⟩ := exists_add_const_of_common_subgradient_closure
    isOpen_univ isPreconnected_univ
    (TauCeti.convex_epigraph_fenchelConjugate B f₁) hFbot
    (TauCeti.convex_epigraph_fenchelConjugate B g₁) hGbot
    (fun y _ ↦ hFtop y) (fun y _ ↦ hGtop y) hFcont.continuousOn hGcont.continuousOn hd
  have hFG : F = fun y ↦ G y + (c : EReal) := funext fun y ↦ hc (mem_univ y)
  have hbiconj {v : E → EReal} (hv : IsProper v) (hvl : LowerSemicontinuous v)
      (hvc : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) :
      TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B v) = v :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (fun a ↦ ⟨a, fun x ↦ by simp [B, evaluationPairing_apply]⟩) hvc hvl hv.ne_bot
  refine ⟨-c, funext fun x ↦ ?_⟩
  have he : f₁ x = g₁ x - (c : EReal) := calc
    f₁ x = TauCeti.fenchelConjugate B.flip F x :=
      (congrFun (hbiconj (proper_add_real hf q) (hplus hfl) hf₁c) x).symm
    _ = TauCeti.fenchelConjugate B.flip G x - (c : EReal) := by
      rw [hFG, TauCeti.fenchelConjugate_add_const]
    _ = g₁ x - (c : EReal) := by
      rw [hbiconj (proper_add_real hg q) (hplus hgl) hg₁c]
  change f x + (q x : EReal) = g x + (q x : EReal) - (c : EReal) at he
  rw [sub_eq_add_neg, add_right_comm, ← EReal.coe_neg] at he
  have hcancel := congrArg (fun r : EReal ↦ r - (q x : EReal)) he
  simpa only [EReal.add_sub_cancel_right] using hcancel

/-- A maximal cyclically monotone relation with a chosen graph point has exactly one proper
lower semicontinuous convex potential normalized to zero at that point. The finite-chain
construction realizes the normalization. -/
theorem IsMaximalCyclicallyMonotone.existsUnique_normalized_potential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] (hΓ : IsMaximalCyclicallyMonotone Γ)
    {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    ∃! f : E → EReal, IsProper f ∧
      Convex ℝ {z : E × ℝ | f z.1 ≤ z.2} ∧ LowerSemicontinuous f ∧
      Γ = dualSubdifferentialGraph f ∧ f p.1 = 0 := by
  let g := rockafellarDualPotential Γ p
  obtain ⟨hg', hgc, hgl, -, hg₀, -⟩ :=
    rockafellarDualPotential_is_normalized_least hΓ.1 hp
  have hg : IsProper g := isProper_iff.mpr hg'
  have hg₀' : g p.1 = 0 := by simpa [g] using hg₀
  have hgraph := hΓ.eq_rockafellarDualPotential hp
  refine ⟨g, ⟨hg, hgc, hgl, hgraph, hg₀'⟩, ?_⟩
  rintro f ⟨hf, hfc, hfl, heq, hf₀⟩
  obtain ⟨c, hc⟩ := (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg
    hfl hgl hfc hgc).mp (heq.symm.trans hgraph)
  have hc₀ := congrFun hc p.1
  rw [hf₀, hg₀', zero_add] at hc₀
  rw [hc, ← hc₀]
  exact funext fun x ↦ add_zero (g x)

/-- The chain formula reconstructs a proper lower semicontinuous convex Banach-space
potential from its whole subdifferential, with the value at the chosen base point subtracted.  No
additional subgradient-existence hypothesis on the effective domain is required. -/
theorem rockafellarDualPotential_subdifferentialGraph_eq_sub
    [CompleteSpace E] {f : E → EReal} (hf : IsProper f)
    (hfl : LowerSemicontinuous f) (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ z.2})
    {p : E × StrongDual ℝ E} (hp : p ∈ dualSubdifferentialGraph f) (x : E) :
    rockafellarDualPotential (dualSubdifferentialGraph f) p x = f x - f p.1 := by
  let Γ := dualSubdifferentialGraph f
  let g := rockafellarDualPotential Γ p
  have hΓ := isMaximalCyclicallyMonotone_dualSubdifferential hf hfl hfc
  have hg := isProper_iff.mpr (isProper_rockafellarDualPotential hΓ.1 hp)
  have hgc := convex_epigraph_rockafellarDualPotential Γ p
  have hgl := lowerSemicontinuous_rockafellarDualPotential Γ p
  obtain ⟨c, hc⟩ := (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg
    hfl hgl hfc hgc).mp (hΓ.eq_rockafellarDualPotential hp)
  have hbase : f p.1 = (c : EReal) := by
    simpa only [g, rockafellarDualPotential_self hΓ.1 hp, zero_add] using congrFun hc p.1
  rw [hbase, congrFun hc x, EReal.add_sub_cancel_right]

/-- A cyclic relation is maximal exactly when one of its normalized chain potentials presents the
whole relation as a subdifferential graph. -/
theorem isMaximalCyclicallyMonotone_iff_exists_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ p : E × StrongDual ℝ E, p ∈ Γ ∧
        Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  constructor
  · intro hΓ
    exact hΓ.exists_rockafellarDualPotential_graph_eq
  · rintro ⟨p, hp, hEq⟩
    have hΓ : IsCyclicallyMonotone Γ := by
      rw [hEq]
      exact dualSubdifferentialGraph_isCyclicallyMonotone _
    have hproper := isProper_iff.mpr (isProper_rockafellarDualPotential hΓ hp)
    have hconv := convex_epigraph_rockafellarDualPotential Γ p
    have hlsc := lowerSemicontinuous_rockafellarDualPotential Γ p
    have hmax := isMaximalCyclicallyMonotone_dualSubdifferential hproper hlsc hconv
    rw [hEq]
    exact hmax

/-- Theorem 3's maximal cyclic relation is maximal for the ordinary evaluation-pairing
monotonicity of Theorem 4. -/
theorem IsMaximalCyclicallyMonotone.isMaximalMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) : IsMaximalMonotoneRelation Γ := by
  obtain ⟨f, hf, hconv, hlsc, hEq⟩ :=
    hΓ.exists_proper_lsc_convex_subdifferential
  rw [hEq]
  exact isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv

/-- Theorem 3 in Fenchel--Young form. Maximal cyclic relations are exactly proper closed convex
subdifferential equality graphs written as Fenchel--Young equality sets. -/
theorem isMaximalCyclicallyMonotone_iff_exists_fenchelYoung_graph
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal, IsProper f ∧
        Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
        LowerSemicontinuous f ∧
        Γ = {p : E × StrongDual ℝ E |
          f p.1 + TauCeti.fenchelConjugate (evaluationPairing E) f p.2 =
            (p.2 p.1 : EReal)} := by
  rw [isMaximalCyclicallyMonotone_iff_exists_proper_lsc_convex_subdifferential]
  constructor
  · rintro ⟨f, hf, hconv, hlsc, hgraph⟩
    exact ⟨f, hf, hconv, hlsc, hgraph.trans (dualSubdifferentialGraph_eq_fenchelYoung f)⟩
  · rintro ⟨f, hf, hconv, hlsc, hgraph⟩
    exact ⟨f, hf, hconv, hlsc, hgraph.trans (dualSubdifferentialGraph_eq_fenchelYoung f).symm⟩

/-- The normalized chain potential is determined by any graph presentation.

This is the normalization identity in Rockafellar's 1966 construction, with the additive constant
fixed by `f p.1 = 0`. Maximal cyclic monotonicity is unnecessary once the graph equality is given,
because `rockafellarDualPotential_subdifferentialGraph_eq_sub` supplies the identity directly. -/
theorem rockafellarDualPotential_eq_of_graph_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    {p : E × StrongDual ℝ E} (hp : p ∈ Γ)
    {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hgraph : Γ = dualSubdifferentialGraph f)
    (hbase : f p.1 = 0) :
    rockafellarDualPotential Γ p = f := by
  funext x
  rw [hgraph]
  have hp' : p ∈ dualSubdifferentialGraph f := hgraph ▸ hp
  simpa only [hbase, sub_zero] using
    rockafellarDualPotential_subdifferentialGraph_eq_sub hf hlsc hconv hp' x

end UWCommons.RockafellarCyclicMonotonicity

/--
info: 'UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq

/--
info: 'UWCommons.RockafellarCyclicMonotonicity.dualSubdifferentialGraph_eq_iff_exists_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UWCommons.RockafellarCyclicMonotonicity.dualSubdifferentialGraph_eq_iff_exists_add_const

/--
info: 'UWCommons.RockafellarCyclicMonotonicity.isMaximalMonotoneRelation_dualSubdifferential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UWCommons.RockafellarCyclicMonotonicity.isMaximalMonotoneRelation_dualSubdifferential

/--
info: 'UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_dualSubdifferential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_dualSubdifferential

/--
info: 'UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotoneRelation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UWCommons.RockafellarCyclicMonotonicity.isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotoneRelation

/--
info: 'MonotoneOperator.isDualMaximalMonotone_subdifferential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MonotoneOperator.isDualMaximalMonotone_subdifferential
