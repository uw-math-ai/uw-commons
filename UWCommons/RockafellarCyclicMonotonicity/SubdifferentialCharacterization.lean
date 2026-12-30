module
import PaperLib.Analysis.Convex.ClosedHull
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Convex.Continuous
public import UWCommons.RockafellarCyclicMonotonicity.ContinuousDual
public import PaperLib.Optimization.MonotoneOperator.BanachSubdifferential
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

Rockafellar's 1970 Theorem A states that every proper lower semicontinuous convex
function on a real Banach space has a maximal monotone subdifferential. Theorem B
characterizes maximal cyclically monotone relations on the space and its
continuous dual as exactly these subdifferential graphs. The graph determines
the potential up to an additive real constant.

We use the negative evaluation cost and the chain potential from Tau Ceti
(revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`,
`TauCeti/MeasureTheory/OptimalTransport/CTransform/Rockafellar.lean`).
For graph statements of ordinary monotonicity we apply the canonical PaperLib
predicates to the fibers of the relation. PaperLib provides Theorem A in
`PaperLib/Optimization/MonotoneOperator/BanachSubdifferential.lean` and
`TauCeti.brondsted_rockafellar` in `PaperLib/Analysis/Convex/BrondstedRockafellar.lean`,
both at FormalPapers revision `e40841e338ca701766205118b02a9f4339ceef94`.
The proof of uniqueness uses squared-norm regularization, Brøndsted–Rockafellar
approximation, and Tau Ceti's `ConvexOn.sub_eq_sub_of_slope_le`. The corresponding
Hilbert-space characterization and uniqueness are in
`PaperLib/Optimization/MonotoneOperator/MaximalCyclicMonotone.lean` at the same
PaperLib revision.

* R. T. Rockafellar, [Characterization of the subdifferentials of convex functions](
  https://sites.math.washington.edu/~rtr/papers/rtr010-CharSubdiffConvexFn.pdf),
  Pacific J. Math. 17 (1966), 497–510.
* R. T. Rockafellar, [On the maximal monotonicity of subdifferential mappings](
  https://sites.math.washington.edu/~rtr/papers/rtr031-MaxMonoSubdiff.pdf),
  Pacific J. Math. 33 (1970), 209–216, Theorems A and B.

The complete source statement formalized by this module is the following. For every real normed
space `E` and relation `Γ ⊆ E × E*`, the finite-cycle inequality is equivalent to the existence
of a function `f : E → EReal` that never takes `⊥`, is finite somewhere, has convex real epigraph,
is lower semicontinuous, and satisfies `Γ ⊆ graph (∂ f)`. When `E` is Banach, a proper closed
convex `f` has a maximal dual-monotone subdifferential graph, and a relation is maximal cyclically
monotone exactly when it is `graph (∂ f)` for such an `f`. If two proper closed convex Banach
potentials have the same continuous-dual subdifferential graph, they differ by one finite real
additive constant. The total chain-potential definition accepts arbitrary `Γ` and base point `p`.
Its realization, properness, and normalization theorems require a cyclically monotone `Γ` and a
chosen graph point `p ∈ Γ`, while equality with the subdifferential graph also requires maximality.
-/

public section

open Set Filter Topology

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem evaluationPairing_eq_topDualPairing_flip_local :
    evaluationPairing E = (topDualPairing ℝ E).flip := by
  ext x y
  simp only [evaluationPairing_apply, LinearMap.flip_apply, topDualPairing_apply]

/-- The graph of the continuous-dual subdifferential of an extended-real potential.

The set comprehension keeps this module's public dependency at the Banach-space subdifferential
API instead of importing the Hilbert-space monotone-operator graph algebra. -/
def dualSubdifferentialGraph (f : E → EReal) : Set (E × StrongDual ℝ E) :=
  {p | p.2 ∈ TauCeti.subdifferential (evaluationPairing E) f p.1}

@[simp]
theorem mem_dualSubdifferentialGraph_iff {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      y ∈ TauCeti.subdifferential (evaluationPairing E) f x :=
  Iff.rfl

/-- Membership in the graph is exactly Rockafellar's continuous-dual subgradient inequality. -/
theorem mem_dualSubdifferentialGraph_iff_subgradient_inequality
    {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z, f x + (y (z - x) : EReal) ≤ f z :=
  mem_subdifferential_iff

/-- Maximality among cyclically monotone relations. -/
def IsMaximalCyclicallyMonotone (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  IsCyclicallyMonotone Γ ∧
    ∀ Γ' : Set (E × StrongDual ℝ E), IsCyclicallyMonotone Γ' → Γ ⊆ Γ' → Γ' ⊆ Γ

/-- The empty relation is not maximal because the singleton zero pair is a cyclically monotone
extension.  This is the non-vacuity fact used in the maximality part of Rockafellar's 1966
Theorem 3. -/
theorem not_isMaximalCyclicallyMonotone_empty :
    ¬ IsMaximalCyclicallyMonotone (∅ : Set (E × StrongDual ℝ E)) := by
  let q : E × StrongDual ℝ E := (0, 0)
  have hq : IsCyclicallyMonotone ({q} : Set (E × StrongDual ℝ E)) := by
    intro n x y hmem
    have hy (i : Fin (n + 1)) : y i = 0 := by
      have hi : (x i, y i) = q := Set.mem_singleton_iff.mp (hmem i)
      simpa [q] using congrArg Prod.snd hi
    simp [hy]
  intro hmax
  exact hmax.2 _ hq (Set.empty_subset ({q} : Set (E × StrongDual ℝ E)))
    (Set.mem_singleton q)

theorem IsMaximalCyclicallyMonotone.eq_of_cyclic_subset
    {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ)
    (hΔ : IsCyclicallyMonotone Δ) (hsub : Γ ⊆ Δ) : Γ = Δ := by
  exact Set.Subset.antisymm hsub (hΓ.2 Δ hΔ hsub)

theorem IsMaximalCyclicallyMonotone.not_strict_cyclic_extension
    {Γ Δ : Set (E × StrongDual ℝ E)}
    (hsub : Γ ⊆ Δ) (hne : Γ ≠ Δ) :
    ¬ Δ ⊆ Γ := by
  intro hback
  exact hne (Set.Subset.antisymm hsub hback)

theorem IsMaximalCyclicallyMonotone.isCyclicallyMonotone
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ) : IsCyclicallyMonotone Γ :=
  hΓ.1

theorem IsMaximalCyclicallyMonotone.subset_of_cyclic_extension
    {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ) (hΔ : IsCyclicallyMonotone Δ)
    (hsub : Γ ⊆ Δ) : Δ ⊆ Γ :=
  hΓ.2 Δ hΔ hsub

theorem isMaximalCyclicallyMonotone_iff_cyclic_and_no_extension
    {Γ : Set (E × StrongDual ℝ E)} :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧
        ∀ Δ : Set (E × StrongDual ℝ E), IsCyclicallyMonotone Δ →
          Γ ⊆ Δ → Δ ⊆ Γ := by
  rfl

/-- The total Rockafellar--Rüschendorf chain potential for a relation and a base point.
The definition accepts arbitrary `Γ` and `p`.  The sign converts the negative evaluation cost into
a convex potential.  Properness, normalization, and graph containment are established below under
cyclic monotonicity and the hypothesis `p ∈ Γ`; graph equality additionally uses maximality. -/
noncomputable def rockafellarDualPotential (Γ : Set (E × StrongDual ℝ E))
    (p : E × StrongDual ℝ E) : E → EReal :=
  fun x ↦ -TauCeti.rockafellarPotential
    (TauCeti.pairingCost (evaluationPairing E)) Γ p x

/-- Under cyclic monotonicity and a chosen graph point, the potential is normalized to zero at the
source coordinate of that point. -/
theorem rockafellarDualPotential_self
    {Γ : Set (E × StrongDual ℝ E)} {p : E × StrongDual ℝ E}
    (hΓ : IsCyclicallyMonotone Γ) (hp : p ∈ Γ) :
    rockafellarDualPotential Γ p p.1 = 0 := by
  have hΓ' := (isCyclicallyMonotone_iff_pairingCost Γ).mp hΓ
  simp only [rockafellarDualPotential, TauCeti.rockafellarPotential_self hΓ' hp, neg_zero]

/-- Every finite-cycle relation is contained in the subdifferential graph of its explicit
Rockafellar potential. -/
theorem isCyclicallyMonotone_subset_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    Γ ⊆ dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  have hΓ' := (isCyclicallyMonotone_iff_pairingCost Γ).mp hΓ
  have hsub := hΓ'.subset_cSuperdifferential_rockafellarPotential
    (c := TauCeti.pairingCost (evaluationPairing E)) (S := Γ) (p := p) hp
  intro q hq
  have hq' := hsub hq
  rw [TauCeti.cSuperdifferential_pairingCost] at hq'
  exact hq'

theorem IsCyclicallyMonotone.subset_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsCyclicallyMonotone Γ)
    {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    Γ ⊆ dualSubdifferentialGraph (rockafellarDualPotential Γ p) :=
  isCyclicallyMonotone_subset_rockafellarDualPotential hΓ hp

theorem IsCyclicallyMonotone.rockafellarDualPotential_self
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsCyclicallyMonotone Γ)
    {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    rockafellarDualPotential Γ p p.1 = 0 :=
  UWCommons.RockafellarCyclicMonotonicity.rockafellarDualPotential_self hΓ hp

/-- The explicit Rockafellar potential realizes a maximal cyclic relation exactly as its
continuous-dual subdifferential graph.  This is the continuous-dual specialization of the
maximality conclusion in Rockafellar's 1966 Theorem 3. -/
theorem IsMaximalCyclicallyMonotone.eq_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ)
    {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  have hsub := isCyclicallyMonotone_subset_rockafellarDualPotential hΓ.1 hp
  apply Set.Subset.antisymm hsub
  apply hΓ.2 _
  · exact (isCyclicallyMonotone_iff_pairingCost _).2
      (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E)
        (rockafellarDualPotential Γ p))
  · exact hsub

/-- The explicit potential is finite from below everywhere. -/
private theorem rockafellarDualPotential_ne_bot
    {Γ : Set (E × StrongDual ℝ E)} {p : E × StrongDual ℝ E}
    (hp : p ∈ Γ) (x : E) : rockafellarDualPotential Γ p x ≠ ⊥ := by
  intro hbot
  have hle := TauCeti.rockafellarPotential_le_sub
    (c := TauCeti.pairingCost (evaluationPairing E)) hp x
  have htop : TauCeti.rockafellarPotential
      (TauCeti.pairingCost (evaluationPairing E)) Γ p x = ⊤ := by
    have := hbot
    simpa only [rockafellarDualPotential, EReal.neg_eq_bot_iff] using this
  exact (ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))) htop

/-- The source's supremum formula for the chain potential, in the evaluation cost convention.
Every term uses a finite chain starting at the chosen graph point. -/
theorem rockafellarDualPotential_eq_iSup
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) (x : E) :
    rockafellarDualPotential Γ p x =
      ⨆ (n : ℕ) (w : Fin (n + 1) → E × StrongDual ℝ E) (_ : w 0 = p)
        (_ : ∀ i, w i ∈ Γ),
        ((-TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w x : ℝ) :
          EReal) := by
  apply le_antisymm
  · apply EReal.neg_le.mpr
    apply TauCeti.le_rockafellarPotential
    intro n w hw₀ hw
    apply EReal.neg_le.mp
    rw [← EReal.coe_neg]
    exact le_iSup_of_le n (le_iSup_of_le w (le_iSup_of_le hw₀ (le_iSup_of_le hw le_rfl)))
  · refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hw₀ ↦ iSup_le fun hw ↦ ?_
    rw [EReal.coe_neg, rockafellarDualPotential, EReal.neg_le_neg_iff]
    exact TauCeti.rockafellarPotential_le hw₀ hw x

private theorem neg_rockafellarChainValue_eq {n : ℕ}
    (w : Fin (n + 1) → E × StrongDual ℝ E) (x : E) :
    -TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w x =
      (w (Fin.last n)).2 x -
        TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w 0 := by
  simp only [TauCeti.rockafellarChainValue_def, TauCeti.pairingCost_apply,
    evaluationPairing_apply, map_zero, LinearMap.zero_apply, neg_zero, zero_add]
  ring

theorem rockafellarDualPotential_eq_iSup_affine
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) (x : E) :
    rockafellarDualPotential Γ p x =
      ⨆ (n : ℕ) (w : Fin (n + 1) → E × StrongDual ℝ E) (_ : w 0 = p)
        (_ : ∀ i, w i ∈ Γ),
        (((w (Fin.last n)).2 x -
          TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w 0 : ℝ) :
          EReal) := by
  rw [rockafellarDualPotential_eq_iSup]
  simp only [neg_rockafellarChainValue_eq]

/-- The chain potential is lower semicontinuous as a supremum of continuous affine functions. -/
theorem lowerSemicontinuous_rockafellarDualPotential
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) :
    LowerSemicontinuous (rockafellarDualPotential Γ p) := by
  simp only [funext (rockafellarDualPotential_eq_iSup Γ p)]
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun w ↦
    lowerSemicontinuous_iSup fun _ ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  simp only [neg_rockafellarChainValue_eq]
  exact (continuous_coe_real_ereal.comp
    ((w (Fin.last n)).2.continuous.sub continuous_const)).lowerSemicontinuous

/-- The real epigraph of the chain potential is the intersection of the half-spaces
given by the admissible chains. -/
theorem convex_epigraph_rockafellarDualPotential
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) :
    Convex ℝ {z : E × ℝ | rockafellarDualPotential Γ p z.1 ≤ z.2} := by
  let c := TauCeti.pairingCost (evaluationPairing E)
  let L (n : ℕ) (w : Fin (n + 1) → E × StrongDual ℝ E) : E × ℝ →ₗ[ℝ] ℝ :=
    (w (Fin.last n)).2.toLinearMap.comp (LinearMap.fst ℝ E ℝ) - LinearMap.snd ℝ E ℝ
  have hepi :
      {z : E × ℝ | rockafellarDualPotential Γ p z.1 ≤ z.2} =
        ⋂ (n : ℕ) (w : Fin (n + 1) → E × StrongDual ℝ E) (_ : w 0 = p)
            (_ : ∀ i, w i ∈ Γ),
            {z | L n w z ≤ TauCeti.rockafellarChainValue c w 0} := by
    ext z
    simp only [mem_ofPred_eq, rockafellarDualPotential_eq_iSup, iSup_le_iff,
      mem_iInter, EReal.coe_le_coe_iff, neg_rockafellarChainValue_eq, L, c, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      ContinuousLinearMap.coe_coe]
    exact forall_congr' fun n ↦ forall_congr' fun w ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ sub_le_comm
  rw [hepi]
  exact convex_iInter fun n ↦ convex_iInter fun w ↦ convex_iInter fun _ ↦
    convex_iInter fun _ ↦ convex_halfSpace_le (L n w).isLinear _

/-- The explicit graph-based chain potential is proper for a cyclically monotone relation. -/
theorem isProper_rockafellarDualPotential {Γ : Set (E × StrongDual ℝ E)}
    {p : E × StrongDual ℝ E} (hΓ : IsCyclicallyMonotone Γ) (hp : p ∈ Γ) :
    TauCeti.IsProper (rockafellarDualPotential Γ p) :=
  TauCeti.isProper_iff.mpr
    ⟨rockafellarDualPotential_ne_bot hp, ⟨p.1, by rw [rockafellarDualPotential_self hΓ hp]; simp⟩⟩


/-- Dual monotonicity of the fibers of a relation, using the evaluation pairing. -/
abbrev IsMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  MonotoneOperator.IsDualSetMonotone (fun x ↦ {y | (x, y) ∈ Γ})

/-- Maximal dual monotonicity of the fibers of a relation.
PaperLib's criterion tests every pair monotonically related to the graph. -/
abbrev IsMaximalMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  MonotoneOperator.IsDualMaximalMonotone (fun x ↦ {y | (x, y) ∈ Γ})

/-- Graph form of maximal dual monotonicity. The second clause is Rockafellar's explicit pairing
inequality for a point monotonically related to every point of the graph. -/
theorem isMaximalMonotoneRelation_iff_pairing {Γ : Set (E × StrongDual ℝ E)} :
    IsMaximalMonotoneRelation Γ ↔
      (∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
          (x₁, p₁) ∈ Γ → (x₂, p₂) ∈ Γ → 0 ≤ (p₂ - p₁) (x₂ - x₁)) ∧
        ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
          (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄,
            (y, q) ∈ Γ → 0 ≤ (q - p₀) (y - x₀)) →
            (x₀, p₀) ∈ Γ := by
  rfl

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

/-- The chain potential is bounded above by every convex potential whose subdifferential
contains the relation, after normalizing at a graph point. This is the direct telescoping
inequality behind Rockafellar's construction. -/
theorem rockafellarDualPotential_le_sub_of_subset
    {f : E → EReal} {Γ : Set (E × StrongDual ℝ E)} {p : E × StrongDual ℝ E}
    (hp : p ∈ Γ) (hsub : Γ ⊆ dualSubdifferentialGraph f) (x : E) :
    rockafellarDualPotential Γ p x ≤ f x - f p.1 := by
  have hp' := hsub hp
  have hfpbot : f p.1 ≠ ⊥ := (mem_subdifferential_iff.mp hp').1
  have hfptop : f p.1 ≠ ⊤ := (mem_subdifferential_iff.mp hp').2.1
  have hfxbot : f x ≠ ⊥ := (TauCeti.apply_ne_bot_of_mem_subdifferential _ hp') x
  by_cases hxtop : f x = ⊤
  · rw [hxtop, EReal.top_sub hfptop]
    exact le_top
  have heq : f x - f p.1 = -(f p.1 - f x) := by
    rw [EReal.neg_sub (Or.inl hfpbot) (Or.inl hfptop)]
    simp [sub_eq_add_neg, add_comm]
  rw [rockafellarDualPotential, heq, EReal.neg_le_neg_iff]
  apply TauCeti.le_rockafellarPotential
  intro n w hw0 hw
  have hwmem : ∀ i, w i ∈ dualSubdifferentialGraph f := fun i => hsub (hw i)
  have hchain : (f p.1).toReal - (f x).toReal ≤
      TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w x := by
    have hbot : ∀ i, f (w i).1 ≠ ⊥ := fun i =>
      TauCeti.apply_ne_bot_of_mem_subdifferential _ (hwmem i) (w i).1
    have htop : ∀ i, f (w i).1 ≠ ⊤ := fun i =>
      TauCeti.ne_top_of_mem_subdifferential _ (hwmem i)
    have hedge : ∀ i : Fin n,
        (f (w i.castSucc).1).toReal + (w i.castSucc).2 ((w i.succ).1 - (w i.castSucc).1) ≤
          (f (w i.succ).1).toReal := by
      intro i
      simpa only [evaluationPairing_apply] using
        (TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ (hwmem i.castSucc)
          (htop i.succ))
    have hlast : (f (w (Fin.last n)).1).toReal +
        (w (Fin.last n)).2 (x - (w (Fin.last n)).1) ≤ (f x).toReal := by
      simpa only [evaluationPairing_apply] using
        (TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ (hwmem (Fin.last n)) hxtop)
    rw [TauCeti.rockafellarChainValue_def]
    simp only [TauCeti.pairingCost_apply, evaluationPairing_apply]
    have hsum : (f p.1).toReal +
        ∑ i : Fin n, (w i.castSucc).2 ((w i.succ).1 - (w i.castSucc).1) ≤
        (f (w (Fin.last n)).1).toReal := by
      rw [← hw0]
      have hsumedge := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hedge i)
      rw [Finset.sum_add_distrib] at hsumedge
      have htel : (f (w 0).1).toReal +
          ∑ i : Fin n, (f (w i.succ).1).toReal =
          (∑ i : Fin n, (f (w i.castSucc).1).toReal) +
            (f (w (Fin.last n)).1).toReal := by
        calc
          (f (w 0).1).toReal + ∑ i : Fin n, (f (w i.succ).1).toReal =
              ∑ i : Fin (n + 1), (f (w i).1).toReal := by
                rw [Fin.sum_univ_succ]
          _ = (∑ i : Fin n, (f (w i.castSucc).1).toReal) +
              (f (w (Fin.last n)).1).toReal := by
                rw [Fin.sum_univ_castSucc]
      linarith
    have hval :
        -(w (Fin.last n)).2 x + ∑ i : Fin n, -(w i.castSucc).2 (w i.succ).1 -
            ∑ i : Fin (n + 1), -(w i).2 (w i).1 =
          (w (Fin.last n)).2 ((w (Fin.last n)).1 - x) +
            ∑ i : Fin n, (w i.castSucc).2 ((w i.castSucc).1 - (w i.succ).1) := by
      simp [sub_eq_add_neg, map_add, map_neg]
      rw [Fin.sum_univ_castSucc]
      rw [← Finset.sum_neg_distrib]
      simp only [Finset.sum_add_distrib]
      ring
    have hrev :
        ∑ i : Fin n, (w i.castSucc).2 ((w i.castSucc).1 - (w i.succ).1) =
          -(∑ i : Fin n, (w i.castSucc).2 ((w i.succ).1 - (w i.castSucc).1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [sub_eq_add_neg, map_add, map_neg]
    rw [hrev] at hval
    let S : ℝ := ∑ i : Fin n, (w i.castSucc).2 ((w i.succ).1 - (w i.castSucc).1)
    let L : ℝ := (w (Fin.last n)).2 (x - (w (Fin.last n)).1)
    have hcomb : (f p.1).toReal + S + L ≤ (f x).toReal := by
      dsimp [S, L]
      linarith [hsum, hlast]
    have hval' :
        -(w (Fin.last n)).2 x + ∑ i : Fin n, -(w i.castSucc).2 (w i.succ).1 -
            ∑ i : Fin (n + 1), -(w i).2 (w i).1 = -(S + L) := by
      rw [hval]
      have hLneg : (w (Fin.last n)).2 ((w (Fin.last n)).1 - x) = -L := by
        dsimp [L]
        rw [show (w (Fin.last n)).1 - x = -(x - (w (Fin.last n)).1) by module,
          map_neg]
      rw [hLneg]
      dsimp [S]
      ring
    rw [hval']
    linarith [hcomb]
  rw [← EReal.coe_toReal hxtop hfxbot, ← EReal.coe_toReal hfptop hfpbot, ← EReal.coe_sub]
  exact_mod_cast hchain


private theorem isCyclicallyMonotone_dualSubdifferentialGraph (f : E → EReal) :
    IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
  (isCyclicallyMonotone_iff_pairingCost _).2
    (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)

theorem dualSubdifferentialGraph_isCyclicallyMonotone (f : E → EReal) :
    IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
  isCyclicallyMonotone_dualSubdifferentialGraph f

private theorem IsMaximalCyclicallyMonotone.eq_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    Γ = dualSubdifferentialGraph f :=
  hsub.antisymm (hΓ.2 _ (isCyclicallyMonotone_dualSubdifferentialGraph f) hsub)

/-- Theorem A of Rockafellar (1970) in graph notation. The Banach-space proof is
`MonotoneOperator.isDualMaximalMonotone_subdifferential` in
`PaperLib/Optimization/MonotoneOperator/BanachSubdifferential.lean`, pinned at FormalPapers
revision `e40841e338ca701766205118b02a9f4339ceef94`. -/
theorem isMaximalMonotoneRelation_dualSubdifferential {f : E → EReal} [CompleteSpace E]
    (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalMonotoneRelation (dualSubdifferentialGraph f) := by
  change MonotoneOperator.IsDualMaximalMonotone
    (TauCeti.subdifferential (evaluationPairing E) f)
  rw [evaluationPairing_eq_topDualPairing_flip_local]
  exact MonotoneOperator.isDualMaximalMonotone_subdifferential hf hlsc hconv

theorem isMonotoneRelation_dualSubdifferential (f : E → EReal) :
    IsMonotoneRelation (dualSubdifferentialGraph f) := by
  change MonotoneOperator.IsDualSetMonotone
    (TauCeti.subdifferential (evaluationPairing E) f)
  rw [evaluationPairing_eq_topDualPairing_flip_local]
  exact MonotoneOperator.isDualSetMonotone_subdifferential f

private theorem eq_of_monotone_extension {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalMonotoneRelation Γ) (hΔ : IsMonotoneRelation Δ) (hsub : Γ ⊆ Δ) :
    Γ = Δ := by
  have hfibers := MonotoneOperator.IsDualMaximalMonotone.eq_of_subset hΓ hΔ
    (fun x _ hy ↦ hsub (a := (x, _)) hy)
  ext ⟨x, y⟩
  exact Set.ext_iff.mp (congrFun hfibers x) y

/-! The next characterization records maximality both as the pointwise pairing test used by
PaperLib and as the absence of a larger monotone graph. -/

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

/-- In graph inclusion form, Theorem A excludes every strict dual-monotone extension. -/
theorem isMaximalMonotoneRelation_dualSubdifferentialGraph_eq_of_subset
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : dualSubdifferentialGraph f ⊆ Γ)
    (hmono : IsMonotoneRelation Γ) :
    Γ = dualSubdifferentialGraph f :=
  (eq_of_monotone_extension
    (isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv) hmono hΓ).symm

/-- A maximal cyclically monotone relation on a real normed space is a subdifferential graph.
Existence follows from the containment direction of Rockafellar (1966), Theorem 1. -/
theorem IsMaximalCyclicallyMonotone.exists_proper_lsc_convex_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ f : E → EReal, TauCeti.IsProper f ∧
      Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
      Γ = dualSubdifferentialGraph f := by
  obtain ⟨f, hbot, htop, hconv, hlsc, hsub⟩ :=
    (isCyclicallyMonotone_iff_exists_subdifferential Γ).mp hΓ.1
  exact ⟨f, TauCeti.isProper_iff.mpr ⟨hbot, htop⟩, hconv, hlsc, hΓ.eq_subdifferential hsub⟩

/-- The subdifferential graph of a proper lower semicontinuous convex function on a real Banach
space is maximal cyclically monotone. This is the converse direction of the graph characterization
in Rockafellar (1970), Theorem B. -/
theorem isMaximalCyclicallyMonotone_dualSubdifferential
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalCyclicallyMonotone (dualSubdifferentialGraph f) := by
  refine ⟨isCyclicallyMonotone_dualSubdifferentialGraph f, fun Δ hΔ hsub ↦ ?_⟩
  exact (isMaximalMonotoneRelation_dualSubdifferentialGraph_eq_of_subset hf hlsc hconv
    hsub hΔ.isMonotoneRelation).subset

/-- Rockafellar (1970), Theorem B, graph characterization on a real Banach space. -/
theorem isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ = dualSubdifferentialGraph f := by
  constructor
  · intro hΓ
    obtain ⟨f, hf, hconv, hlsc, heq⟩ := hΓ.exists_proper_lsc_convex_subdifferential
    exact ⟨f, hf.ne_bot, hf.exists_ne_top, hconv, hlsc, heq⟩
  · rintro ⟨f, hbot, htop, hconv, hlsc, rfl⟩
    exact isMaximalCyclicallyMonotone_dualSubdifferential
      (TauCeti.isProper_iff.mpr ⟨hbot, htop⟩) hlsc hconv

/-- Corollary of Theorems A and B. A relation is maximal cyclically monotone exactly when
it is cyclically monotone and maximal for the ordinary dual monotonicity inequality. -/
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

theorem mem_dualSubdifferentialGraph_iff_fenchelYoung
    {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      f x + TauCeti.fenchelConjugate (evaluationPairing E) f y =
        (y x : EReal) := by
  change y ∈ TauCeti.subdifferential (evaluationPairing E) f x ↔ _
  simpa only [evaluationPairing_apply] using
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (B := evaluationPairing E) (f := f) (x := x) (y := y))

theorem dualSubdifferentialGraph_eq_fenchelYoung
    (f : E → EReal) :
    dualSubdifferentialGraph f =
      {p : E × StrongDual ℝ E |
        f p.1 + TauCeti.fenchelConjugate (evaluationPairing E) f p.2 =
          (p.2 p.1 : EReal)} := by
  ext ⟨x, y⟩
  exact mem_dualSubdifferentialGraph_iff_fenchelYoung

theorem fenchelYoung_le_of_proper
    {f : E → EReal} (hf : TauCeti.IsProper f) (x : E) (y : StrongDual ℝ E) :
    (y x : EReal) ≤ f x + TauCeti.fenchelConjugate (evaluationPairing E) f y := by
  obtain ⟨z, hz⟩ := hf.exists_ne_top
  simpa only [evaluationPairing_apply] using
    (TauCeti.le_add_fenchelConjugate (evaluationPairing E) (hf.ne_bot x)
      (TauCeti.fenchelConjugate_ne_bot (evaluationPairing E) hz y))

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

private theorem proper_add_real {X : Type*} {f : X → EReal} (hf : TauCeti.IsProper f) (q : X → ℝ) :
    TauCeti.IsProper (fun x ↦ f x + (q x : EReal)) := by
  obtain ⟨x, hx⟩ := hf.exists_ne_top
  exact TauCeti.isProper_iff.mpr
    ⟨fun y h ↦ (EReal.add_eq_bot_iff.mp h).elim (hf.ne_bot y) (EReal.coe_ne_bot _),
      x, EReal.add_ne_top hx (EReal.coe_ne_top _)⟩

theorem dualSubdifferentialGraph_add_affine_preserves_characterization
    {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (q : StrongDual ℝ E) (c : ℝ) :
    TauCeti.IsProper (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ∧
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

theorem isMaximalCyclicallyMonotone_dualSubdifferential_add_affine
    [CompleteSpace E] {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (q : StrongDual ℝ E) (c : ℝ) :
    IsMaximalCyclicallyMonotone
      (dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal))) := by
  apply isMaximalCyclicallyMonotone_dualSubdifferential
  · exact proper_add_real hf (fun x ↦ q x + c)
  · have hq : Continuous (fun x : E ↦ ((q x + c : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (q.continuous.add continuous_const)
    exact hfl.add' hq.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  · simpa only [evaluationPairing_apply] using
      (TauCeti.convex_epigraph_add_affine_iff (evaluationPairing E) q c).2 hfc

theorem isProper_iff_add_affine
    {f : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    TauCeti.IsProper (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ↔
      TauCeti.IsProper f := by
  constructor
  · intro hproper
    have hback := proper_add_real hproper (fun x : E ↦ -(q x + c))
    have heq : (fun x : E ↦ f x + ((q x + c : ℝ) : EReal) +
        ((-(q x + c) : ℝ) : EReal)) = f := by
      funext x
      rw [add_assoc, ← EReal.coe_add]
      simp
    rw [heq] at hback
    exact hback
  · intro hproper
    exact proper_add_real hproper (fun x ↦ q x + c)

theorem convex_epigraph_iff_add_affine
    {f : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    Convex ℝ {z : E × ℝ | f z.1 + ((q z.1 + c : ℝ) : EReal) ≤ (z.2 : EReal)} ↔
      Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
  simpa only [evaluationPairing_apply] using
    (TauCeti.convex_epigraph_add_affine_iff (evaluationPairing E) q c)

theorem lowerSemicontinuous_iff_add_affine
    {f : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    LowerSemicontinuous (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ↔
      LowerSemicontinuous f := by
  have ha : Continuous (fun x : E ↦ ((q x + c : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (q.continuous.add continuous_const)
  constructor
  · intro hsum
    have hneg : Continuous (fun x : E ↦ -((q x + c : ℝ) : EReal)) := ha.neg
    have hrecover := hsum.add' hneg.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    have heq : (fun x : E ↦ f x + ((q x + c : ℝ) : EReal) +
        -((q x + c : ℝ) : EReal)) = f := by
      funext x
      rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
      simp
    rw [heq] at hrecover
    exact hrecover
  · intro hf
    exact hf.add' ha.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

theorem characterization_iff_add_affine
    {f : E → EReal} (q : StrongDual ℝ E) (c : ℝ) :
    (TauCeti.IsProper f ∧ Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous f) ↔
    (TauCeti.IsProper (fun x ↦ f x + ((q x + c : ℝ) : EReal)) ∧
      Convex ℝ {z : E × ℝ |
        f z.1 + ((q z.1 + c : ℝ) : EReal) ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ f x + ((q x + c : ℝ) : EReal))) := by
  constructor
  · rintro ⟨hf, hfc, hfl⟩
    exact ⟨(isProper_iff_add_affine q c).2 hf,
      (convex_epigraph_iff_add_affine q c).2 hfc,
      (lowerSemicontinuous_iff_add_affine q c).2 hfl⟩
  · rintro ⟨hf, hfc, hfl⟩
    exact ⟨(isProper_iff_add_affine q c).1 hf,
      (convex_epigraph_iff_add_affine q c).1 hfc,
      (lowerSemicontinuous_iff_add_affine q c).1 hfl⟩

theorem isMaximalMonotoneRelation_dualSubdifferential_add_affine
    [CompleteSpace E] {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (q : StrongDual ℝ E) (c : ℝ) :
    IsMaximalMonotoneRelation
      (dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal))) := by
  apply isMaximalMonotoneRelation_dualSubdifferential
  · exact (isProper_iff_add_affine q c).2 hf
  · have hq : Continuous (fun x : E ↦ ((q x + c : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (q.continuous.add continuous_const)
    exact hfl.add' hq.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  · exact (convex_epigraph_iff_add_affine q c).mpr hfc

theorem isMaximalMonotoneRelation_dualSubdifferential_iff_pairing
    {f : E → EReal} :
    IsMaximalMonotoneRelation (dualSubdifferentialGraph f) ↔
      (∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
        (x₁, p₁) ∈ dualSubdifferentialGraph f →
        (x₂, p₂) ∈ dualSubdifferentialGraph f → 0 ≤ (p₂ - p₁) (x₂ - x₁)) ∧
      ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
        (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄,
          (y, q) ∈ dualSubdifferentialGraph f → 0 ≤ (q - p₀) (y - x₀)) →
          (x₀, p₀) ∈ dualSubdifferentialGraph f := by
  exact isMaximalMonotoneRelation_iff_pairing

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
    (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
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
    [CompleteSpace E] {f : E → EReal} (hf : TauCeti.IsProper f)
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
    TauCeti.brondsted_rockafellar hf hlsc hconv hε zero_lt_one heps'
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
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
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
    rw [TauCeti.subdifferential_add_coe_of_continuous hf hfc hqc hql x,
      TauCeti.subdifferential_add_coe_of_continuous hg hgc hqc hql x, h]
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
  have hbiconj {v : E → EReal} (hv : TauCeti.IsProper v) (hvl : LowerSemicontinuous v)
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
    ∃! f : E → EReal, TauCeti.IsProper f ∧
      Convex ℝ {z : E × ℝ | f z.1 ≤ z.2} ∧ LowerSemicontinuous f ∧
      Γ = dualSubdifferentialGraph f ∧ f p.1 = 0 := by
  let g := rockafellarDualPotential Γ p
  have hg := isProper_rockafellarDualPotential hΓ.1 hp
  have hgc := convex_epigraph_rockafellarDualPotential Γ p
  have hgl := lowerSemicontinuous_rockafellarDualPotential Γ p
  have hgraph := hΓ.eq_rockafellarDualPotential hp
  have hg₀ := rockafellarDualPotential_self hΓ.1 hp
  refine ⟨g, ⟨hg, hgc, hgl, hgraph, hg₀⟩, ?_⟩
  rintro f ⟨hf, hfc, hfl, heq, hf₀⟩
  obtain ⟨c, hc⟩ := (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg
    hfl hgl hfc hgc).mp (heq.symm.trans hgraph)
  have hc₀ := congrFun hc p.1
  rw [hf₀, hg₀, zero_add] at hc₀
  rw [hc, ← hc₀]
  exact funext fun x ↦ add_zero (g x)

/-- The chain formula reconstructs a proper lower semicontinuous convex Banach-space
potential from its whole subdifferential, with the value at the chosen base point subtracted.  No
additional subgradient-existence hypothesis on the effective domain is required. -/
theorem rockafellarDualPotential_subdifferentialGraph_eq_sub
    [CompleteSpace E] {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f) (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ z.2})
    {p : E × StrongDual ℝ E} (hp : p ∈ dualSubdifferentialGraph f) (x : E) :
    rockafellarDualPotential (dualSubdifferentialGraph f) p x = f x - f p.1 := by
  let Γ := dualSubdifferentialGraph f
  let g := rockafellarDualPotential Γ p
  have hΓ := isMaximalCyclicallyMonotone_dualSubdifferential hf hfl hfc
  have hg := isProper_rockafellarDualPotential hΓ.1 hp
  have hgc := convex_epigraph_rockafellarDualPotential Γ p
  have hgl := lowerSemicontinuous_rockafellarDualPotential Γ p
  obtain ⟨c, hc⟩ := (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg
    hfl hgl hfc hgc).mp (hΓ.eq_rockafellarDualPotential hp)
  have hbase : f p.1 = (c : EReal) := by
    simpa only [g, rockafellarDualPotential_self hΓ.1 hp, zero_add] using congrFun hc p.1
  rw [hbase, congrFun hc x, EReal.add_sub_cancel_right]

theorem rockafellarDualPotential_eq_subdifferentialGraph_sub
    [CompleteSpace E] {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    {p : E × StrongDual ℝ E} (hp : p ∈ dualSubdifferentialGraph f) :
    rockafellarDualPotential (dualSubdifferentialGraph f) p =
      fun x ↦ f x - f p.1 := by
  funext x
  exact rockafellarDualPotential_subdifferentialGraph_eq_sub hf hfl hfc hp x

theorem rockafellarDualPotential_ne_bot_of_cyclicallyMonotone
    {Γ : Set (E × StrongDual ℝ E)} {p : E × StrongDual ℝ E}
    (_hΓ : IsCyclicallyMonotone Γ) (hp : p ∈ Γ) (x : E) :
    rockafellarDualPotential Γ p x ≠ ⊥ := by
  exact rockafellarDualPotential_ne_bot hp x

/-! These public bundle theorems expose the construction and its two maximality interfaces without
requiring callers to unpack the individual construction lemmas. -/

theorem rockafellarDualPotential_is_normalized_least
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    TauCeti.IsProper (rockafellarDualPotential Γ p) ∧
      Convex ℝ {z : E × ℝ | rockafellarDualPotential Γ p z.1 ≤ z.2} ∧
      LowerSemicontinuous (rockafellarDualPotential Γ p) ∧
      Γ ⊆ dualSubdifferentialGraph (rockafellarDualPotential Γ p) ∧
      ∀ {f : E → EReal}, Γ ⊆ dualSubdifferentialGraph f →
        ∀ x, rockafellarDualPotential Γ p x ≤ f x - f p.1 := by
  refine ⟨isProper_rockafellarDualPotential hΓ hp,
    convex_epigraph_rockafellarDualPotential Γ p,
    lowerSemicontinuous_rockafellarDualPotential Γ p,
    isCyclicallyMonotone_subset_rockafellarDualPotential hΓ hp, ?_⟩
  intro f hsub x
  exact rockafellarDualPotential_le_sub_of_subset hp hsub x

theorem IsMaximalCyclicallyMonotone.exists_rockafellarDualPotential_graph_eq
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ p : E × StrongDual ℝ E, p ∈ Γ ∧
      Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  have hne : Γ.Nonempty := by
    by_contra hne
    have heq : Γ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    apply not_isMaximalCyclicallyMonotone_empty (E := E)
    simpa [heq] using hΓ
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hp, hΓ.eq_rockafellarDualPotential hp⟩

theorem isMaximalCyclicallyMonotone_iff_exists_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧
        ∃ p : E × StrongDual ℝ E, p ∈ Γ ∧
          Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  constructor
  · intro hΓ
    exact ⟨hΓ.1, hΓ.exists_rockafellarDualPotential_graph_eq⟩
  · rintro ⟨hΓ, ⟨p, hp, hEq⟩⟩
    have hproper := isProper_rockafellarDualPotential hΓ hp
    have hconv := convex_epigraph_rockafellarDualPotential Γ p
    have hlsc := lowerSemicontinuous_rockafellarDualPotential Γ p
    have hmax := isMaximalCyclicallyMonotone_dualSubdifferential hproper hlsc hconv
    rw [hEq]
    exact hmax

theorem IsMaximalCyclicallyMonotone.isMaximalMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) : IsMaximalMonotoneRelation Γ := by
  obtain ⟨f, hf, hconv, hlsc, hEq⟩ :=
    hΓ.exists_proper_lsc_convex_subdifferential
  rw [hEq]
  exact isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv

theorem isMaximalCyclicallyMonotone_iff_exists_proper_lsc_convex_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal, TauCeti.IsProper f ∧
        Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
        LowerSemicontinuous f ∧ Γ = dualSubdifferentialGraph f := by
  constructor
  · intro hΓ
    exact hΓ.exists_proper_lsc_convex_subdifferential
  · rintro ⟨f, hf, hconv, hlsc, hEq⟩
    rw [hEq]
    exact isMaximalCyclicallyMonotone_dualSubdifferential hf hlsc hconv

theorem isMaximalCyclicallyMonotone_iff_exists_fenchelYoung_graph
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal, TauCeti.IsProper f ∧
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

theorem IsMaximalCyclicallyMonotone.normalized_potential_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (_hΓ : IsMaximalCyclicallyMonotone Γ) {p : E × StrongDual ℝ E} (hp : p ∈ Γ)
    {f : E → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hgraph : Γ = dualSubdifferentialGraph f)
    (hbase : f p.1 = 0) :
    rockafellarDualPotential Γ p = f := by
  funext x
  rw [hgraph]
  have hp' : p ∈ dualSubdifferentialGraph f := hgraph ▸ hp
  simpa only [hbase, sub_zero] using
    rockafellarDualPotential_subdifferentialGraph_eq_sub hf hlsc hconv hp' x

theorem IsMaximalCyclicallyMonotone.exists_add_const_of_equal_graphs
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    {f g : E → EReal} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)})
    (hgc : Convex ℝ {z : E × ℝ | g z.1 ≤ (z.2 : EReal)})
    (hfgraph : Γ = dualSubdifferentialGraph f)
    (hggraph : Γ = dualSubdifferentialGraph g) :
    ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  apply (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg hfl hgl hfc hgc).mp
  rw [← hfgraph, ← hggraph]

theorem dualSubdifferentialGraph_add_const_preserves_characterization
    {f : E → EReal} (hf : TauCeti.IsProper f)
    (hfl : LowerSemicontinuous f)
    (hfc : Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)}) (c : ℝ) :
    TauCeti.IsProper (fun x ↦ f x + (c : EReal)) ∧
      Convex ℝ {z : E × ℝ | f z.1 + (c : EReal) ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ f x + (c : EReal)) ∧
      dualSubdifferentialGraph (fun x ↦ f x + (c : EReal)) =
        dualSubdifferentialGraph f := by
  have hconst : Continuous (fun _ : E => (c : EReal)) := continuous_const
  refine ⟨proper_add_real hf (fun _ ↦ c), ?_, ?_, dualSubdifferentialGraph_add_const f c⟩
  · exact convex_epigraph_add_real hfc (convexOn_const c convex_univ)
  · exact hfl.add' hconst.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

theorem IsCyclicallyMonotone.isMaximalCyclicallyMonotone_iff_eq_rockafellarDualPotential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsCyclicallyMonotone Γ) {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    IsMaximalCyclicallyMonotone Γ ↔
      Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  constructor
  · intro hmax
    exact hmax.eq_rockafellarDualPotential hp
  · intro hEq
    have hproper := isProper_rockafellarDualPotential hΓ hp
    have hconv := convex_epigraph_rockafellarDualPotential Γ p
    have hlsc := lowerSemicontinuous_rockafellarDualPotential Γ p
    have hmax := isMaximalCyclicallyMonotone_dualSubdifferential hproper hlsc hconv
    rw [hEq]
    exact hmax

theorem IsMaximalCyclicallyMonotone.exists_potential_unique_up_to_const
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ f : E → EReal,
      (TauCeti.IsProper f ∧ Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
        LowerSemicontinuous f ∧ Γ = dualSubdifferentialGraph f) ∧
      ∀ g : E → EReal,
        TauCeti.IsProper g → Convex ℝ {z : E × ℝ | g z.1 ≤ (z.2 : EReal)} →
        LowerSemicontinuous g → Γ = dualSubdifferentialGraph g →
        ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  obtain ⟨f, hf, hfc, hfl, hgraph⟩ :=
    hΓ.exists_proper_lsc_convex_subdifferential
  refine ⟨f, ⟨hf, hfc, hfl, hgraph⟩, ?_⟩
  intro g hg hgc hgl hgraphg
  apply (dualSubdifferentialGraph_eq_iff_exists_add_const hf hg hfl hgl hfc hgc).mp
  exact hgraph.symm.trans hgraphg

theorem isMaximalCyclicallyMonotone_iff_exists_normalized_potential
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ p : E × StrongDual ℝ E, p ∈ Γ ∧ ∃ f : E → EReal,
        TauCeti.IsProper f ∧ Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} ∧
        LowerSemicontinuous f ∧ Γ = dualSubdifferentialGraph f ∧ f p.1 = 0 := by
  constructor
  · intro hΓ
    obtain ⟨p, hp, hgraph⟩ := hΓ.exists_rockafellarDualPotential_graph_eq
    refine ⟨p, hp, rockafellarDualPotential Γ p,
      isProper_rockafellarDualPotential hΓ.1 hp,
      convex_epigraph_rockafellarDualPotential Γ p,
      lowerSemicontinuous_rockafellarDualPotential Γ p, hgraph, ?_⟩
    exact rockafellarDualPotential_self hΓ.1 hp
  · rintro ⟨p, hp, f, hf, hconv, hlsc, hgraph, -⟩
    rw [hgraph]
    exact isMaximalCyclicallyMonotone_dualSubdifferential hf hlsc hconv

theorem IsMaximalCyclicallyMonotone.pairing_maximality
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) :
    (∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
      (x₁, p₁) ∈ Γ → (x₂, p₂) ∈ Γ → 0 ≤ (p₂ - p₁) (x₂ - x₁)) ∧
      ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
        (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄,
          (y, q) ∈ Γ → 0 ≤ (q - p₀) (y - x₀)) → (x₀, p₀) ∈ Γ := by
  have hmax := hΓ.isMaximalMonotoneRelation
  exact (isMaximalMonotoneRelation_iff_pairing.mp hmax)

theorem IsMaximalCyclicallyMonotone.nonempty
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ) : Γ.Nonempty := by
  by_contra hne
  apply not_isMaximalCyclicallyMonotone_empty (E := E)
  simpa [Set.not_nonempty_iff_eq_empty.mp hne] using hΓ

end UWCommons.RockafellarCyclicMonotonicity
