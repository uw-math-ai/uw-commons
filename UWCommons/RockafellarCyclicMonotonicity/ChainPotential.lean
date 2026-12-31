module

public import UWCommons.RockafellarCyclicMonotonicity.ContinuousDual
import Mathlib.Analysis.Convex.Continuous
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Rockafellar chain potentials for continuous-dual cyclic monotonicity

This module contains the normed-space specialization of Rockafellar's finite-chain construction.
It deliberately has no dependency on the Banach maximal-monotonicity bridge, so callers that need
only the cyclic relation and its chain potential can import it independently.

The construction uses the negative evaluation cost from Tau Ceti. The potential is defined for an
arbitrary relation and base point. Its lower semicontinuity and convex epigraph hold for every
relation and base point. Its normalization, graph containment, properness, and least-potential
comparison require cyclic monotonicity and a chosen graph point. A maximal cyclically monotone
relation is then equal to the subdifferential graph of this potential.
-/

public section

open Set Filter Topology

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of the continuous-dual subdifferential of an extended-real potential.

The set comprehension keeps this module's public dependency at the continuous-dual subdifferential
API and avoids the Banach maximal-monotonicity graph algebra. By the defining equation, a graph
point `(x, y)` forces `f x ≠ ⊥` and `f x ≠ ⊤` through
`TauCeti.mem_subdifferential_iff`. -/
@[expose] def dualSubdifferentialGraph (f : E → EReal) : Set (E × StrongDual ℝ E) :=
  {p | p.2 ∈ TauCeti.subdifferential (evaluationPairing E) f p.1}

/-- Membership in `dualSubdifferentialGraph f` unfolds to membership of `y` in the
continuous-dual subdifferential at `x` for the evaluation pairing.  This definitional rewrite
exposes the Tau Ceti subdifferential API used by the chain-potential and maximality theorems. -/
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
@[expose] def IsMaximalCyclicallyMonotone (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  IsCyclicallyMonotone Γ ∧
    ∀ Γ' : Set (E × StrongDual ℝ E), IsCyclicallyMonotone Γ' → Γ ⊆ Γ' → Γ' ⊆ Γ

/-- The empty relation is not maximal because the singleton zero pair is a cyclically monotone
extension.  This is the non-vacuity fact used in the maximality part of Rockafellar's 1966
Theorem 3. -/
theorem not_isMaximalCyclicallyMonotone_empty :
    ¬ IsMaximalCyclicallyMonotone (∅ : Set (E × StrongDual ℝ E)) := by
  let q : E × StrongDual ℝ E := (0, 0)
  intro hmax
  exact hmax.2 _ (isCyclicallyMonotone_singleton q)
    (Set.empty_subset ({q} : Set (E × StrongDual ℝ E)))
    (Set.mem_singleton q)

/-! The relation-level maximality predicate above is stated for a real normed space and its
continuous dual, with no completeness assumption. PaperLib's
`MonotoneOperator.IsMaximalCyclicallyMonotone` is an inner-product-space predicate, so its
`eq_of_subset` and `graph_nonempty` theorems cannot be used for an arbitrary dual pair.
`SubdifferentialCharacterization.lean` adapts relations to PaperLib's monotonicity predicates
through its `relationFibers` definition. The nonemptiness fact here mirrors PaperLib's
`graph_nonempty` API for this dual-pair relation. -/

/-- A maximal cyclically monotone relation is nonempty. This supplies the graph point
needed to instantiate `exists_rockafellarDualPotential_graph_eq`. -/
theorem IsMaximalCyclicallyMonotone.graph_nonempty
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    Γ.Nonempty := by
  by_contra hne
  apply not_isMaximalCyclicallyMonotone_empty (E := E)
  simpa [Set.not_nonempty_iff_eq_empty.mp hne] using hΓ

/-- The total Rockafellar--Rüschendorf chain potential for a relation and a base point.
The definition accepts arbitrary `Γ` and `p`.  The sign converts the negative evaluation cost into
a convex potential.  Properness, normalization, and graph containment are established below under
cyclic monotonicity and the hypothesis `p ∈ Γ`; graph equality additionally uses maximality. -/
noncomputable def rockafellarDualPotential (Γ : Set (E × StrongDual ℝ E))
    (p : E × StrongDual ℝ E) : E → EReal :=
  fun x ↦ -TauCeti.rockafellarPotential
    (TauCeti.pairingCost (evaluationPairing E)) Γ p x

/-- A finite chain of points in `Γ` starting at `p`.

The subtype packages the two admissibility conditions with the chain itself.  It is used as the
index of the public supremum formulas below, so callers never need to supply proof-valued indices
for the same chain. -/
@[expose] def RockafellarFiniteChain (Γ : Set (E × StrongDual ℝ E))
    (p : E × StrongDual ℝ E) (n : ℕ) :=
  {w : Fin (n + 1) → E × StrongDual ℝ E // w 0 = p ∧ ∀ i, w i ∈ Γ}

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
      ⨆ (n : ℕ) (w : RockafellarFiniteChain Γ p n),
        ((-TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w.1 x : ℝ) :
          EReal) := by
  apply le_antisymm
  · apply EReal.neg_le.mpr
    apply TauCeti.le_rockafellarPotential
    intro n w hw₀ hw
    apply EReal.neg_le.mp
    rw [← EReal.coe_neg]
    exact le_iSup_of_le n (le_iSup_of_le ⟨w, hw₀, hw⟩ le_rfl)
  · refine iSup_le fun n ↦ iSup_le fun w ↦ ?_
    rcases w with ⟨w, hw₀, hw⟩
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

/-- For a real normed space `E`, any relation, base point, and evaluation point, the chain
potential is the supremum over all finite chains starting at the base point and lying in the
relation. Each term is the affine functional given by the terminal dual vector evaluated at `x`,
minus the chain value at zero under
the negative evaluation cost convention. This is the affine expansion of
`rockafellarDualPotential_eq_iSup`. -/
theorem rockafellarDualPotential_eq_iSup_affine
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) (x : E) :
    rockafellarDualPotential Γ p x =
      ⨆ (n : ℕ) (w : RockafellarFiniteChain Γ p n),
        (((w.1 (Fin.last n)).2 x -
          TauCeti.rockafellarChainValue (TauCeti.pairingCost (evaluationPairing E)) w.1 0 : ℝ) :
          EReal) := by
  rw [rockafellarDualPotential_eq_iSup]
  simp only [neg_rockafellarChainValue_eq]

/-- The chain potential is lower semicontinuous as a supremum of continuous affine functions. -/
theorem lowerSemicontinuous_rockafellarDualPotential
    (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) :
    LowerSemicontinuous (rockafellarDualPotential Γ p) := by
  simp only [funext (rockafellarDualPotential_eq_iSup Γ p)]
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun w ↦ ?_
  simp only [neg_rockafellarChainValue_eq]
  exact (continuous_coe_real_ereal.comp
    ((w.1 (Fin.last n)).2.continuous.sub continuous_const)).lowerSemicontinuous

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
        ⋂ (n : ℕ) (w : RockafellarFiniteChain Γ p n),
            {z | L n w.1 z ≤ TauCeti.rockafellarChainValue c w.1 0} := by
    ext z
    simp only [mem_ofPred_eq, rockafellarDualPotential_eq_iSup, iSup_le_iff,
      mem_iInter, EReal.coe_le_coe_iff, neg_rockafellarChainValue_eq, L, c, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      ContinuousLinearMap.coe_coe]
    exact forall_congr' fun n ↦ forall_congr' fun w ↦ sub_le_comm
  rw [hepi]
  exact convex_iInter fun n ↦ convex_iInter fun w ↦
    convex_halfSpace_le (L n w.1).isLinear _

/-- The explicit graph-based chain potential is proper for a cyclically monotone relation. -/
theorem isProper_rockafellarDualPotential {Γ : Set (E × StrongDual ℝ E)}
    {p : E × StrongDual ℝ E} (hΓ : IsCyclicallyMonotone Γ) (hp : p ∈ Γ) :
    (∀ x, rockafellarDualPotential Γ p x ≠ ⊥) ∧
      ∃ x, rockafellarDualPotential Γ p x ≠ ⊤ := by
  refine ⟨rockafellarDualPotential_ne_bot hp, ?_⟩
  exact ⟨p.1, by rw [rockafellarDualPotential_self hΓ hp]; simp⟩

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

/-- This bundle exposes the chain construction and its least normalized potential. Although the
comparison function `f` is arbitrary, `hsub hp` puts the chosen base point in its subdifferential
graph, so the normalization subtraction is finite at that point. -/
theorem rockafellarDualPotential_is_normalized_least
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) {p : E × StrongDual ℝ E} (hp : p ∈ Γ) :
    ((∀ x, rockafellarDualPotential Γ p x ≠ ⊥) ∧
      ∃ x, rockafellarDualPotential Γ p x ≠ ⊤) ∧
      Convex ℝ {z : E × ℝ | rockafellarDualPotential Γ p z.1 ≤ z.2} ∧
      LowerSemicontinuous (rockafellarDualPotential Γ p) ∧
      Γ ⊆ dualSubdifferentialGraph (rockafellarDualPotential Γ p) ∧
      rockafellarDualPotential Γ p p.1 = 0 ∧
      ∀ {f : E → EReal}, Γ ⊆ dualSubdifferentialGraph f →
        ∀ x, rockafellarDualPotential Γ p x ≤ f x - f p.1 := by
  refine ⟨isProper_rockafellarDualPotential hΓ hp,
    convex_epigraph_rockafellarDualPotential Γ p,
    lowerSemicontinuous_rockafellarDualPotential Γ p,
    isCyclicallyMonotone_subset_rockafellarDualPotential hΓ hp, ?_⟩
  refine ⟨rockafellarDualPotential_self hΓ hp, ?_⟩
  intro f hsub x
  exact rockafellarDualPotential_le_sub_of_subset hp hsub x

/-- A maximal cyclic relation has a graph point whose normalized chain potential presents the whole
relation as a subdifferential graph. -/
theorem IsMaximalCyclicallyMonotone.exists_rockafellarDualPotential_graph_eq
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ p : E × StrongDual ℝ E, p ∈ Γ ∧
      Γ = dualSubdifferentialGraph (rockafellarDualPotential Γ p) := by
  have hne := hΓ.graph_nonempty
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hp, hΓ.eq_rockafellarDualPotential hp⟩


/-- Every continuous-dual subdifferential graph is cyclically monotone for the evaluation pairing.
The proof transports Tau Ceti's pairing-cost cyclic-monotonicity theorem through the bridge that
identifies the finite-cycle inequality with the negative evaluation cost. -/
theorem dualSubdifferentialGraph_isCyclicallyMonotone (f : E → EReal) :
    IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
  (isCyclicallyMonotone_iff_pairingCost _).2
    (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)

end UWCommons.RockafellarCyclicMonotonicity
