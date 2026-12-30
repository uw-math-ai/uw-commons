module
import PaperLib.Analysis.Convex.ClosedHull
import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Convex.Continuous
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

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
baseline theorem in `ContinuousDual.lean` includes the empty relation.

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
additive constant. The chain potential realizes the relation, is proper, lower semicontinuous,
and convex, and is normalized to zero at its chosen graph point.
-/

public section

open Set Filter Topology

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of the continuous-dual subdifferential of an extended-real potential. -/
def dualSubdifferentialGraph (f : E → EReal) : Set (E × StrongDual ℝ E) :=
  MonotoneOperator.graph (TauCeti.subdifferential (evaluationPairing E) f)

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

/-- The explicit Rockafellar--Rüschendorf potential attached to a nonempty relation and a
base graph point.  The sign converts the negative evaluation cost into a convex potential. -/
noncomputable def rockafellarDualPotential (Γ : Set (E × StrongDual ℝ E))
    (p : E × StrongDual ℝ E) : E → EReal :=
  fun x ↦ -TauCeti.rockafellarPotential
    (TauCeti.pairingCost (evaluationPairing E)) Γ p x

/-- The explicit potential is normalized to zero at the source coordinate of its base point. -/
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
continuous-dual subdifferential graph. -/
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

private theorem IsMaximalCyclicallyMonotone.eq_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    Γ = dualSubdifferentialGraph f :=
  hsub.antisymm (hΓ.2 _ (isCyclicallyMonotone_dualSubdifferentialGraph f) hsub)

/-- Theorem A of Rockafellar (1970) in graph notation. The Banach-space proof is
`MonotoneOperator.isDualMaximalMonotone_subdifferential` in pinned PaperLib. -/
theorem isMaximalMonotoneRelation_dualSubdifferential {f : E → EReal} [CompleteSpace E]
    (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalMonotoneRelation (dualSubdifferentialGraph f) := by
  change MonotoneOperator.IsDualMaximalMonotone
    (TauCeti.subdifferential (evaluationPairing E) f)
  rw [evaluationPairing_eq_topDualPairing_flip]
  exact MonotoneOperator.isDualMaximalMonotone_subdifferential hf hlsc hconv

private theorem eq_of_monotone_extension {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalMonotoneRelation Γ) (hΔ : IsMonotoneRelation Δ) (hsub : Γ ⊆ Δ) :
    Γ = Δ := by
  have hfibers := MonotoneOperator.IsDualMaximalMonotone.eq_of_subset hΓ hΔ
    (fun x _ hy ↦ hsub (a := (x, _)) hy)
  ext ⟨x, y⟩
  exact Set.ext_iff.mp (congrFun hfibers x) y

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

/-- Adding a finite constant leaves the continuous-dual subdifferential graph unchanged. -/
theorem dualSubdifferentialGraph_add_const (f : E → EReal) (c : ℝ) :
    dualSubdifferentialGraph (fun x ↦ f x + (c : EReal)) = dualSubdifferentialGraph f := by
  ext ⟨x, y⟩
  change y ∈ TauCeti.subdifferential (evaluationPairing E)
      (fun x ↦ f x + (c : EReal)) x ↔
    y ∈ TauCeti.subdifferential (evaluationPairing E) f x
  simpa only [map_zero, zero_add, sub_zero] using
    (TauCeti.mem_subdifferential_add_affine_iff (evaluationPairing E) (f := f)
      (x := x) (y := y) 0 c)

private theorem subdifferential_eq_of_graph_eq {f g : E → EReal}
    (h : dualSubdifferentialGraph f = dualSubdifferentialGraph g) (x : E) :
    TauCeti.subdifferential (evaluationPairing E) f x =
      TauCeti.subdifferential (evaluationPairing E) g x :=
  Set.ext fun y ↦ Set.ext_iff.mp h (x, y)

private theorem slope_le_slope_of_common_subgradient_closure
    {u v : E → EReal} {Ω : Set E}
    (_hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (_hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥)
    (hΩ : IsOpen Ω) (huΩ : ∀ x ∈ Ω, u x ≠ ⊤) (hvΩ : ∀ x ∈ Ω, v x ≠ ⊤)
    (huc : ContinuousOn (fun x => (u x).toReal) Ω)
    (hvc : ContinuousOn (fun x => (v x).toReal) Ω)
    (hD : Ω ⊆ closure {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z})
    {x h : E} {a b c : ℝ} (ha : x + a • h ∈ Ω) (hb : x + b • h ∈ Ω)
    (hc : x + c • h ∈ Ω) (hab : a < b) (hbc : b < c) :
    slope (fun t => (u (x + t • h)).toReal) a b ≤
      slope (fun t => (v (x + t • h)).toReal) b c := by
  have hleft (w : E → EReal) (hwbot : ∀ x, w x ≠ ⊥)
      {z k : E} {a b : ℝ} (hab : a < b)
      {y : StrongDual ℝ E}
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
  have hright (w : E → EReal) (hwbot : ∀ x, w x ≠ ⊥)
      {z k : E} {a b : ℝ} (hab : a < b)
      {y : StrongDual ℝ E}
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
  have hD' : Ω ⊆ closure {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z} := hD
  have hc' := mem_closure_iff_nhdsWithin_neBot.mp (hD' hb)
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
  let S : Set E := {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z}
  have hfilter : 𝓝[S] (x + b • h) ≤ 𝓝 (x + b • h) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hF.mono_left hfilter)
    (hG.mono_left hfilter) ?_
  have hself : ∀ᶠ z in (𝓝[ {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z} ] (x + b • h)),
      z ∈ {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) u z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) v z} :=
    self_mem_nhdsWithin
  filter_upwards [hself, (hmemΩ' ha).filter_mono hfilter,
    (hmemΩ' hb).filter_mono hfilter, (hmemΩ' hc).filter_mono hfilter] with z ⟨y, hyu, hyv⟩ hza hzb hzc
  have hyu' : y ∈ TauCeti.subdifferential (evaluationPairing E) u
      (z - b • h + b • h) := by simpa only [sub_add_cancel] using hyu
  have hyv' : y ∈ TauCeti.subdifferential (evaluationPairing E) v
      (z - b • h + b • h) := by simpa only [sub_add_cancel] using hyv
  have hza' : u (z - b • h + a • h) ≠ ⊤ := huΩ _ hza
  have hzb' : u (z - b • h + b • h) ≠ ⊤ := huΩ _ hzb
  have hzb'' : v (z - b • h + b • h) ≠ ⊤ := hvΩ _ hzb
  have hzc' : v (z - b • h + c • h) ≠ ⊤ := hvΩ _ hzc

  exact (hleft u hubot (z := z - b • h) (k := h) hab hyu' hza' hzb').trans
    (hright v hvbot (z := z - b • h) (k := h) hbc hyv' hzb'' hzc')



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
      (fun a b c ha hc hab hbc => slope_le_slope_of_common_subgradient_closure
        hu hubot hv hvbot hΩ huΩ hvΩ huc hvc hD
        (hIΩ ha) (hIΩ (hmid ha hc hab hbc)) (hIΩ hc) hab hbc)
      (fun a b c ha hc hab hbc => slope_le_slope_of_common_subgradient_closure
        hv hvbot hu hubot hΩ hvΩ huΩ hvc huc (by
          simpa only [and_comm] using hD)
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
subdifferentials exactly when they differ by a real additive constant on the whole space.
Squared-norm regularization makes the dual potentials finite and continuous. The
Brøndsted--Rockafellar approximation and the continuous convex sum rule are the pinned
PaperLib revision `e40841e338ca701766205118b02a9f4339ceef94`, while the secant-slope
constancy theorem is `ConvexOn.sub_eq_sub_of_slope_le` from Tau Ceti revision
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. The declaration has axioms
`[propext, Classical.choice, Quot.sound]`. -/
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
    simp only [B, evaluationPairing_eq_topDualPairing_flip] at h ⊢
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

/-- **Full-domain uniqueness from everywhere nonempty subdifferentials.** If two proper convex
potentials on a real normed space have the same continuous-dual subdifferential graph, and the
subdifferential of the first potential is nonempty at every point, then the potentials differ by a
finite additive constant. The proof compares one-dimensional secant slopes on every affine line.
This is the full-domain specialization of the unrestricted Banach theorem above. -/
private theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_subdifferential_nonempty
    {f g : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hdom : ∀ x, (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  constructor
  · intro hgraph
    have hf_bot : ∀ x, f x ≠ ⊥ := hf_prop.ne_bot
    have hg_bot : ∀ x, g x ≠ ⊥ := hg_prop.ne_bot
    have hf_top : ∀ x, f x ≠ ⊤ := by
      intro x
      obtain ⟨y, hy⟩ := hdom x
      exact TauCeti.ne_top_of_mem_subdifferential (evaluationPairing E) hy
    have hg_top : ∀ x, g x ≠ ⊤ := by
      intro x
      obtain ⟨y, hy⟩ := hdom x
      have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g x := by
        have hp : (x, y) ∈ dualSubdifferentialGraph f := hy
        have hp' : (x, y) ∈ dualSubdifferentialGraph g := hgraph ▸ hp
        exact hp'
      exact TauCeti.ne_top_of_mem_subdifferential (evaluationPairing E) hy'
    have hline_conv (u : E → EReal) (hbot : ∀ x, u x ≠ ⊥)
        (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ (p.2 : EReal)})
        (htop : ∀ x, u x ≠ ⊤) (x h : E) :
        ConvexOn ℝ Set.univ (fun t : ℝ => (u (x + t • h)).toReal) := by
      have hu : ConvexOn ℝ Set.univ (fun z : E => (u z).toReal) := by
        have h := TauCeti.convexOn_toReal hconv hbot
        have hdom' : {z : E | u z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall htop
        rw [hdom'] at h
        simpa using h
      refine ⟨convex_univ, ?_⟩
      intro a ha b hb α β hα hβ hab
      have hc := hu.2 (mem_univ (x + a • h)) (mem_univ (x + b • h)) hα hβ hab
      have harg : α • (x + a • h) + β • (x + b • h) =
          x + (α * a + β * b) • h := by
        calc
          α • (x + a • h) + β • (x + b • h) =
              (α + β) • x + (α * a + β * b) • h := by
                simp only [smul_add]
                module
          _ = x + (α * a + β * b) • h := by rw [hab, one_smul]
      rw [harg] at hc
      simpa only [smul_eq_mul] using hc
    have hleft (u : E → EReal) (hu_bot : ∀ x, u x ≠ ⊥)
        (hu_top : ∀ x, u x ≠ ⊤) {x h : E} {a b : ℝ} (hab : a < b)
        {y : StrongDual ℝ E}
        (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) u (x + b • h)) :
        slope (fun t => (u (x + t • h)).toReal) a b ≤ y h := by
      have hsub := (TauCeti.mem_subdifferential_iff (evaluationPairing E)).mp hy
      have hval := hsub.2.2 (x + a • h)
      rw [show u (x + b • h) = ((u (x + b • h)).toReal : EReal) from
          (EReal.coe_toReal (hu_top _) (hu_bot _)).symm,
        show u (x + a • h) = ((u (x + a • h)).toReal : EReal) from
          (EReal.coe_toReal (hu_top _) (hu_bot _)).symm] at hval
      have hreal : (u (x + b • h)).toReal + y ((x + a • h) - (x + b • h)) ≤
          (u (x + a • h)).toReal := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hval
        simpa only [evaluationPairing_apply, EReal.toReal_coe] using hval
      rw [slope_def_field]
      have hmap : y ((x + a • h) - (x + b • h)) = (a - b) * y h := by
        rw [show (x + a • h) - (x + b • h) = (a - b) • h by module]
        simp [smul_eq_mul]
      rw [hmap] at hreal
      apply (div_le_iff₀ (sub_pos.mpr hab)).2
      linarith
    have hright (u : E → EReal) (hu_bot : ∀ x, u x ≠ ⊥)
        (hu_top : ∀ x, u x ≠ ⊤) {x h : E} {b c : ℝ} (hbc : b < c)
        {y : StrongDual ℝ E}
        (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) u (x + b • h)) :
        y h ≤ slope (fun t => (u (x + t • h)).toReal) b c := by
      have hsub := (TauCeti.mem_subdifferential_iff (evaluationPairing E)).mp hy
      have hval := hsub.2.2 (x + c • h)
      rw [show u (x + b • h) = ((u (x + b • h)).toReal : EReal) from
          (EReal.coe_toReal (hu_top _) (hu_bot _)).symm,
        show u (x + c • h) = ((u (x + c • h)).toReal : EReal) from
          (EReal.coe_toReal (hu_top _) (hu_bot _)).symm] at hval
      have hreal : (u (x + b • h)).toReal + y ((x + c • h) - (x + b • h)) ≤
          (u (x + c • h)).toReal := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hval
        simpa only [evaluationPairing_apply, EReal.toReal_coe] using hval
      rw [slope_def_field]
      have hmap : y ((x + c • h) - (x + b • h)) = (c - b) * y h := by
        rw [show (x + c • h) - (x + b • h) = (c - b) • h by module]
        simp [smul_eq_mul]
      rw [hmap] at hreal
      apply (le_div_iff₀ (sub_pos.mpr hbc)).2
      linarith
    have hline_eq (x h : E) (t : ℝ) :
        (f (x + t • h)).toReal - (g (x + t • h)).toReal =
          (f x).toReal - (g x).toReal := by
      let φ : ℝ → ℝ := fun s => (f (x + s • h)).toReal
      let ψ : ℝ → ℝ := fun s => (g (x + s • h)).toReal
      have hφ : ConvexOn ℝ Set.univ φ := by
        simpa [φ] using hline_conv f hf_bot hf_conv hf_top x h
      have hψ : ConvexOn ℝ Set.univ ψ := by
        simpa [ψ] using hline_conv g hg_bot hg_conv hg_top x h
      have h₁ : ∀ a b c : ℝ, a ∈ Set.univ → c ∈ Set.univ → a < b → b < c →
          slope φ a b ≤ slope ψ b c := by
        intro a b c _ _ hab hbc
        obtain ⟨y, hy⟩ := hdom (x + b • h)
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g (x + b • h) := by
          have hp : (x + b • h, y) ∈ dualSubdifferentialGraph f := hy
          have hp' : (x + b • h, y) ∈ dualSubdifferentialGraph g := hgraph ▸ hp
          exact hp'
        exact (hleft f hf_bot hf_top hab hy).trans (hright g hg_bot hg_top hbc hy')
      have h₂ : ∀ a b c : ℝ, a ∈ Set.univ → c ∈ Set.univ → a < b → b < c →
          slope ψ a b ≤ slope φ b c := by
        intro a b c _ _ hab hbc
        obtain ⟨y, hy⟩ := hdom (x + b • h)
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g (x + b • h) := by
          have hp : (x + b • h, y) ∈ dualSubdifferentialGraph f := hy
          have hp' : (x + b • h, y) ∈ dualSubdifferentialGraph g := hgraph ▸ hp
          exact hp'
        exact (hleft g hg_bot hg_top hab hy').trans (hright f hf_bot hf_top hbc hy)
      have hconst := ConvexOn.sub_eq_sub_of_slope_le hφ hψ h₁ h₂
        (s := (0 : ℝ)) (t := t) (by simp) (by simp)
      simpa [φ, ψ] using hconst
    let c : ℝ := (f 0).toReal - (g 0).toReal
    refine ⟨c, funext fun z => ?_⟩
    have hz := hline_eq 0 z 1
    have hzf : f z = ((f z).toReal : EReal) :=
      (EReal.coe_toReal (hf_top z) (hf_bot z)).symm
    have hzg : g z = ((g z).toReal : EReal) :=
      (EReal.coe_toReal (hg_top z) (hg_bot z)).symm
    have hz' : (f z).toReal - (g z).toReal =
        (f 0).toReal - (g 0).toReal := by
      simpa only [zero_add, one_smul] using hz
    rw [hzf, hzg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp [c]
    linarith
  · rintro ⟨c, rfl⟩
    exact dualSubdifferentialGraph_add_const g c

/-- A finite continuous specialization of the full-domain uniqueness theorem. -/
private theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_continuous
    {f g : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_top : ∀ x, f x ≠ ⊤)
    (hf_cont : Continuous (fun x => (f x).toReal)) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  apply dualSubdifferentialGraph_eq_iff_exists_add_const_of_subdifferential_nonempty
    hf_prop hg_prop hf_conv hg_conv
  intro x
  have hconv_on : ConvexOn ℝ Set.univ (fun z : E => (f z).toReal) := by
    have h := TauCeti.convexOn_toReal hf_conv hf_prop.ne_bot
    have hdom' : {z : E | f z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hf_top
    rw [hdom'] at h
    simpa using h
  obtain ⟨y, hy⟩ := TauCeti.nonempty_subdifferential_ite (S := (Set.univ : Set E)) hconv_on
    (by simp : x ∈ interior (Set.univ : Set E)) hf_cont.continuousAt
  refine ⟨y, ?_⟩
  have hfun : (fun z : E => ((f z).toReal : EReal)) = f := by
    funext z
    exact EReal.coe_toReal (hf_top z) (hf_prop.ne_bot z)
  have hy' : y ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z : E => ((f z).toReal : EReal)) x := by
    simpa using hy
  rw [hfun] at hy'
  simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    evaluationPairing_apply] using hy'

/-- A finite-valued proper convex finite-dimensional Banach potential is automatically
continuous, so equality of its continuous-dual subdifferential graph determines it up to a
constant. This removes the explicit continuity assumption from the preceding specialization.
The conclusion is the full-domain version of Rockafellar's uniqueness statement. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_finite
    {f g : E → EReal} [FiniteDimensional ℝ E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_top : ∀ x, f x ≠ ⊤) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  have hf_cont : Continuous (fun x => (f x).toReal) := by
    have hconv_on : ConvexOn ℝ Set.univ (fun z : E => (f z).toReal) := by
      have h := TauCeti.convexOn_toReal hf_conv hf_prop.ne_bot
      have hdom' : {z : E | f z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hf_top
      rw [hdom'] at h
      simpa using h
    simpa only [interior_univ, continuousOn_univ] using hconv_on.continuousOn_interior
  exact dualSubdifferentialGraph_eq_iff_exists_add_const_of_continuous
    hf_prop hg_prop hf_conv hg_conv hf_top hf_cont


/-- The chain formula reconstructs a proper lower semicontinuous convex Banach-space
potential from its whole subdifferential, with the value at the chosen base point subtracted. -/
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


/-- Finite-dimensional common-domain uniqueness. Finite dimensionality supplies the complete-space
instance required by the Banach uniqueness theorem, so no separate completeness assumption is
needed in this specialization. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_common_domain_finiteDimensional
    {f g : E → EReal} [FiniteDimensional ℝ E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (_hf_int : (interior {x | f x ≠ ⊤}).Nonempty)
    (_hdom : {x | f x ≠ ⊤} = {x | g x ≠ ⊤}) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  exact dualSubdifferentialGraph_eq_iff_exists_add_const
    hf_prop hg_prop hf_lsc hg_lsc hf_conv hg_conv

/-- **Normed-space uniqueness under domain subgradients.** If two proper lower-semicontinuous
convex potentials have equal continuous-dual subdifferential graphs, and every point of each effective
domain admits a continuous-dual subgradient, then their effective domains coincide and the
potentials differ by one finite additive constant. The domain need not have nonempty ambient
interior. The proof applies the secant-slope argument on each finite line segment and uses radial
lower-semicontinuity at its endpoints. -/
private theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_subdifferential_nonempty_on_domain
    {f g : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_dom : ∀ x, f x ≠ ⊤ → (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty)
    (hg_dom : ∀ x, g x ≠ ⊤ → (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  constructor
  · intro hgraph
    have hf_bot := hf_prop.ne_bot
    have hg_bot := hg_prop.ne_bot
    have hdom_eq (x : E) : f x ≠ ⊤ ↔ g x ≠ ⊤ := by
      constructor
      · intro hfx
        obtain ⟨y, hy⟩ := hf_dom x hfx
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g x := by
          have hp : (x, y) ∈ dualSubdifferentialGraph f := hy
          have hp' : (x, y) ∈ dualSubdifferentialGraph g := hgraph ▸ hp
          exact hp'
        exact TauCeti.ne_top_of_mem_subdifferential _ hy'
      · intro hgx
        obtain ⟨y, hy⟩ := hg_dom x hgx
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) f x := by
          have hp : (x, y) ∈ dualSubdifferentialGraph g := hy
          have hp' : (x, y) ∈ dualSubdifferentialGraph f := hgraph.symm ▸ hp
          exact hp'
        exact TauCeti.ne_top_of_mem_subdifferential _ hy'
    have hleft (u : E → EReal) (hu_bot : ∀ x, u x ≠ ⊥)
        {x h : E} {a b : ℝ} (ha : u (x + a • h) ≠ ⊤) (hb : u (x + b • h) ≠ ⊤)
        (hab : a < b) {y : StrongDual ℝ E}
        (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) u (x + b • h)) :
        slope (fun t => (u (x + t • h)).toReal) a b ≤ y h := by
      have hsub := (TauCeti.mem_subdifferential_iff (evaluationPairing E)).mp hy
      have hval := hsub.2.2 (x + a • h)
      rw [show u (x + b • h) = ((u (x + b • h)).toReal : EReal) from
          (EReal.coe_toReal hb (hu_bot _)).symm,
        show u (x + a • h) = ((u (x + a • h)).toReal : EReal) from
          (EReal.coe_toReal ha (hu_bot _)).symm] at hval
      have hreal : (u (x + b • h)).toReal + y ((x + a • h) - (x + b • h)) ≤
          (u (x + a • h)).toReal := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hval
        simpa only [evaluationPairing_apply, EReal.toReal_coe] using hval
      rw [slope_def_field]
      have hmap : y ((x + a • h) - (x + b • h)) = (a - b) * y h := by
        rw [show (x + a • h) - (x + b • h) = (a - b) • h by module]
        simp [smul_eq_mul]
      rw [hmap] at hreal
      apply (div_le_iff₀ (sub_pos.mpr hab)).2
      linarith
    have hright (u : E → EReal) (hu_bot : ∀ x, u x ≠ ⊥)
        {x h : E} {b c : ℝ} (hb : u (x + b • h) ≠ ⊤) (hc : u (x + c • h) ≠ ⊤)
        (hbc : b < c) {y : StrongDual ℝ E}
        (hy : y ∈ TauCeti.subdifferential (evaluationPairing E) u (x + b • h)) :
        y h ≤ slope (fun t => (u (x + t • h)).toReal) b c := by
      have hsub := (TauCeti.mem_subdifferential_iff (evaluationPairing E)).mp hy
      have hval := hsub.2.2 (x + c • h)
      rw [show u (x + b • h) = ((u (x + b • h)).toReal : EReal) from
          (EReal.coe_toReal hb (hu_bot _)).symm,
        show u (x + c • h) = ((u (x + c • h)).toReal : EReal) from
          (EReal.coe_toReal hc (hu_bot _)).symm] at hval
      have hreal : (u (x + b • h)).toReal + y ((x + c • h) - (x + b • h)) ≤
          (u (x + c • h)).toReal := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hval
        simpa only [evaluationPairing_apply, EReal.toReal_coe] using hval
      rw [slope_def_field]
      have hmap : y ((x + c • h) - (x + b • h)) = (c - b) * y h := by
        rw [show (x + c • h) - (x + b • h) = (c - b) • h by module]
        simp [smul_eq_mul]
      rw [hmap] at hreal
      apply (le_div_iff₀ (sub_pos.mpr hbc)).2
      linarith
    have hline_eq (x z : E) (hx : f x ≠ ⊤) (hz : f z ≠ ⊤) :
        (f z).toReal - (g z).toReal = (f x).toReal - (g x).toReal := by
      let h : E := z - x
      let I : Set ℝ := {t | f (x + t • h) ≠ ⊤}
      have hDconv : Convex ℝ {q : E | f q ≠ ⊤} := TauCeti.convex_setOf_ne_top hf_conv
      have hIconv : Convex ℝ I := by
        intro a ha b hb α β hα hβ hab
        change f (x + (α * a + β * b) • h) ≠ ⊤
        have hc := hDconv ha hb hα hβ hab
        have harg : α • (x + a • h) + β • (x + b • h) =
            x + (α * a + β * b) • h := by
          calc
            α • (x + a • h) + β • (x + b • h) =
                (α + β) • x + (α * a + β * b) • h := by simp only [smul_add]; module
            _ = x + (α * a + β * b) • h := by rw [hab, one_smul]
        rw [← harg]
        exact hc
      have hI0 : (0 : ℝ) ∈ I := by simpa [I, h]
      have hI1 : (1 : ℝ) ∈ I := by simpa [I, h, sub_add_cancel]
      have hIcc : Set.Icc (0 : ℝ) 1 ⊆ I := by
        intro t ht
        have hc := hIconv hI0 hI1 (sub_nonneg.mpr ht.2) ht.1 (by linarith)
        simpa [smul_eq_mul] using hc
      have hinterior {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ interior I := by
        apply (show Ioo (0 : ℝ) 1 ⊆ interior (Icc (0 : ℝ) 1) by simp [interior_Icc]).trans
          (interior_mono hIcc)
        exact ht
      have hφ : ConvexOn ℝ I (fun t : ℝ => (f (x + t • h)).toReal) := by
        refine ⟨hIconv, ?_⟩
        intro a ha b hb α β hα hβ hab
        have hc := (TauCeti.convexOn_toReal hf_conv hf_bot).2
          (show x + a • h ∈ {q : E | f q ≠ ⊤} from ha)
          (show x + b • h ∈ {q : E | f q ≠ ⊤} from hb) hα hβ hab
        have harg : α • (x + a • h) + β • (x + b • h) =
            x + (α * a + β * b) • h := by
          calc
            α • (x + a • h) + β • (x + b • h) =
                (α + β) • x + (α * a + β * b) • h := by simp only [smul_add]; module
            _ = x + (α * a + β * b) • h := by rw [hab, one_smul]
        rw [harg] at hc
        simpa only [smul_eq_mul] using hc
      have hψ : ConvexOn ℝ I (fun t : ℝ => (g (x + t • h)).toReal) := by
        refine ⟨hIconv, ?_⟩
        intro a ha b hb α β hα hβ hab
        have hga : g (x + a • h) ≠ ⊤ := (hdom_eq _).mp ha
        have hgb : g (x + b • h) ≠ ⊤ := (hdom_eq _).mp hb
        have hc := (TauCeti.convexOn_toReal hg_conv hg_bot).2 hga hgb hα hβ hab
        have harg : α • (x + a • h) + β • (x + b • h) =
            x + (α * a + β * b) • h := by
          calc
            α • (x + a • h) + β • (x + b • h) =
                (α + β) • x + (α * a + β * b) • h := by simp only [smul_add]; module
            _ = x + (α * a + β * b) • h := by rw [hab, one_smul]
        rw [harg] at hc
        simpa only [smul_eq_mul] using hc
      have h₁ : ∀ a b c : ℝ, a ∈ I → c ∈ I → a < b → b < c →
          slope (fun t : ℝ => (f (x + t • h)).toReal) a b ≤
          slope (fun t : ℝ => (g (x + t • h)).toReal) b c := by
        intro a b c ha hc hab hbc
        have hbI : b ∈ I := hIconv.ordConnected.out ha hc ⟨hab.le, hbc.le⟩
        have hbF : f (x + b • h) ≠ ⊤ := hbI
        have hbG : g (x + b • h) ≠ ⊤ := (hdom_eq _).mp hbF
        obtain ⟨y, hy⟩ := hf_dom _ hbF
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g (x + b • h) := by
          have hp : (x + b • h, y) ∈ dualSubdifferentialGraph f := hy
          exact (Set.ext_iff.mp hgraph (x + b • h, y)).mp hp
        have haF : f (x + a • h) ≠ ⊤ := ha
        have hcG : g (x + c • h) ≠ ⊤ := (hdom_eq _).mp (show f (x + c • h) ≠ ⊤ from hc)
        exact (hleft f hf_bot haF hbF hab hy).trans (hright g hg_bot hbG hcG hbc hy')
      have h₂ : ∀ a b c : ℝ, a ∈ I → c ∈ I → a < b → b < c →
          slope (fun t : ℝ => (g (x + t • h)).toReal) a b ≤
          slope (fun t : ℝ => (f (x + t • h)).toReal) b c := by
        intro a b c ha hc hab hbc
        have hbI : b ∈ I := hIconv.ordConnected.out ha hc ⟨hab.le, hbc.le⟩
        have hbF : f (x + b • h) ≠ ⊤ := hbI
        have hbG : g (x + b • h) ≠ ⊤ := (hdom_eq _).mp hbF
        obtain ⟨y, hy⟩ := hf_dom _ hbF
        have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) g (x + b • h) := by
          have hp : (x + b • h, y) ∈ dualSubdifferentialGraph f := hy
          exact (Set.ext_iff.mp hgraph (x + b • h, y)).mp hp
        have haG : g (x + a • h) ≠ ⊤ := (hdom_eq _).mp (show f (x + a • h) ≠ ⊤ from ha)
        have hcF : f (x + c • h) ≠ ⊤ := hc
        exact (hleft g hg_bot haG hbG hab hy').trans (hright f hf_bot hbF hcF hbc hy)
      have hconst (s t : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
          (f (x + t • h)).toReal - (g (x + t • h)).toReal =
            (f (x + s • h)).toReal - (g (x + s • h)).toReal := by
        exact ConvexOn.sub_eq_sub_of_slope_le hφ hψ h₁ h₂ (hinterior hs) (hinterior ht)
      have hmid : (1 / 2 : ℝ) ∈ I := hIcc ⟨by norm_num, by norm_num⟩
      have hconst_mid (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          (f (x + t • h)).toReal - (g (x + t • h)).toReal =
            (f (x + (1 / 2 : ℝ) • h)).toReal - (g (x + (1 / 2 : ℝ) • h)).toReal :=
        hconst (1 / 2) t ⟨by norm_num, by norm_num⟩ ht
      have hmidF : f (x + (1 / 2 : ℝ) • h) ≠ ⊤ := hmid
      have hmidG : g (x + (1 / 2 : ℝ) • h) ≠ ⊤ := (hdom_eq _).mp hmidF
      let d : ℝ := (f (x + (1 / 2 : ℝ) • h)).toReal - (g (x + (1 / 2 : ℝ) • h)).toReal
      have hEqE (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          f (x + t • h) = g (x + t • h) + (d : EReal) := by
        have hft : f (x + t • h) ≠ ⊤ := hIcc ⟨ht.1.le, ht.2.le⟩
        have hgt : g (x + t • h) ≠ ⊤ := (hdom_eq _).mp hft
        rw [← EReal.coe_toReal hft (hf_bot _), ← EReal.coe_toReal hgt (hg_bot _),
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        dsimp [d]
        linarith [hconst_mid t ht]
      have h0 : (f x).toReal - (g x).toReal = d := by
        have htf := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hf_conv hf_lsc hf_bot
          (y := x) hmidF
        have htg := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hg_conv hg_lsc hg_bot
          (y := x) hmidG
        have hev : (fun t : ℝ ↦ g ((1 - t) • x + t • (x + (1 / 2 : ℝ) • h)) +
              (d : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun t : ℝ ↦ f ((1 - t) • x + t • (x + (1 / 2 : ℝ) • h))) := by
          filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
          have ht' : t / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> nlinarith [ht.1, ht.2]
          have hpoint : (1 - t) • x + t • (x + (1 / 2 : ℝ) • h) =
              x + (t / 2) • h := by simp only [smul_add]; module
          rw [hpoint]
          exact (hEqE (t / 2) ht').symm
        have hc : Tendsto (fun _ : ℝ => (d : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
          tendsto_const_nhds
        have htg' : Tendsto (fun t : ℝ ↦
            g ((1 - t) • x + t • (x + (1 / 2 : ℝ) • h)) + (d : EReal))
            (𝓝[>] (0 : ℝ)) (𝓝 (g x + (d : EReal))) := by
          have hlim := (EReal.continuousAt_add (p := (g x, (d : EReal)))
            (Or.inl ((hdom_eq x).mp hx)) (Or.inl (hg_bot x))).tendsto.comp
              (by simpa only [nhds_prod_eq] using htg.prodMk hc)
          convert hlim using 1
          · rfl
        have he := tendsto_nhds_unique htf (htg'.congr' hev)
        rw [← EReal.coe_toReal hx (hf_bot x), ← EReal.coe_toReal ((hdom_eq x).mp hx) (hg_bot x),
          ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
        linarith
      have hEqE_rev (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          f (z + t • (-h)) = g (z + t • (-h)) + (d : EReal) := by
        have harg : z + t • (-h) = x + (1 - t) • h := by dsimp [h]; module
        rw [harg]
        exact hEqE (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 : (f z).toReal - (g z).toReal = d := by
        have hanchorF : f (z + (1 / 2 : ℝ) • (-h)) ≠ ⊤ := by
          have harg : z + (1 / 2 : ℝ) • (-h) = x + (1 / 2 : ℝ) • h := by dsimp [h]; module
          rw [harg]
          exact hmidF
        have hanchorG : g (z + (1 / 2 : ℝ) • (-h)) ≠ ⊤ := (hdom_eq _).mp hanchorF
        have htf := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hf_conv hf_lsc hf_bot
          (y := z) hanchorF
        have htg := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hg_conv hg_lsc hg_bot
          (y := z) hanchorG
        have hev : (fun t : ℝ ↦ g ((1 - t) • z + t • (z + (1 / 2 : ℝ) • (-h))) +
              (d : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun t : ℝ ↦ f ((1 - t) • z + t • (z + (1 / 2 : ℝ) • (-h)))) := by
          filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
          have ht' : t / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> nlinarith [ht.1, ht.2]
          have hpoint : (1 - t) • z + t • (z + (1 / 2 : ℝ) • (-h)) =
              z + (t / 2) • (-h) := by simp only [smul_add]; module
          rw [hpoint]
          exact (hEqE_rev (t / 2) ht').symm
        have hc : Tendsto (fun _ : ℝ => (d : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
          tendsto_const_nhds
        have htg' : Tendsto (fun t : ℝ ↦
            g ((1 - t) • z + t • (z + (1 / 2 : ℝ) • (-h))) + (d : EReal))
            (𝓝[>] (0 : ℝ)) (𝓝 (g z + (d : EReal))) := by
          have hlim := (EReal.continuousAt_add (p := (g z, (d : EReal)))
            (Or.inl ((hdom_eq z).mp hz)) (Or.inl (hg_bot z))).tendsto.comp
              (by simpa only [nhds_prod_eq] using htg.prodMk hc)
          convert hlim using 1
          · rfl
        have he := tendsto_nhds_unique htf (htg'.congr' hev)
        rw [← EReal.coe_toReal hz (hf_bot z), ← EReal.coe_toReal ((hdom_eq z).mp hz) (hg_bot z),
          ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
        linarith
      exact h1.trans h0.symm
    obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
    let c : ℝ := (f z₀).toReal - (g z₀).toReal
    refine ⟨c, funext fun x => ?_⟩
    by_cases hx : f x ≠ ⊤
    · have hdiff := hline_eq z₀ x hz₀ hx
      have hxg : g x ≠ ⊤ := (hdom_eq x).mp hx
      rw [← EReal.coe_toReal hx (hf_prop.ne_bot x),
        ← EReal.coe_toReal hxg (hg_prop.ne_bot x), ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      dsimp [c]
      have hz0g : g z₀ ≠ ⊤ := (hdom_eq z₀).mp hz₀
      have _hz0f : f z₀ ≠ ⊤ := hz₀
      linarith
    · have hg_top : g x = ⊤ := by
        apply not_ne_iff.mp
        intro hgx
        exact hx ((hdom_eq x).mpr hgx)
      rw [not_ne_iff.mp hx, hg_top]
      simp
  · rintro ⟨c, rfl⟩
    exact dualSubdifferentialGraph_add_const g c

end UWCommons.RockafellarCyclicMonotonicity
