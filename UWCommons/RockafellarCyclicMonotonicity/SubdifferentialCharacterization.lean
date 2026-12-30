module
import PaperLib.Analysis.Convex.BanachStrongDuality
import PaperLib.Analysis.Convex.ClosedHull
import PaperLib.Analysis.Convex.DenseDifferentiability
public import PaperLib.Analysis.Convex.BanachStrongConvexity
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

public import UWCommons.RockafellarCyclicMonotonicity.ContinuousDual
public import PaperLib.Optimization.MonotoneOperator.BanachSubdifferential
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Maximal cyclic monotonicity on a Banach space

The source theorem being formalized says that a relation
`Γ ⊆ E × E*` is cyclically monotone exactly when it is contained in the
continuous-dual subdifferential graph of a proper lower-semicontinuous convex
potential.  A maximal cyclically monotone relation is equal to that graph.  In
the Banach specialization, the same graph is maximal for dual monotonicity.
Rockafellar's uniqueness discussion says that potentials with this graph differ
by a finite additive constant in the regular settings used there. The graph
equality and constant-shift direction are formalized for arbitrary Banach
potentials. Unrestricted converse uniqueness is proved by squared-norm
regularization and Brøndsted--Rockafellar density. Additional declarations
cover potentials with nonempty effective-domain interior and a common
effective domain by radial lower-semicontinuity extension, everywhere-
subdifferentiable potentials by a line-slope argument, finite continuous
potentials as a corollary, finite-valued finite-dimensional potentials by
deriving continuity from convexity, and positive strong convexity by the
pinned Banach strong-duality module. An arbitrary effective domain is allowed
when every finite point has a continuous-dual subgradient, using the same
line-slope argument and radial endpoint extension.

This file develops the Banach-space part of Rockafellar's characterization.  The
relation is a subset of `E × E*`, where `E*` is the continuous dual.  We use the
evaluation pairing from `ContinuousDual.lean` and the Banach maximal-monotonicity
theorem supplied by PaperLib.

The source is R. T. Rockafellar, *Characterization of the Subdifferentials of
Convex Functions*, Pacific Journal of Mathematics 17 (1966), 497--510,
Theorem 1, especially the maximality discussion following the construction of
the potential.  The additive-constant direction and the proved Banach uniqueness
specializations are recorded below.  The Banach maximal-monotonicity
input is Rockafellar, *On the maximal monotonicity of subdifferential mappings*,
Pacific Journal of Mathematics 33 (1970), 209--216, Theorem 1, as formalized in
`MonotoneOperator.isDualMaximalMonotone_subdifferential`.

The full source theorem has the following form. For a relation `Γ` in a real
locally convex space and its continuous dual, the finite-cycle inequality is
equivalent to the existence of a proper convex lower-semicontinuous potential
`f` with `Γ ⊆ graph (∂ f)`. A relation is maximal for that finite-cycle
inequality exactly when equality holds. Adding a finite constant to `f` leaves
its subdifferential unchanged. The unrestricted Banach uniqueness declaration
uses squared-norm regularization and Brøndsted--Rockafellar density. Further
specializations state the regularity assumptions used in their proofs. In the Banach specialization,
Rockafellar's maximal monotonicity theorem identifies the same graph as
maximal for the dual pairing.
-/

public section

open Set Filter Topology

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of the continuous-dual subdifferential of an extended-real potential. -/
def dualSubdifferentialGraph (f : E → EReal) : Set (E × StrongDual ℝ E) :=
  {p | p.2 ∈ TauCeti.subdifferential (evaluationPairing E) f p.1}

@[simp]
theorem mem_dualSubdifferentialGraph_iff {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      y ∈ TauCeti.subdifferential (evaluationPairing E) f x :=
  Iff.rfl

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
theorem rockafellarDualPotential_ne_bot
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


/-- Pointwise inclusion preserves cyclic monotonicity. -/
theorem IsCyclicallyMonotone.mono {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΔ : IsCyclicallyMonotone Δ) (hsub : Γ ⊆ Δ) : IsCyclicallyMonotone Γ :=
  fun n x y hΓ ↦ hΔ n x y fun i ↦ hsub (hΓ i)

/-- The operator associated with a relation. -/
def operatorOfRelation (Γ : Set (E × StrongDual ℝ E)) :
    E → Set (StrongDual ℝ E) := fun x ↦ {y | (x, y) ∈ Γ}

@[simp]
theorem mem_operatorOfRelation_iff {Γ : Set (E × StrongDual ℝ E)} {x : E}
    {y : StrongDual ℝ E} : y ∈ operatorOfRelation Γ x ↔ (x, y) ∈ Γ :=
  Iff.rfl

theorem relation_operator_mem_iff (Γ : Set (E × StrongDual ℝ E)) (p : E × StrongDual ℝ E) :
    p.2 ∈ operatorOfRelation Γ p.1 ↔ p ∈ Γ := by
  exact Iff.rfl

/-- Dual-paired monotonicity of a relation. -/
def IsMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
    (x₁, p₁) ∈ Γ → (x₂, p₂) ∈ Γ → 0 ≤ (p₂ - p₁) (x₂ - x₁)

@[simp]
theorem isMonotoneRelation_iff {Γ : Set (E × StrongDual ℝ E)} :
    IsMonotoneRelation Γ ↔
      ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
        (x₁, p₁) ∈ Γ → (x₂, p₂) ∈ Γ → 0 ≤ (p₂ - p₁) (x₂ - x₁) :=
  Iff.rfl

/-- Maximality among dual-monotone relations. -/
def IsMaximalMonotoneRelation (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  MonotoneOperator.IsDualMaximalMonotone (operatorOfRelation Γ)

/-- A cyclically monotone relation is dual-paired monotone. -/
theorem IsCyclicallyMonotone.isMonotoneRelation {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) : IsMonotoneRelation Γ := by
  intro x₁ x₂ p₁ p₂ hp₁ hp₂
  have h := hΓ 1 (fun i : Fin 2 => if i = 0 then x₁ else x₂)
    (fun i : Fin 2 => if i = 0 then p₁ else p₂) (by
      intro i
      fin_cases i
      · simpa using hp₁
      · simpa using hp₂)
  simpa [Fin.sum_univ_two, sub_eq_add_neg, map_sub, add_comm] using h

/-- The operator associated with a cyclically monotone relation is dual monotone. -/
theorem IsCyclicallyMonotone.isDualSetMonotone {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) :
    MonotoneOperator.IsDualSetMonotone (operatorOfRelation Γ) := by
  intro x₁ x₂ p₁ p₂ hp₁ hp₂
  exact hΓ.isMonotoneRelation (x₁ := x₁) (x₂ := x₂) (p₁ := p₁) (p₂ := p₂) hp₁ hp₂

/-- A maximal cyclically monotone relation is dual maximally monotone. -/
theorem IsMaximalCyclicallyMonotone.isMaximalMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) :
    IsMaximalMonotoneRelation Γ := by
  obtain ⟨f, hfbot, hftop, hfconv, hflsc, hsub⟩ :=
    (isCyclicallyMonotone_iff_exists_subdifferential Γ).mp hΓ.1
  let f' := f
  have hfproper : TauCeti.IsProper f' := TauCeti.isProper_iff.mpr ⟨hfbot, hftop⟩
  have hmax : MonotoneOperator.IsDualMaximalMonotone
      (TauCeti.subdifferential (topDualPairing ℝ E).flip f') :=
    MonotoneOperator.isDualMaximalMonotone_subdifferential hfproper hflsc hfconv
  have heq : Γ = dualSubdifferentialGraph f := by
    apply Set.Subset.antisymm hsub
    intro p hp
    have hcyc : IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
      (isCyclicallyMonotone_iff_pairingCost _).2
        (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)
    exact hΓ.2 _ hcyc hsub hp
  rw [heq]
  change MonotoneOperator.IsDualMaximalMonotone
    (operatorOfRelation (dualSubdifferentialGraph f))
  have hop : operatorOfRelation (dualSubdifferentialGraph f) =
      TauCeti.subdifferential (topDualPairing ℝ E).flip f := by
    funext x
    ext y
    simp only [mem_operatorOfRelation_iff, dualSubdifferentialGraph,
      TauCeti.mem_subdifferential_iff, evaluationPairing_apply, LinearMap.flip_apply,
      topDualPairing_apply]
    rfl
  rw [hop]
  exact hmax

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


/-- Every maximal cyclically monotone relation is cyclically monotone and maximal dual monotone. -/
theorem isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧ IsMaximalMonotoneRelation Γ := by
  constructor
  · intro hΓ
    exact ⟨hΓ.1, hΓ.isMaximalMonotoneRelation⟩
  · rintro ⟨hcyc, hmax⟩
    refine ⟨hcyc, fun Δ hΔ hsub p hp ↦ ?_⟩
    let TΔ := operatorOfRelation Δ
    have hΔmono : MonotoneOperator.IsDualSetMonotone TΔ := hΔ.isDualSetMonotone
    have hΓmax := hmax
    have hpT : p.2 ∈ TΔ p.1 := hp
    have hpΓ : p.2 ∈ operatorOfRelation Γ p.1 := hΓmax.mem_of_monotone (fun y q hq ↦ by
      have hqΔ : q ∈ TΔ y := hsub hq
      exact hΔmono hpT hqΔ)
    exact hpΓ

/-- **Banach-space maximal cyclic characterization.** A relation is maximally cyclically
monotone exactly when it is the graph of the continuous-dual subdifferential of a proper,
convex, lower-semicontinuous extended-real potential. -/
theorem isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ = dualSubdifferentialGraph f := by
  constructor
  · intro hΓ
    obtain ⟨f, hbot, htop, hconv, hlsc, hsub⟩ :=
      (isCyclicallyMonotone_iff_exists_subdifferential Γ).mp hΓ.1
    refine ⟨f, hbot, htop, hconv, hlsc, ?_⟩
    apply Set.Subset.antisymm hsub
    have hcyc : IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
      (isCyclicallyMonotone_iff_pairingCost _).2
        (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)
    exact hΓ.2 _ hcyc hsub
  · rintro ⟨f, hbot, htop, hconv, hlsc, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (isCyclicallyMonotone_iff_pairingCost _).2
        (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)
    · intro Δ hΔ hsub
      have hmax : MonotoneOperator.IsDualMaximalMonotone
          (TauCeti.subdifferential (topDualPairing ℝ E).flip f) :=
        MonotoneOperator.isDualMaximalMonotone_subdifferential
          (TauCeti.isProper_iff.mpr ⟨hbot, htop⟩) hlsc hconv
      have hΔmono : MonotoneOperator.IsDualSetMonotone (operatorOfRelation Δ) :=
        hΔ.isDualSetMonotone
      have hop : operatorOfRelation (dualSubdifferentialGraph f) =
          TauCeti.subdifferential (topDualPairing ℝ E).flip f := by
        funext x
        ext y
        simp only [mem_operatorOfRelation_iff, dualSubdifferentialGraph,
          TauCeti.mem_subdifferential_iff, evaluationPairing_apply, LinearMap.flip_apply,
          topDualPairing_apply]
        rfl
      have heq := hmax.eq_of_subset hΔmono (fun x y hy ↦
        mem_operatorOfRelation_iff.mpr (hsub (mem_operatorOfRelation_iff.mp
          (by rw [hop]; exact hy))))
      intro p hp
      have : p.2 ∈ operatorOfRelation Δ p.1 := by simpa only [mem_operatorOfRelation_iff] using hp
      have hmem : p.2 ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip f p.1 := by
        rw [heq]
        exact this
      have hpOp : p.2 ∈ operatorOfRelation (dualSubdifferentialGraph f) p.1 := by
        rw [hop]
        exact hmem
      exact mem_operatorOfRelation_iff.mp hpOp

/-- The Banach maximal-monotonicity theorem for continuous-dual subdifferentials, in graph form.

This is the continuous-dual specialization of
`MonotoneOperator.isDualMaximalMonotone_subdifferential` from the pinned
FormalPapers revision `e40841e338ca701766205118b02a9f4339ceef94`,
`PaperLib/Optimization/MonotoneOperator/BanachSubdifferential.lean`, theorem 1 in
Rockafellar, *On the maximal monotonicity of subdifferential mappings* (1970).
The slope-constancy input used by the uniqueness corollaries is
`ConvexOn.sub_eq_sub_of_slope_le` from the pinned Tau Ceti revision
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `TauCeti/Analysis/Convex/Deriv.lean`.
The verified `#print axioms` output for this declaration, the pinned Banach theorem,
and the pinned slope theorem is respectively
`[propext, Classical.choice, Quot.sound]`,
`[propext, Classical.choice, Quot.sound]`, and
`[propext, Classical.choice, Quot.sound]`. -/
theorem isMaximalMonotoneRelation_dualSubdifferential {f : E → EReal} [CompleteSpace E]
    (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalMonotoneRelation (dualSubdifferentialGraph f) := by
  change MonotoneOperator.IsDualMaximalMonotone
    (operatorOfRelation (dualSubdifferentialGraph f))
  have hop : operatorOfRelation (dualSubdifferentialGraph f) =
      TauCeti.subdifferential (topDualPairing ℝ E).flip f := by
    funext x
    ext y
    simp only [mem_operatorOfRelation_iff, dualSubdifferentialGraph,
      TauCeti.mem_subdifferential_iff, evaluationPairing_apply, LinearMap.flip_apply,
      topDualPairing_apply]
    rfl
  rw [hop]
  exact MonotoneOperator.isDualMaximalMonotone_subdifferential hf hlsc hconv

/-- Adding a finite constant leaves the continuous-dual subdifferential graph unchanged. -/
theorem dualSubdifferentialGraph_add_const (f : E → EReal) (c : ℝ) :
    dualSubdifferentialGraph (fun x ↦ f x + (c : EReal)) = dualSubdifferentialGraph f := by
  ext p
  rcases p with ⟨x, y⟩
  change y ∈ TauCeti.subdifferential (evaluationPairing E)
      (fun x ↦ f x + (c : EReal)) x ↔
    y ∈ TauCeti.subdifferential (evaluationPairing E) f x
  simpa only [map_zero, zero_add, sub_zero] using
    (TauCeti.mem_subdifferential_add_affine_iff (evaluationPairing E) (f := f)
      (x := x) (y := y) 0 c)

/-! The preceding equality is the additive-constant direction of Rockafellar's
uniqueness statement. Converse Banach uniqueness is recorded below with the
regularity hypotheses used by its line-slope proof.
-/


/-! ### Consequences used by the characterization -/

theorem isCyclicallyMonotone_empty :
    IsCyclicallyMonotone (∅ : Set (E × StrongDual ℝ E)) := by
  intro n x y h
  exact False.elim (h 0)

theorem IsMaximalCyclicallyMonotone.isMonotoneRelation
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    IsMonotoneRelation Γ :=
  hΓ.1.isMonotoneRelation

theorem IsMaximalCyclicallyMonotone.isDualSetMonotone
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsMaximalCyclicallyMonotone Γ) :
    MonotoneOperator.IsDualSetMonotone (operatorOfRelation Γ) := by
  intro x₁ x₂ p₁ p₂ hp₁ hp₂
  exact hΓ.isMonotoneRelation hp₁ hp₂

theorem isCyclicallyMonotone_dualSubdifferentialGraph (f : E → EReal) :
    IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
  (isCyclicallyMonotone_iff_pairingCost _).2
    (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f)

theorem isMonotoneRelation_dualSubdifferentialGraph (f : E → EReal) :
    IsMonotoneRelation (dualSubdifferentialGraph f) :=
  (isCyclicallyMonotone_dualSubdifferentialGraph f).isMonotoneRelation

theorem isDualSetMonotone_dualSubdifferentialGraph (f : E → EReal) :
    MonotoneOperator.IsDualSetMonotone (operatorOfRelation (dualSubdifferentialGraph f)) :=
  (isCyclicallyMonotone_dualSubdifferentialGraph f).isDualSetMonotone

theorem isMaximalCyclicallyMonotone_dualSubdifferential
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalCyclicallyMonotone (dualSubdifferentialGraph f) := by
  exact (isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq (E := E)).mpr
    ⟨f, hf.ne_bot, hf.exists_ne_top, hconv, hlsc, rfl⟩

theorem IsMaximalCyclicallyMonotone.eq_subdifferential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    Γ = dualSubdifferentialGraph f := by
  obtain ⟨g, hbot, htop, hconv, hlsc, heq⟩ :=
    (isCyclicallyMonotone_iff_exists_subdifferential Γ).mp hΓ.1
  have hcyc : IsCyclicallyMonotone (dualSubdifferentialGraph f) :=
    isCyclicallyMonotone_dualSubdifferentialGraph f
  exact Set.Subset.antisymm hsub (hΓ.2 _ hcyc hsub)

local notation "graphOfOperator" => MonotoneOperator.graph

theorem operatorOfRelation_graphOfOperator (T : E → Set (StrongDual ℝ E)) :
    operatorOfRelation (graphOfOperator T) = T := by
  funext x
  ext y
  rfl

theorem relation_subset_iff_operator_subset {Γ Δ : Set (E × StrongDual ℝ E)} :
    Γ ⊆ Δ ↔ ∀ x, operatorOfRelation Γ x ⊆ operatorOfRelation Δ x := by
  constructor
  · intro h x y hy
    exact h hy
  · intro h p hp
    exact h p.1 hp

theorem relation_eq_iff_operator_eq {Γ Δ : Set (E × StrongDual ℝ E)} :
    Γ = Δ ↔ operatorOfRelation Γ = operatorOfRelation Δ := by
  constructor
  · intro h
    rw [h]
  · intro h
    ext p
    change p.2 ∈ operatorOfRelation Γ p.1 ↔ p.2 ∈ operatorOfRelation Δ p.1
    rw [h]

theorem isCyclicallyMonotone_iff_operatorOfRelation {Γ : Set (E × StrongDual ℝ E)} :
    IsCyclicallyMonotone Γ ↔
      ∀ (n : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → StrongDual ℝ E),
        (∀ i, y i ∈ operatorOfRelation Γ (x i)) →
          0 ≤ ∑ i, y i (x i - x (finRotate (n + 1) i)) := by
  constructor
  · intro h n x y hy
    apply h n x y
    intro i
    exact hy i
  · intro h n x y hy
    apply h n x y
    intro i
    exact hy i

theorem isMonotoneRelation_iff_operatorOfRelation {Γ : Set (E × StrongDual ℝ E)} :
    IsMonotoneRelation Γ ↔ MonotoneOperator.IsDualSetMonotone (operatorOfRelation Γ) :=
  Iff.rfl

theorem isMaximalCyclicallyMonotone_iff_operator_maximal {Γ : Set (E × StrongDual ℝ E)} :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧
        ∀ T : E → Set (StrongDual ℝ E),
          IsCyclicallyMonotone (graphOfOperator T) →
            (∀ x, operatorOfRelation Γ x ⊆ T x) →
              ∀ x, T x ⊆ operatorOfRelation Γ x := by
  constructor
  · intro hΓ
    refine ⟨hΓ.1, ?_⟩
    intro T hT hsub x y hy
    exact hΓ.2 (graphOfOperator T) hT
      (fun p hp ↦ hsub p.1 hp) (show (x, y) ∈ graphOfOperator T from hy)
  · rintro ⟨hΓ, hmax⟩
    refine ⟨hΓ, ?_⟩
    intro Δ hΔ hsub p hp
    have hsubOp : ∀ x, operatorOfRelation Γ x ⊆ operatorOfRelation Δ x :=
      relation_subset_iff_operator_subset.mp hsub
    have hT := hmax (operatorOfRelation Δ) (by
      change IsCyclicallyMonotone Δ
      exact hΔ) hsubOp
    exact hT p.1 (show p.2 ∈ operatorOfRelation Δ p.1 from hp)

theorem isCyclicallyMonotone_singleton (p : E × StrongDual ℝ E) :
    IsCyclicallyMonotone ({p} : Set (E × StrongDual ℝ E)) := by
  intro n x y h
  have hxy : ∀ i, x i = p.1 ∧ y i = p.2 := by
    intro i
    rcases Set.mem_singleton_iff.mp (h i) with hpair
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hx : ∀ i, x i = x (finRotate (n + 1) i) := by
    intro i
    rw [hxy i |>.1, hxy (finRotate (n + 1) i) |>.1]
  refine Finset.sum_nonneg ?_
  intro i hi
  have hzero : x i - x (finRotate (n + 1) i) = 0 := sub_eq_zero.mpr (hx i)
  rw [hzero, map_zero]

theorem IsMaximalCyclicallyMonotone.nonempty
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    Γ.Nonempty := by
  by_contra hne
  have hempty : Γ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hsub : Γ ⊆ ({(0, 0)} : Set (E × StrongDual ℝ E)) := by
    rw [hempty]
    exact Set.empty_subset _
  have hzero : (0, 0) ∈ Γ := hΓ.2 _ (isCyclicallyMonotone_singleton (0, 0)) hsub
    (Set.mem_singleton (0, 0))
  exact hne ⟨(0, 0), hzero⟩

theorem IsMaximalCyclicallyMonotone.nonempty_operator
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ x, (operatorOfRelation Γ x).Nonempty := by
  obtain ⟨p, hp⟩ := hΓ.nonempty
  exact ⟨p.1, ⟨p.2, hp⟩⟩

theorem isCyclicallyMonotone_graphOfOperator_iff (T : E → Set (StrongDual ℝ E)) :
    IsCyclicallyMonotone (graphOfOperator T) ↔
      ∀ (n : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → StrongDual ℝ E),
        (∀ i, y i ∈ T (x i)) →
          0 ≤ ∑ i, y i (x i - x (finRotate (n + 1) i)) := by
  rw [isCyclicallyMonotone_iff_operatorOfRelation]
  simp only [operatorOfRelation_graphOfOperator]

theorem isMonotoneRelation_graphOfOperator_iff (T : E → Set (StrongDual ℝ E)) :
    IsMonotoneRelation (graphOfOperator T) ↔
      MonotoneOperator.IsDualSetMonotone T := by
  rw [isMonotoneRelation_iff_operatorOfRelation, operatorOfRelation_graphOfOperator]

theorem IsCyclicallyMonotone.graph_subset_of_operator_subset
    {S T : E → Set (StrongDual ℝ E)}
    (hT : IsCyclicallyMonotone (graphOfOperator T)) (hsub : ∀ x, S x ⊆ T x) :
    IsCyclicallyMonotone (graphOfOperator S) := by
  apply hT.mono
  intro p hp
  exact hsub p.1 hp

def dualSubdifferentialOperator (f : E → EReal) :
    E → Set (StrongDual ℝ E) :=
  TauCeti.subdifferential (evaluationPairing E) f

/-- The relation/ operator bridge for the continuous-dual subdifferential. -/
theorem graphOfOperator_dualSubdifferentialOperator (f : E → EReal) :
    graphOfOperator (dualSubdifferentialOperator f) = dualSubdifferentialGraph f := by
  ext p
  rfl

/-- Recover the fiber operator from the relation graph. -/
theorem operatorOfRelation_dualSubdifferentialGraph (f : E → EReal) :
    operatorOfRelation (dualSubdifferentialGraph f) = dualSubdifferentialOperator f := by
  rw [← graphOfOperator_dualSubdifferentialOperator f]
  exact operatorOfRelation_graphOfOperator _

theorem mem_dualSubdifferentialGraph_finite {f : E → EReal} {x : E}
    {y : StrongDual ℝ E} (hy : (x, y) ∈ dualSubdifferentialGraph f) :
    f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  exact ⟨(mem_subdifferential_iff.mp hy).1, (mem_subdifferential_iff.mp hy).2.1⟩

theorem dualSubdifferentialGraph_subset_iff {f : E → EReal}
    {Γ : Set (E × StrongDual ℝ E)} :
    Γ ⊆ dualSubdifferentialGraph f ↔
      ∀ ⦃x : E⦄ ⦃y : StrongDual ℝ E⦄, (x, y) ∈ Γ →
        y ∈ dualSubdifferentialOperator f x := by
  constructor
  · intro h x y hxy
    exact h hxy
  · intro h p hp
    exact h hp

/-- Equality of subdifferential relations is equivalent to equality of their fibers. -/
theorem dualSubdifferentialGraph_eq_iff {f g : E → EReal} :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      dualSubdifferentialOperator f = dualSubdifferentialOperator g := by
  rw [← graphOfOperator_dualSubdifferentialOperator f,
    ← graphOfOperator_dualSubdifferentialOperator g, relation_eq_iff_operator_eq,
    operatorOfRelation_graphOfOperator, operatorOfRelation_graphOfOperator]

theorem isCyclicallyMonotone_dualSubdifferentialOperator (f : E → EReal) :
    IsCyclicallyMonotone (graphOfOperator (dualSubdifferentialOperator f)) := by
  rw [graphOfOperator_dualSubdifferentialOperator]
  exact isCyclicallyMonotone_dualSubdifferentialGraph f

theorem isMonotoneRelation_dualSubdifferentialOperator (f : E → EReal) :
    IsMonotoneRelation (graphOfOperator (dualSubdifferentialOperator f)) := by
  exact (isCyclicallyMonotone_dualSubdifferentialOperator f).isMonotoneRelation

theorem isDualSetMonotone_dualSubdifferentialOperator (f : E → EReal) :
    MonotoneOperator.IsDualSetMonotone (dualSubdifferentialOperator f) := by
  change MonotoneOperator.IsDualSetMonotone
    (operatorOfRelation (graphOfOperator (dualSubdifferentialOperator f)))
  rw [operatorOfRelation_graphOfOperator]
  exact (isMonotoneRelation_graphOfOperator_iff _).mp
    (isMonotoneRelation_dualSubdifferentialOperator f)

theorem isMaximalCyclicallyMonotone_dualSubdifferential_of_proper_lsc_convex
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsMaximalCyclicallyMonotone (graphOfOperator (dualSubdifferentialOperator f)) := by
  rw [graphOfOperator_dualSubdifferentialOperator]
  exact isMaximalCyclicallyMonotone_dualSubdifferential hf hlsc hconv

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

theorem exists_add_const_of_common_subgradient_closure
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



/-- On a connected open region where both potentials are finite and their real representatives are
continuous, equality of the continuous-dual subdifferential graphs forces an additive constant.
The density premise needed by the line-slope argument follows from the Banach
Brøndsted--Rockafellar closure theorem. -/
theorem dualSubdifferentialGraph_eq_on_open_of_eq
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩf : Ω ⊆ interior {x | f x ≠ ⊤})
    (hΩg : Ω ⊆ interior {x | g x ≠ ⊤})
    (hf_cont : ContinuousOn (fun x => (f x).toReal) Ω)
    (hg_cont : ContinuousOn (fun x => (g x).toReal) Ω)
    (hgraph : dualSubdifferentialGraph f = dualSubdifferentialGraph g) :
    ∃ c : ℝ, Ω.EqOn f (fun x => g x + (c : EReal)) := by
  have hfiber (x : E) :
      TauCeti.subdifferential (evaluationPairing E) f x =
        TauCeti.subdifferential (evaluationPairing E) g x := by
    ext y
    exact Set.ext_iff.mp hgraph (x, y)
  have hdom_eq : {x : E | (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty} =
      {x : E | (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty} := by
    ext x
    change (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty ↔
      (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty
    rw [hfiber x]
  have hdual_eval (u : E → EReal) (x : E) :
      (TauCeti.subdifferential (topDualPairing ℝ E).flip u x).Nonempty ↔
        (TauCeti.subdifferential (evaluationPairing E) u x).Nonempty := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
        topDualPairing_apply, evaluationPairing_apply] using hy
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
        topDualPairing_apply, evaluationPairing_apply] using hy
  have hclosure_f : closure {x : E |
      (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty} =
      closure {x : E | f x ≠ ⊤} := by
    simpa only [hdual_eval] using
      TauCeti.closure_dom_subdifferential_eq hf_prop hf_lsc hf_conv
  have hcommon : Ω ⊆ closure {z : E | ∃ y : StrongDual ℝ E,
      y ∈ TauCeti.subdifferential (evaluationPairing E) f z ∧
      y ∈ TauCeti.subdifferential (evaluationPairing E) g z} := by
    intro x hx
    have hxdom : x ∈ closure {z : E |
        (TauCeti.subdifferential (evaluationPairing E) f z).Nonempty} :=
      hclosure_f ▸ subset_closure (hΩf hx |> interior_subset)
    apply closure_mono ?_ hxdom
    intro z hz
    obtain ⟨y, hy⟩ := hz
    have hyg : y ∈ TauCeti.subdifferential (evaluationPairing E) g z := by
      rw [← hfiber z]
      exact hy
    exact ⟨y, hy, hyg⟩
  exact exists_add_const_of_common_subgradient_closure hΩ hΩc hf_conv hf_prop.ne_bot
    hg_conv hg_prop.ne_bot (fun x hx => (interior_subset (hΩf hx)))
    (fun x hx => (interior_subset (hΩg hx))) hf_cont hg_cont hcommon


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
  have hsub (u : E → EReal) (x : E) :
      TauCeti.subdifferential B u x = TauCeti.subdifferential (topDualPairing ℝ E).flip u x := by
    ext y
    simp only [B, TauCeti.mem_subdifferential_iff, evaluationPairing_apply, LinearMap.flip_apply,
      topDualPairing_apply]
  have hsum (x : E) : TauCeti.subdifferential B f₁ x = TauCeti.subdifferential B g₁ x := by
    have h := congrFun (dualSubdifferentialGraph_eq_iff.mp hgraph) x
    change TauCeti.subdifferential B f x = TauCeti.subdifferential B g x at h
    rw [hsub f x, hsub g x] at h
    rw [hsub f₁ x, hsub g₁ x, TauCeti.subdifferential_add_coe_of_continuous hf hfc hqc hql x,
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

/-- **Banach uniqueness from everywhere nonempty subdifferentials.** If two proper convex
potentials on a real Banach space have the same continuous-dual
subdifferential graph, and the subdifferential of the first potential is nonempty at every point,
then the potentials differ by a finite additive constant. The proof compares the one-dimensional
secant slopes on every affine line. At the middle point of three parameters, a common subgradient
lies between the left secant slope of either potential and the right secant slope of the other.
Rockafellar's one-dimensional integration argument then makes the difference constant on each
line.

The explicit nonemptiness hypothesis records the full-domain regularity needed by this Banach
version. The pinned PaperLib module supplies the unrestricted `Γ₀` uniqueness theorem for
inner-product spaces. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_subdifferential_nonempty
    {f g : E → EReal} [CompleteSpace E]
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

/-- A finite continuous specialization of the Banach uniqueness theorem. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_continuous
    {f g : E → EReal} [CompleteSpace E]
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
  obtain ⟨y, hy⟩ := hconv_on.nonempty_subdifferential_coe (x := x) hf_cont.continuousAt
  refine ⟨y, ?_⟩
  have hfun : (fun z : E => ((f z).toReal : EReal)) = f := by
    funext z
    exact EReal.coe_toReal (hf_top z) (hf_prop.ne_bot z)
  rw [hfun] at hy
  simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    evaluationPairing_apply] using hy

/-- A finite-valued proper convex finite-dimensional Banach potential is automatically
continuous, so equality of its continuous-dual subdifferential graph determines it up to a
constant. This removes the explicit continuity assumption from the preceding specialization.
The conclusion is the full-domain version of Rockafellar's uniqueness statement. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_finite
    {f g : E → EReal} [CompleteSpace E] [FiniteDimensional ℝ E]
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

/-! Equality of subdifferentials determines the additive constant on the common interior of the
effective domains without requiring either potential to be finite everywhere. -/

theorem dualSubdifferentialGraph_eq_on_common_interior
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_int : (interior {x | f x ≠ ⊤}).Nonempty)
    (hg_int : (interior {x | g x ≠ ⊤}).Nonempty)
    (hf_cont : ContinuousOn (fun x => (f x).toReal) (interior {x | f x ≠ ⊤}))
    (hg_cont : ContinuousOn (fun x => (g x).toReal) (interior {x | g x ≠ ⊤}))
    (hgraph : dualSubdifferentialGraph f = dualSubdifferentialGraph g) :
    ∃ c : ℝ, (interior {x | f x ≠ ⊤}).EqOn f
      (fun x ↦ g x + (c : EReal)) := by
  have hfiber (x : E) :
      TauCeti.subdifferential (evaluationPairing E) f x =
        TauCeti.subdifferential (evaluationPairing E) g x := by
    ext y
    exact Set.ext_iff.mp hgraph (x, y)
  have hdom_eq : {x : E | (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty} =
      {x : E | (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty} := by
    ext x
    change (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty ↔
      (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty
    rw [hfiber x]
  have hdual_eval (u : E → EReal) (x : E) :
      (TauCeti.subdifferential (topDualPairing ℝ E).flip u x).Nonempty ↔
        (TauCeti.subdifferential (evaluationPairing E) u x).Nonempty := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
        topDualPairing_apply, evaluationPairing_apply] using hy
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
        topDualPairing_apply, evaluationPairing_apply] using hy
  have hclosure_f : closure {x : E |
      (TauCeti.subdifferential (evaluationPairing E) f x).Nonempty} =
      closure {x : E | f x ≠ ⊤} := by
    simpa only [hdual_eval] using
      TauCeti.closure_dom_subdifferential_eq hf_prop hf_lsc hf_conv
  have hclosure_g : closure {x : E |
      (TauCeti.subdifferential (evaluationPairing E) g x).Nonempty} =
      closure {x : E | g x ≠ ⊤} := by
    simpa only [hdual_eval] using
      TauCeti.closure_dom_subdifferential_eq hg_prop hg_lsc hg_conv
  have hdom_closure : closure {x : E | f x ≠ ⊤} = closure {x : E | g x ≠ ⊤} := by
    rw [← hclosure_f, ← hclosure_g]
    exact congrArg closure hdom_eq
  let Df : Set E := {x : E | f x ≠ ⊤}
  let Dg : Set E := {x : E | g x ≠ ⊤}
  have hDf_conv : Convex ℝ Df := TauCeti.convex_setOf_ne_top hf_conv
  have hDg_conv : Convex ℝ Dg := TauCeti.convex_setOf_ne_top hg_conv
  have hInt_eq : interior Df = interior Dg := by
    calc
      interior Df = interior (closure Df) :=
        (hDf_conv.interior_closure_eq_interior_of_nonempty_interior hf_int).symm
      _ = interior (closure Dg) := congrArg interior hdom_closure
      _ = interior Dg := hDg_conv.interior_closure_eq_interior_of_nonempty_interior hg_int
  let Ω : Set E := interior Df
  have hΩ : IsOpen Ω := isOpen_interior
  have hΩc : IsPreconnected Ω := hDf_conv.interior.isPreconnected
  have hf_cont' : ContinuousOn (fun x => (f x).toReal) Ω := by
    exact hf_cont
  have hg_cont' : ContinuousOn (fun x => (g x).toReal) Ω := by
    rw [show Ω = interior Df from rfl, hInt_eq]
    exact hg_cont
  have hΩf : Ω ⊆ interior Df := subset_rfl
  have hΩg : Ω ⊆ interior Dg := by rw [show Ω = interior Df from rfl, hInt_eq]
  exact dualSubdifferentialGraph_eq_on_open_of_eq
    hf_prop hg_prop hf_lsc hf_conv hg_conv hΩ hΩc hΩf hΩg hf_cont' hg_cont' hgraph

/-- Global additive-constant uniqueness when the effective domains coincide and have nonempty
interior.  The common-interior identity extends to every domain point by Rockafellar's radial
continuity theorem, and the common-domain hypothesis handles the exterior value `⊤`. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_nonempty_interior
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_int : (interior {x | f x ≠ ⊤}).Nonempty)
    (hg_int : (interior {x | g x ≠ ⊤}).Nonempty)
    (hf_cont : ContinuousOn (fun x => (f x).toReal) (interior {x | f x ≠ ⊤}))
    (hg_cont : ContinuousOn (fun x => (g x).toReal) (interior {x | g x ≠ ⊤}))
    (hdom : {x | f x ≠ ⊤} = {x | g x ≠ ⊤}) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  constructor
  · intro hgraph
    obtain ⟨c, hΩeq⟩ := dualSubdifferentialGraph_eq_on_common_interior
      hf_prop hg_prop hf_lsc hg_lsc hf_conv hg_conv hf_int hg_int hf_cont hg_cont hgraph
    obtain ⟨z, hz⟩ := hf_int
    have hzf : f z ≠ ⊤ := interior_subset hz
    have hzg : g z ≠ ⊤ := by
      have hzD : z ∈ {x | f x ≠ ⊤} := hzf
      exact (Set.ext_iff.mp hdom z).mp hzD
    have hline_mem (x : E) (hx : f x ≠ ⊤) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        (1 - t) • x + t • z ∈ interior {x | f x ≠ ⊤} := by
      have hmem := (TauCeti.convex_setOf_ne_top hf_conv).combo_interior_closure_mem_interior hz
        (subset_closure hx) (a := t) (b := 1 - t) ht0 (sub_nonneg.mpr ht1.le) (by ring)
      convert hmem using 1 ; module
    have hline_eq (x : E) (hx : f x ≠ ⊤) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        f ((1 - t) • x + t • z) =
          g ((1 - t) • x + t • z) + (c : EReal) := by
      exact hΩeq (hline_mem x hx t ht0 ht1)
    have hvalue (x : E) (hx : f x ≠ ⊤) :
        f x = g x + (c : EReal) := by
      have htf := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hf_conv hf_lsc hf_prop.ne_bot
        (y := x) hzf
      have htg := ConvexAnalysis.tendsto_lineMap_of_convex_lsc hg_conv hg_lsc hg_prop.ne_bot
        (y := x) hzg
      have hgx : g x ≠ ⊤ := by
        have hxD : x ∈ {x | f x ≠ ⊤} := hx
        exact (Set.ext_iff.mp hdom x).mp hxD
      have hev : (fun t : ℝ ↦ g ((1 - t) • x + t • z) + (c : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun t : ℝ ↦ f ((1 - t) • x + t • z)) := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        exact (hline_eq x hx t ht.1 ht.2).symm
      have hc : Tendsto (fun _ : ℝ ↦ (c : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (c : EReal)) :=
        tendsto_const_nhds
      have htg' : Tendsto (fun t : ℝ ↦
          g ((1 - t) • x + t • z) + (c : EReal)) (𝓝[>] (0 : ℝ))
          (𝓝 (g x + (c : EReal))) :=
        by
          simpa [Function.comp_def] using
            (EReal.continuousAt_add (Or.inl hgx) (Or.inl (hg_prop.ne_bot x))).tendsto.comp
              (htg.prodMk_nhds hc)
      exact tendsto_nhds_unique htf (htg'.congr' hev)
    refine ⟨c, funext fun x => ?_⟩
    by_cases hx : f x ≠ ⊤
    · exact hvalue x hx
    · have hg_top : g x = ⊤ := by
        rw [← not_ne_iff]
        intro hxg
        have hxD : x ∈ {x | g x ≠ ⊤} := hxg
        exact hx ((Set.ext_iff.mp hdom x).mpr hxD)
      have hf_top : f x = ⊤ := not_ne_iff.mp hx
      rw [hf_top, hg_top]
      simp
  · rintro ⟨c, rfl⟩
    exact dualSubdifferentialGraph_add_const g c

/-- **Finite-dimensional boundary uniqueness without pointwise subgradient hypotheses.** If two proper closed convex
potentials have the same effective domain with nonempty interior and the same continuous-dual
subdifferential graph, then they differ by one finite additive constant on the whole space.
Continuity on the interior is derived from convexity, and the values at every boundary point are
then recovered by the radial lower-semicontinuity argument in
`dualSubdifferentialGraph_eq_iff_exists_add_const_of_nonempty_interior`. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_common_domain_finiteDimensional
    {f g : E → EReal} [CompleteSpace E] [FiniteDimensional ℝ E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_int : (interior {x | f x ≠ ⊤}).Nonempty)
    (hdom : {x | f x ≠ ⊤} = {x | g x ≠ ⊤}) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  have hg_int : (interior {x | g x ≠ ⊤}).Nonempty := by
    rw [← hdom]
    exact hf_int
  have hf_cont : ContinuousOn (fun x => (f x).toReal) (interior {x | f x ≠ ⊤}) := by
    exact (TauCeti.convexOn_toReal hf_conv hf_prop.ne_bot).continuousOn_intrinsicInterior.mono
      interior_subset_intrinsicInterior
  have hg_cont : ContinuousOn (fun x => (g x).toReal) (interior {x | g x ≠ ⊤}) := by
    exact (TauCeti.convexOn_toReal hg_conv hg_prop.ne_bot).continuousOn_intrinsicInterior.mono
      interior_subset_intrinsicInterior
  exact dualSubdifferentialGraph_eq_iff_exists_add_const_of_nonempty_interior
    hf_prop hg_prop hf_lsc hg_lsc hf_conv hg_conv hf_int hg_int hf_cont hg_cont hdom

theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_strongConvex
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    {μ ν : ℝ} (hf_sc : TauCeti.IsStrongConvexEReal μ f)
    (hg_sc : TauCeti.IsStrongConvexEReal ν g) (hμ : 0 < μ) (hν : 0 < ν) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g ↔
      ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) := by
  constructor
  · intro hgraph
    have hgraphStrong :
        TauCeti.subdifferential TauCeti.strongDualPairing f =
          TauCeti.subdifferential TauCeti.strongDualPairing g := by
      funext x
      ext y
      have hp := Set.ext_iff.mp hgraph (x, y)
      change (y ∈ TauCeti.subdifferential (evaluationPairing E) f x ↔
        y ∈ TauCeti.subdifferential (evaluationPairing E) g x) at hp
      change (y ∈ TauCeti.subdifferential TauCeti.strongDualPairing f x ↔
        y ∈ TauCeti.subdifferential TauCeti.strongDualPairing g x)
      simpa only [TauCeti.mem_subdifferential_iff, evaluationPairing_apply,
        TauCeti.strongDualPairing_apply] using hp
    let F : StrongDual ℝ E → ℝ := fun ξ ↦
      (TauCeti.fenchelConjugate TauCeti.strongDualPairing f ξ).toReal
    let G : StrongDual ℝ E → ℝ := fun ξ ↦
      (TauCeti.fenchelConjugate TauCeti.strongDualPairing g ξ).toReal
    have hFdiff : Differentiable ℝ F := by
      dsimp only [F]
      exact Convex.differentiable_toReal_fenchelConjugate hf_prop hf_lsc hf_sc hμ
    have hGdiff : Differentiable ℝ G := by
      dsimp only [G]
      exact Convex.differentiable_toReal_fenchelConjugate hg_prop hg_lsc hg_sc hν
    have hderiv : ∀ ξ, fderiv ℝ F ξ = fderiv ℝ G ξ := by
      intro ξ
      obtain ⟨xf, hxf, hxf_unique⟩ :=
        Convex.existsUnique_mem_subdifferential_strongDual hf_prop hf_lsc hf_sc hμ ξ
      have hxg : ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing g xf := by
        rw [← hgraphStrong]
        exact hxf
      have hxf' := Convex.hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential
        hf_prop hf_lsc hf_sc hμ hxf
      have hxg' := Convex.hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential
        hg_prop hg_lsc hg_sc hν hxg
      exact hxf'.fderiv.trans hxg'.fderiv.symm
    have hzero : ∀ ξ, fderiv ℝ (fun η ↦ F η - G η) ξ = 0 := by
      intro ξ
      rw [fderiv_fun_sub (hFdiff ξ) (hGdiff ξ), hderiv ξ, sub_self]
    let c : ℝ := G 0 - F 0
    have hFG : ∀ ξ, F ξ = G ξ - c := by
      intro ξ
      have hc := is_const_of_fderiv_eq_zero ((hFdiff.sub hGdiff)) hzero ξ 0
      have hc' : F ξ - G ξ = F 0 - G 0 := by simpa only [Pi.sub_apply] using hc
      dsimp only [c] at hc' ⊢
      linarith
    have hfm_f : TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (TauCeti.fenchelConjugate TauCeti.strongDualPairing f) = f := by
      apply TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      · intro ℓ
        exact ⟨ℓ, fun x ↦ TauCeti.strongDualPairing_apply x ℓ⟩
      · exact Convex.convex_epigraph_of_isStrongConvexEReal hf_sc hμ.le
      · exact hf_lsc
      · exact hf_prop.ne_bot
    have hfm_g : TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (TauCeti.fenchelConjugate TauCeti.strongDualPairing g) = g := by
      apply TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      · intro ℓ
        exact ⟨ℓ, fun x ↦ TauCeti.strongDualPairing_apply x ℓ⟩
      · exact Convex.convex_epigraph_of_isStrongConvexEReal hg_sc hν.le
      · exact hg_lsc
      · exact hg_prop.ne_bot
    have hconj : ∀ ξ, TauCeti.fenchelConjugate TauCeti.strongDualPairing f ξ =
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g ξ + ((-c : ℝ) : EReal) := by
      intro ξ
      have hftop := Convex.fenchelConjugate_strongDualPairing_ne_top hf_prop hf_lsc hf_sc hμ ξ
      have hgtop := Convex.fenchelConjugate_strongDualPairing_ne_top hg_prop hg_lsc hg_sc hν ξ
      have hfbot := Convex.fenchelConjugate_strongDualPairing_ne_bot hf_prop ξ
      have hgbot := Convex.fenchelConjugate_strongDualPairing_ne_bot hg_prop ξ
      rw [← EReal.coe_toReal hftop hfbot, ← EReal.coe_toReal hgtop hgbot]
      dsimp only [F, G] at hFG
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      have h := hFG ξ
      linarith
    refine ⟨c, funext fun x ↦ ?_⟩
    calc
      f x = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing f) x := (congrFun hfm_f x).symm
      _ = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
          (fun ξ ↦ TauCeti.fenchelConjugate TauCeti.strongDualPairing g ξ + ((-c : ℝ) : EReal)) x := by
            congr 1
            funext ξ
            exact hconj ξ
      _ = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing g) x - ((-c : ℝ) : EReal) :=
            TauCeti.fenchelConjugate_add_const TauCeti.strongDualPairing.flip _ (-c) x
      _ = g x + (c : EReal) := by
        rw [congrFun hfm_g x]
        simp only [sub_eq_add_neg, EReal.coe_neg, neg_neg]
  · rintro ⟨c, rfl⟩
    exact dualSubdifferentialGraph_add_const g c

theorem dualSubdifferentialGraph_eq_of_strongConvex_potential
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    {μ ν : ℝ} (hf_sc : TauCeti.IsStrongConvexEReal μ f)
    (hg_sc : TauCeti.IsStrongConvexEReal ν g) (hμ : 0 < μ) (hν : 0 < ν)
    (hfg : ∃ c : ℝ, f = fun x ↦ g x + (c : EReal)) :
    dualSubdifferentialGraph f = dualSubdifferentialGraph g :=
  (dualSubdifferentialGraph_eq_iff_exists_add_const_of_strongConvex
    hf_prop hg_prop hf_lsc hg_lsc hf_sc hg_sc hμ hν).mpr hfg

theorem exists_add_const_of_dualSubdifferentialGraph_eq_of_strongConvex
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    {μ ν : ℝ} (hf_sc : TauCeti.IsStrongConvexEReal μ f)
    (hg_sc : TauCeti.IsStrongConvexEReal ν g) (hμ : 0 < μ) (hν : 0 < ν)
    (hgraph : dualSubdifferentialGraph f = dualSubdifferentialGraph g) :
    ∃ c : ℝ, f = fun x ↦ g x + (c : EReal) :=
  (dualSubdifferentialGraph_eq_iff_exists_add_const_of_strongConvex
    hf_prop hg_prop hf_lsc hg_lsc hf_sc hg_sc hμ hν).mp hgraph

def dualTranslateRelation (Γ : Set (E × StrongDual ℝ E)) (q : StrongDual ℝ E) :
    Set (E × StrongDual ℝ E) :=
  {p | (p.1, p.2 - q) ∈ Γ}

@[simp]
theorem mem_dualTranslateRelation_iff {Γ : Set (E × StrongDual ℝ E)} {q : StrongDual ℝ E}
    {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualTranslateRelation Γ q ↔ (x, y - q) ∈ Γ :=
  Iff.rfl

theorem dualTranslateRelation_zero (Γ : Set (E × StrongDual ℝ E)) :
    dualTranslateRelation Γ 0 = Γ := by
  ext p
  rcases p with ⟨x, y⟩
  simp [dualTranslateRelation]

theorem dualTranslateRelation_translate (Γ : Set (E × StrongDual ℝ E))
    (q r : StrongDual ℝ E) :
    dualTranslateRelation (dualTranslateRelation Γ q) r =
      dualTranslateRelation Γ (q + r) := by
  ext p
  rcases p with ⟨x, y⟩
  simp [dualTranslateRelation, sub_sub, add_comm]

theorem dualTranslateRelation_subset_iff {Γ Δ : Set (E × StrongDual ℝ E)}
    (q : StrongDual ℝ E) :
    dualTranslateRelation Γ q ⊆ dualTranslateRelation Δ q ↔ Γ ⊆ Δ := by
  constructor
  · intro h p hp
    have hpq : (p.1, p.2 + q) ∈ dualTranslateRelation Γ q := by
      change (p.1, p.2 + q - q) ∈ Γ
      simp [hp]
    have hmem := h hpq
    simpa [dualTranslateRelation] using hmem
  · intro h p hp
    exact h (by simpa [dualTranslateRelation] using hp)

theorem dualTranslateRelation_eq_iff {Γ Δ : Set (E × StrongDual ℝ E)}
    (q : StrongDual ℝ E) :
    dualTranslateRelation Γ q = dualTranslateRelation Δ q ↔ Γ = Δ := by
  constructor
  · intro h
    exact Set.Subset.antisymm
      ((dualTranslateRelation_subset_iff q).mp (h.le))
      ((dualTranslateRelation_subset_iff q).mp (h.ge))
  · intro h
    rw [h]

theorem dualTranslateRelation_dualSubdifferentialGraph (f : E → EReal)
    (q : StrongDual ℝ E) (c : ℝ) :
    dualTranslateRelation (dualSubdifferentialGraph f) q =
      dualSubdifferentialGraph (fun x ↦ f x + ((q x + c : ℝ) : EReal)) := by
  ext p
  rcases p with ⟨x, y⟩
  change y - q ∈ TauCeti.subdifferential (evaluationPairing E) f x ↔
    y ∈ TauCeti.subdifferential (evaluationPairing E)
      (fun z ↦ f z + ((q z + c : ℝ) : EReal)) x
  simpa only [evaluationPairing_apply] using
    (TauCeti.mem_subdifferential_add_affine_iff (evaluationPairing E) (f := f)
      (x := x) (y := y) q c).symm

theorem dualSubdifferentialGraph_affine_shift_cyclic (f : E → EReal)
    (q : StrongDual ℝ E) (c : ℝ) :
    IsCyclicallyMonotone
      (dualTranslateRelation (dualSubdifferentialGraph f) q) := by
  rw [dualTranslateRelation_dualSubdifferentialGraph f q c]
  exact isCyclicallyMonotone_dualSubdifferentialGraph _

theorem dualSubdifferentialGraph_affine_shift_monotone (f : E → EReal)
    (q : StrongDual ℝ E) (c : ℝ) :
    IsMonotoneRelation
      (dualTranslateRelation (dualSubdifferentialGraph f) q) := by
  exact (dualSubdifferentialGraph_affine_shift_cyclic f q c).isMonotoneRelation

theorem mem_dualSubdifferentialGraph_iff_subgradient_inequality
    {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    (x, y) ∈ dualSubdifferentialGraph f ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z, f x + (y (z - x) : EReal) ≤ f z :=
  mem_subdifferential_iff

theorem dualSubdifferentialGraph_mem_finite_of_nonempty
    {f : E → EReal} (hne : (dualSubdifferentialGraph f).Nonempty) :
    ∃ x, f x ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨p.1, (mem_dualSubdifferentialGraph_finite hp).2⟩

theorem isCyclicallyMonotone_iff_exists_dualSubdifferentialGraph (Γ : Set (E × StrongDual ℝ E)) :
    IsCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ ⊆ dualSubdifferentialGraph f := by
  simpa only [dualSubdifferentialGraph] using
    (isCyclicallyMonotone_iff_exists_subdifferential Γ)

theorem isMaximalCyclicallyMonotone_iff_exists_dualSubdifferentialGraph_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ = dualSubdifferentialGraph f :=
  isMaximalCyclicallyMonotone_iff_exists_subdifferential_eq

theorem IsMaximalCyclicallyMonotone.exists_dualSubdifferentialGraph_eq
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ) :
    ∃ f : E → EReal, Γ = dualSubdifferentialGraph f := by
  obtain ⟨f, hbot, htop, hconv, hlsc, hEq⟩ :=
    (isMaximalCyclicallyMonotone_iff_exists_dualSubdifferentialGraph_eq (E := E)).mp hΓ
  exact ⟨f, hEq⟩

theorem operatorOfRelation_dualTranslateRelation
    (Γ : Set (E × StrongDual ℝ E)) (q : StrongDual ℝ E) (x : E) :
    operatorOfRelation (dualTranslateRelation Γ q) x =
      {y | (x, y - q) ∈ Γ} := by
  ext y
  rfl

theorem dualTranslateRelation_empty (q : StrongDual ℝ E) :
    dualTranslateRelation (∅ : Set (E × StrongDual ℝ E)) q = ∅ := by
  ext p
  simp [dualTranslateRelation]

theorem dualTranslateRelation_nonempty_iff {Γ : Set (E × StrongDual ℝ E)}
    (q : StrongDual ℝ E) :
    (dualTranslateRelation Γ q).Nonempty ↔ Γ.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(p.1, p.2 - q), hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨(p.1, p.2 + q), by simpa [dualTranslateRelation] using hp⟩

theorem IsMaximalCyclicallyMonotone.mem_of_cyclic_insert
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {p : E × StrongDual ℝ E}
    (hp : IsCyclicallyMonotone (insert p Γ)) : p ∈ Γ := by
  apply hΓ.2 (insert p Γ) hp (Set.subset_insert p Γ)
  exact Set.mem_insert _ _

theorem IsMaximalCyclicallyMonotone.insert_iff
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    (p : E × StrongDual ℝ E) :
    IsCyclicallyMonotone (insert p Γ) ↔ p ∈ Γ := by
  constructor
  · exact hΓ.mem_of_cyclic_insert
  · intro hp
    rw [Set.insert_eq_of_mem hp]
    exact hΓ.1

theorem IsMaximalCyclicallyMonotone.eq_of_cyclic_subset
    {Γ Δ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    (hΔ : IsCyclicallyMonotone Δ) (hsub : Γ ⊆ Δ) : Γ = Δ := by
  exact Set.Subset.antisymm hsub (hΓ.2 Δ hΔ hsub)

theorem IsMaximalCyclicallyMonotone.eq_of_operator_subset
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {T : E → Set (StrongDual ℝ E)}
    (hT : IsCyclicallyMonotone (graphOfOperator T))
    (hsub : ∀ x, operatorOfRelation Γ x ⊆ T x) :
    Γ = graphOfOperator T := by
  apply hΓ.eq_of_cyclic_subset hT
  intro p hp
  exact hsub p.1 hp

theorem IsMaximalMonotoneRelation.mem_of_monotone
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalMonotoneRelation Γ)
    {x : E} {y : StrongDual ℝ E}
    (hrel : ∀ ⦃z : E⦄ ⦃q : StrongDual ℝ E⦄, (z, q) ∈ Γ →
      0 ≤ (q - y) (z - x)) : (x, y) ∈ Γ := by
  change MonotoneOperator.IsDualMaximalMonotone (operatorOfRelation Γ) at hΓ
  have hmem : y ∈ operatorOfRelation Γ x :=
    MonotoneOperator.IsDualMaximalMonotone.mem_of_monotone hΓ (by
      intro z q hq
      exact hrel hq)
  exact hmem

theorem IsMaximalMonotoneRelation.eq_of_subset
    {Γ Δ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalMonotoneRelation Γ)
    (hΔ : IsMonotoneRelation Δ) (hsub : Γ ⊆ Δ) : Γ = Δ := by
  apply Set.Subset.antisymm hsub
  intro p hp
  apply hΓ.mem_of_monotone
  intro q z hq
  have hval := hΔ (x₁ := q) (p₁ := z) (x₂ := p.1) (p₂ := p.2) (hsub hq) hp
  have hEq : (p.2 - z) (p.1 - q) = (z - p.2) (q - p.1) := by
    simp [sub_eq_add_neg, map_add, map_neg, neg_apply]
    ring
  rw [← hEq]
  exact hval

theorem isMaximalMonotoneRelation_dualSubdifferentialGraph_eq_of_subset
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : dualSubdifferentialGraph f ⊆ Γ)
    (hmono : IsMonotoneRelation Γ) :
    Γ = dualSubdifferentialGraph f := by
  have hmax := isMaximalMonotoneRelation_dualSubdifferential hf hlsc hconv
  have hsubOp : ∀ x, operatorOfRelation (dualSubdifferentialGraph f) x ⊆
      operatorOfRelation Γ x :=
    (relation_subset_iff_operator_subset.mp hΓ)
  have hdualmono := hmono
  have hop := MonotoneOperator.IsDualMaximalMonotone.eq_of_subset hmax
    (isMonotoneRelation_iff_operatorOfRelation.mp hmono) hsubOp
  exact relation_eq_iff_operator_eq.mpr hop.symm

theorem isMaximalCyclicallyMonotone_of_eq_dualSubdifferentialGraph
    {f : E → EReal} [CompleteSpace E] (hf : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {Γ : Set (E × StrongDual ℝ E)}
    (hEq : Γ = dualSubdifferentialGraph f) :
    IsMaximalCyclicallyMonotone Γ := by
  rw [hEq]
  exact isMaximalCyclicallyMonotone_dualSubdifferential hf hlsc hconv

theorem IsMaximalCyclicallyMonotone.eq_of_contained_potential
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    Γ = dualSubdifferentialGraph f := by
  exact hΓ.eq_subdifferential hsub

theorem isCyclicallyMonotone_of_subset_dualSubdifferentialGraph
    {Γ : Set (E × StrongDual ℝ E)} {f : E → EReal}
    (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    IsCyclicallyMonotone Γ := by
  exact (isCyclicallyMonotone_dualSubdifferentialGraph f).mono hsub

theorem isMonotoneRelation_of_subset_dualSubdifferentialGraph
    {Γ : Set (E × StrongDual ℝ E)} {f : E → EReal}
    (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    IsMonotoneRelation Γ := by
  exact (isCyclicallyMonotone_of_subset_dualSubdifferentialGraph hsub).isMonotoneRelation

theorem dualSubdifferentialGraph_nonempty_of_proper_lsc_convex
    {f : E → EReal} [CompleteSpace E] (hf_prop : TauCeti.IsProper f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    (dualSubdifferentialGraph f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  obtain ⟨x, y, -, hy, -⟩ := TauCeti.exists_mem_subdifferential_norm_sub_le
    hf_prop hf_lsc hf_conv hx₀ (show (0 : ℝ) < 1 by norm_num)
  have hy' : y ∈ TauCeti.subdifferential (evaluationPairing E) f x := by
    simpa only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply,
      topDualPairing_apply, evaluationPairing_apply] using hy
  exact ⟨(x, y), hy'⟩

theorem IsMaximalCyclicallyMonotone.operator_mem_of_monotone
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ)
    {x : E} {y : StrongDual ℝ E}
    (hrel : ∀ ⦃z : E⦄ ⦃q : StrongDual ℝ E⦄, (z, q) ∈ Γ →
      0 ≤ (q - y) (z - x)) : y ∈ operatorOfRelation Γ x := by
  exact hΓ.isMaximalMonotoneRelation.mem_of_monotone hrel

theorem IsMaximalCyclicallyMonotone.pair_mem_of_monotone
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hΓ : IsMaximalCyclicallyMonotone Γ)
    {x : E} {y : StrongDual ℝ E}
    (hrel : ∀ ⦃z : E⦄ ⦃q : StrongDual ℝ E⦄, (z, q) ∈ Γ →
      0 ≤ (q - y) (z - x)) : (x, y) ∈ Γ := by
  exact hΓ.operator_mem_of_monotone hrel

theorem isMaximalCyclicallyMonotone_iff_pair_mem_of_monotone
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone Γ ↔
      IsCyclicallyMonotone Γ ∧
        ∀ x y, (∀ ⦃z⦄ ⦃q⦄, (z, q) ∈ Γ → 0 ≤ (q - y) (z - x)) → (x, y) ∈ Γ := by
  constructor
  · intro hΓ
    exact ⟨hΓ.1, fun x y hrel ↦ hΓ.pair_mem_of_monotone hrel⟩
  · rintro ⟨hcyc, hmem⟩
    refine ⟨hcyc, fun Δ hΔ hsub p hp ↦ ?_⟩
    apply hmem p.1 p.2
    intro z q hz
    have hval := hΔ.isMonotoneRelation (x₁ := z) (p₁ := q) (x₂ := p.1) (p₂ := p.2)
      (hsub hz) hp
    have hEq : (p.2 - q) (p.1 - z) = (q - p.2) (z - p.1) := by
      simp [sub_eq_add_neg, map_add, map_neg, neg_apply]
      ring
    rw [← hEq]
    exact hval

theorem isMaximalCyclicallyMonotone_dualSubdifferentialGraph_iff
    {f : E → EReal} [CompleteSpace E] :
    IsMaximalCyclicallyMonotone (dualSubdifferentialGraph f) ↔
      IsMaximalMonotoneRelation (dualSubdifferentialGraph f) := by
  constructor
  · intro h
    exact h.isMaximalMonotoneRelation
  · intro h
    refine ⟨isCyclicallyMonotone_dualSubdifferentialGraph f, ?_⟩
    intro Δ hΔ hsub p hp
    have hmono : IsMonotoneRelation Δ := hΔ.isMonotoneRelation
    exact (IsMaximalMonotoneRelation.eq_of_subset h hmono hsub) ▸ hp

theorem dualSubdifferentialGraph_eq_of_maximal_cyclic_and_contained
    {Γ : Set (E × StrongDual ℝ E)} (hΓ : IsMaximalCyclicallyMonotone Γ)
    {f : E → EReal} (hsub : Γ ⊆ dualSubdifferentialGraph f) :
    dualSubdifferentialGraph f = Γ :=
  (hΓ.eq_of_contained_potential hsub).symm

/-- A nonempty subdifferential relation is exactly the existence of one subgradient pair. -/
theorem dualSubdifferentialGraph_nonempty_iff_exists_mem {f : E → EReal} :
    (dualSubdifferentialGraph f).Nonempty ↔
      ∃ x : E, ∃ y : StrongDual ℝ E,
        y ∈ TauCeti.subdifferential (evaluationPairing E) f x := by
  constructor
  · rintro ⟨⟨x, y⟩, hy⟩
    exact ⟨x, y, hy⟩
  · rintro ⟨x, y, hy⟩
    exact ⟨(x, y), hy⟩

theorem isMaximalCyclicallyMonotone_iff_isMaximalMonotoneRelation_of_cyclic
    {Γ : Set (E × StrongDual ℝ E)} [CompleteSpace E]
    (hcyc : IsCyclicallyMonotone Γ) :
    IsMaximalCyclicallyMonotone Γ ↔ IsMaximalMonotoneRelation Γ := by
  constructor
  · intro h
    exact h.isMaximalMonotoneRelation
  · intro h
    exact ⟨hcyc, fun Δ hΔ hsub p hp ↦
      (h.eq_of_subset hΔ.isMonotoneRelation (relation_subset_iff_operator_subset.mpr
        (fun x y hy ↦ hsub hy))).symm ▸ hp⟩

theorem dualTranslateRelation_dualSubdifferentialGraph_add_const
    (f : E → EReal) (q : StrongDual ℝ E) (c d : ℝ) :
    dualTranslateRelation (dualSubdifferentialGraph (fun x ↦ f x + (d : EReal))) q =
      dualSubdifferentialGraph (fun x ↦ f x + ((q x + (c + d) : ℝ) : EReal)) := by
  rw [dualTranslateRelation_dualSubdifferentialGraph
    (fun x ↦ f x + (d : EReal)) q c]
  congr 1
  funext x
  simp only [EReal.coe_add, add_assoc, add_comm, add_left_comm]

theorem dualSubdifferentialGraph_eq_of_strongConvex_graph_eq_value
    {f g : E → EReal} [CompleteSpace E]
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    {μ ν : ℝ} (hf_sc : TauCeti.IsStrongConvexEReal μ f)
    (hg_sc : TauCeti.IsStrongConvexEReal ν g) (hμ : 0 < μ) (hν : 0 < ν)
    {x₀ : E} (hf₀ : f x₀ ≠ ⊤)
    (hvalue : f x₀ = g x₀)
    (hgraph : dualSubdifferentialGraph f = dualSubdifferentialGraph g) :
    f = g := by
  obtain ⟨c, hfc⟩ :=
    exists_add_const_of_dualSubdifferentialGraph_eq_of_strongConvex
      hf_prop hg_prop hf_lsc hg_lsc hf_sc hg_sc hμ hν hgraph
  have hg₀_top : g x₀ ≠ ⊤ := by
    intro hg_top
    have : f x₀ = ⊤ := by simp [hvalue, hg_top]
    exact hf₀ this
  have hg₀_bot : g x₀ ≠ ⊥ := hg_prop.ne_bot x₀
  have hc_zero : c = 0 := by
    have hpoint := congrFun hfc x₀
    rw [hvalue] at hpoint
    rw [← EReal.coe_toReal hg₀_top hg₀_bot, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hpoint
    linarith
  simpa [hc_zero] using hfc

theorem isCyclicallyMonotone_dualTranslateRelation_of_eq
    {Γ : Set (E × StrongDual ℝ E)} (q : StrongDual ℝ E)
    (hΓ : Γ = dualSubdifferentialGraph (fun _ ↦ (0 : EReal))) :
    IsCyclicallyMonotone (dualTranslateRelation Γ q) := by
  rw [hΓ, dualTranslateRelation_dualSubdifferentialGraph
    (fun x ↦ (0 : EReal)) q 0]
  exact isCyclicallyMonotone_dualSubdifferentialGraph _

theorem isMonotoneRelation_iff_pairwise
    {Γ : Set (E × StrongDual ℝ E)} :
    IsMonotoneRelation Γ ↔
      ∀ p q, p ∈ Γ → q ∈ Γ → 0 ≤ (q.2 - p.2) (q.1 - p.1) := by
  constructor
  · intro h p q hp hq
    exact h hp hq
  · intro h x₁ x₂ p₁ p₂ hp₁ hp₂
    exact h (x₁, p₁) (x₂, p₂) hp₁ hp₂

/-- **Arbitrary-domain Banach uniqueness under domain subgradients.** If two proper lower-semicontinuous
convex potentials have equal continuous-dual subdifferential graphs, and every point of each effective
domain admits a continuous-dual subgradient, then their effective domains coincide and the
potentials differ by one finite additive constant. The domain need not have nonempty ambient
interior. The proof applies the secant-slope argument on each finite line segment and uses radial
lower-semicontinuity at its endpoints. -/
theorem dualSubdifferentialGraph_eq_iff_exists_add_const_of_subdifferential_nonempty_on_domain
    {f g : E → EReal} [CompleteSpace E]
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
