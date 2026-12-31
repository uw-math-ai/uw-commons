module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar

import Mathlib.GroupTheory.OrderOfElement

/-!
# Rockafellar's cyclic monotonicity theorem for the continuous dual

This file completes milestone 1, **Real normed space and its continuous dual**,
of `roadmaps/RockafellarCyclicMonotonicity.md`. It formalizes the subdifferential
inclusion in Theorem 1 of R. Tyrrell Rockafellar, *Characterization of the
Subdifferentials of Convex Functions*, Pacific J. Math. **17** (1966), 497–510.
[Author's copy](https://sites.math.washington.edu/~rtr/papers/rtr010-CharSubdiffConvexFn.pdf)

A relation between a real normed space and its continuous dual satisfies
Rockafellar's finite-cycle inequality if and only if it is contained in the
subdifferential graph of a proper convex function that is lower semicontinuous
in the norm topology. The proof uses Tau Ceti's theorem for the transport cost
given by negative evaluation. Convexity is expressed by the real epigraph of
the extended-real potential.
-/

public section

open scoped BigOperators

namespace UWCommons.RockafellarCyclicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The evaluation pairing between a real normed space and its continuous dual. -/
def evaluationPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip

@[simp]
theorem evaluationPairing_apply (x : E) (y : StrongDual ℝ E) :
    evaluationPairing E x y = y x := by rfl

/-- Rockafellar's finite-cycle inequality, with `finRotate` taking the last index to the first. -/
@[expose]
def IsCyclicallyMonotone (Γ : Set (E × StrongDual ℝ E)) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → StrongDual ℝ E),
    (∀ i, (x i, y i) ∈ Γ) → 0 ≤ ∑ i, y i (x i - x (finRotate (n + 1) i))

private theorem sum_sub_nonneg_of_isCyclicallyMonotone {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) {n : ℕ} (x : Fin n → E) (y : Fin n → StrongDual ℝ E)
    (hmem : ∀ i, (x i, y i) ∈ Γ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ ∑ i, y i (x i - x (σ i)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have hpow : σ ^ (m + 1) = 1 := by
    simpa only [hm] using pow_orderOf_eq_one σ
  have hnext (j : Fin (m + 1)) :
      σ ^ (finRotate (m + 1) j).val = σ * σ ^ j.val := by
    by_cases hj : j = Fin.last m
    · subst j
      rw [finRotate_last, Fin.val_zero, pow_zero, ← pow_succ', Fin.val_last, hpow]
    · rw [coe_finRotate_of_ne_last hj, pow_succ']
  let weight (i : Fin n) : ℝ := y i (x i - x (σ i))
  -- Following the permutation for its order gives a closed cycle from every index.
  have hcycle (i : Fin n) : 0 ≤ ∑ j : Fin (m + 1), weight ((σ ^ j.val) i) := by
    simpa only [weight, hnext, Equiv.Perm.mul_apply] using
      hΓ m (fun j ↦ x ((σ ^ j.val) i)) (fun j ↦ y ((σ ^ j.val) i))
        (fun j ↦ hmem ((σ ^ j.val) i))
  have htotal : 0 ≤ ∑ j : Fin (m + 1), ∑ i, weight ((σ ^ j.val) i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ ↦ hcycle i
  -- At every step, the starting indices are reindexed by a power of the permutation.
  simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htotal
  exact (nsmul_nonneg_iff (Nat.succ_ne_zero m)).mp htotal

/-- Rockafellar's cycle inequality is equivalent to Tau Ceti's permutation inequality
for the cost `(x, y) ↦ -y x`. -/
theorem isCyclicallyMonotone_iff_pairingCost (Γ : Set (E × StrongDual ℝ E)) :
    IsCyclicallyMonotone Γ ↔
      TauCeti.IsCyclicallyMonotone (TauCeti.pairingCost (evaluationPairing E)) Γ := by
  simp only [TauCeti.isCyclicallyMonotone_pairingCost_iff, evaluationPairing_apply]
  constructor
  · intro hΓ n x y hmem σ
    have hsum := sum_sub_nonneg_of_isCyclicallyMonotone hΓ x y hmem σ.symm
    simp only [map_sub, Finset.sum_sub_distrib, sub_nonneg] at hsum
    calc
      (∑ i, y (σ i) (x i)) = ∑ i, y i (x (σ.symm i)) := by
        simpa only [Equiv.symm_apply_apply] using
          Equiv.sum_comp σ (fun i ↦ y i (x (σ.symm i)))
      _ ≤ _ := hsum
  · intro hΓ n x y hmem
    have hsum := hΓ (n + 1) x y hmem (finRotate (n + 1)).symm
    simp only [map_sub, Finset.sum_sub_distrib, sub_nonneg]
    calc
      (∑ i, y i (x (finRotate (n + 1) i))) = ∑ i, y ((finRotate (n + 1)).symm i) (x i) := by
        simpa only [Equiv.apply_symm_apply] using
          (Equiv.sum_comp (finRotate (n + 1)).symm (fun i ↦ y i (x (finRotate (n + 1) i)))).symm
      _ ≤ _ := hsum

/-- The empty relation satisfies Rockafellar's finite-cycle condition vacuously.

This specializes Tau Ceti's cost-level empty-set theorem through the pairing-cost bridge. -/
theorem isCyclicallyMonotone_empty :
    IsCyclicallyMonotone (∅ : Set (E × StrongDual ℝ E)) := by
  rw [isCyclicallyMonotone_iff_pairingCost]
  exact TauCeti.isCyclicallyMonotone_empty _

/-- Cyclic monotonicity is inherited by subsets of a relation.

This specializes Tau Ceti's cost-level subset theorem through the pairing-cost bridge. -/
theorem IsCyclicallyMonotone.mono {Γ Δ : Set (E × StrongDual ℝ E)}
    (hΔ : IsCyclicallyMonotone Δ) (hΓ : Γ ⊆ Δ) : IsCyclicallyMonotone Γ := by
  rw [isCyclicallyMonotone_iff_pairingCost] at hΔ ⊢
  exact TauCeti.IsCyclicallyMonotone.mono hΔ hΓ

/-- Every permutation of a finite cyclically monotone family has nonnegative total increment. -/
theorem IsCyclicallyMonotone.sum_sub_nonneg {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) {n : ℕ} (x : Fin n → E)
    (y : Fin n → StrongDual ℝ E) (hmem : ∀ i, (x i, y i) ∈ Γ)
    (σ : Equiv.Perm (Fin n)) :
    0 ≤ ∑ i, y i (x i - x (σ i)) :=
  sum_sub_nonneg_of_isCyclicallyMonotone hΓ x y hmem σ

/-- The finite-cycle condition in pairing form bounds every permuted pairing sum. -/
theorem IsCyclicallyMonotone.pairing_sum_le {Γ : Set (E × StrongDual ℝ E)}
    (hΓ : IsCyclicallyMonotone Γ) (n : ℕ) (x : Fin n → E)
    (y : Fin n → StrongDual ℝ E) (hmem : ∀ i, (x i, y i) ∈ Γ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, y (σ i) (x i) ≤ ∑ i, y i (x i) := by
  have hpair := (isCyclicallyMonotone_iff_pairingCost Γ).mp hΓ
  rw [TauCeti.isCyclicallyMonotone_iff] at hpair
  simpa only [TauCeti.pairingCost_apply, evaluationPairing_apply,
    Finset.sum_neg_distrib, neg_le_neg_iff] using hpair n x y hmem σ

/-- A singleton relation is cyclically monotone. -/
theorem isCyclicallyMonotone_singleton (q : E × StrongDual ℝ E) :
    IsCyclicallyMonotone ({q} : Set (E × StrongDual ℝ E)) := by
  apply (isCyclicallyMonotone_iff_pairingCost _).2
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro n x y hmem σ
  have hy (i : Fin n) : y i = q.2 := by
    have hi : (x i, y i) = q := Set.mem_singleton_iff.mp (hmem i)
    exact congrArg Prod.snd hi
  simp only [TauCeti.pairingCost_apply, evaluationPairing_apply]
  simp only [hy]
  exact le_rfl

/-- The pairing subdifferential consists of the continuous linear functionals satisfying
Rockafellar's subgradient inequality at a point where the potential is finite. -/
theorem mem_subdifferential_iff {f : E → EReal} {x : E} {y : StrongDual ℝ E} :
    y ∈ TauCeti.subdifferential (evaluationPairing E) f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z, f x + (y (z - x) : EReal) ≤ f z :=
  TauCeti.mem_subdifferential_iff (evaluationPairing E)

/-- **Rockafellar's Theorem 1, subdifferential inclusion.**
A relation is cyclically monotone exactly when it is contained in the subdifferential graph of a
proper, convex, lower semicontinuous extended-real function. This is the baseline declaration
mapped as upstream coverage for the 1966 paper in the completion record. -/
theorem isCyclicallyMonotone_iff_exists_subdifferential (Γ : Set (E × StrongDual ℝ E)) :
    IsCyclicallyMonotone Γ ↔
      ∃ f : E → EReal,
        (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
          Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f ∧
          Γ ⊆ {p | p.2 ∈ TauCeti.subdifferential (evaluationPairing E) f p.1} := by
  rw [isCyclicallyMonotone_iff_pairingCost]
  constructor
  · intro hΓ
    by_cases hne : Γ.Nonempty
    · obtain ⟨g, hg⟩ := hΓ.exists_fenchelConjugate_subset_subdifferential
      let f := TauCeti.fenchelConjugate (evaluationPairing E).flip g
      obtain ⟨⟨x, y⟩, hxy⟩ := hne
      have hy : y ∈ TauCeti.subdifferential (evaluationPairing E) f x := hg hxy
      exact ⟨f, TauCeti.apply_ne_bot_of_mem_subdifferential _ hy,
        ⟨x, TauCeti.ne_top_of_mem_subdifferential _ hy⟩,
        TauCeti.convex_epigraph_fenchelConjugate _ g,
        TauCeti.lowerSemicontinuous_fenchelConjugate _ (fun y ↦ y.continuous) g, hg⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨fun _ ↦ 0, fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩, ?_,
        continuous_const.lowerSemicontinuous, Set.empty_subset _⟩
      change Convex ℝ {p : E × ℝ | ((0 : ℝ) : EReal) ≤ (p.2 : EReal)}
      simp only [EReal.coe_le_coe_iff]
      exact convex_halfSpace_ge (LinearMap.snd ℝ E ℝ).isLinear 0
  · rintro ⟨f, _, _, _, _, hsub⟩
    exact
      (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (evaluationPairing E) f).mono hsub

end UWCommons.RockafellarCyclicMonotonicity
