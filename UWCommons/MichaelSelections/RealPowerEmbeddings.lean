module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import PaperLib.Topology.Metrizable.HilbertCube

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.TietzeExtension
import TauCeti.Topology.MetricSpace.Kuratowski
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Banach and real-power embeddings for metric factorization

Ernest Michael, *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Lemma 4.1, p. 795,
<https://doi.org/10.2140/pjm.1953.3.789>.

Every metrizable space embeds in a real Banach space. A completely
metrizable space has a closed embedding. Every separable metrizable
space embeds in a countable product of real lines, with a closed
embedding if the space is completely metrizable.

For Lemma 4.3 in the separable completely metrizable case, extend into
that countable real power by the Tietze theorem. An arbitrary closed
subset of a normal source may be used. This gives the separable
factorization behind the extension applications of *Continuous
Selections. I*, <https://doi.org/10.2307/1969615>, footnote 3 and §3.
-/

public section

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

universe u

/-- Lemma 4.1, Banach embedding. The metric can be retained on the
source, and the image is closed when it is complete. -/
theorem exists_isometry_into_realBanach (M : Type u) [MetricSpace M] :
    ∃ e : M → (M →ᵇ ℝ), Isometry e ∧ (CompleteSpace M → IsClosed (range e)) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    let e : M → M →ᵇ ℝ := isEmptyElim
    exact ⟨e, Isometry.of_dist_eq (fun x ↦ isEmptyElim x),
      fun _ ↦ by rw [range_eq_empty]; exact isClosed_empty⟩
  | inr h =>
    obtain ⟨o⟩ := h
    let e := TauCeti.kuratowskiEmbedding o
    have he := TauCeti.isometry_kuratowskiEmbedding o
    exact ⟨e, he, fun _ ↦ he.isClosedEmbedding.isClosed_range⟩

/-- Lemma 4.1, embedding a separable metrizable space in a countable
power of the real line. -/
theorem exists_isEmbedding_countableRealPower (M : Type*) [TopologicalSpace M]
    [MetrizableSpace M] [SeparableSpace M] : ∃ e : M → ℕ → ℝ, IsEmbedding e := by
  obtain ⟨e, he⟩ := exists_isEmbedding_hilbertCube M
  have hi : IsEmbedding (fun v : HilbertCube ↦ fun n : ℕ ↦ (v n : ℝ)) :=
    IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal
  exact ⟨_, hi.comp he⟩

private theorem exists_continuous_ne_zero_iff_mem_open {X : Type*} [MetricSpace X]
    {U : Set X} (hU : IsOpen U) :
    ∃ v : C(X, ℝ), ∀ x, v x ≠ 0 ↔ x ∈ U := by
  by_cases hc : Uᶜ.Nonempty
  · refine ⟨⟨fun x ↦ Metric.infDist x Uᶜ, Metric.continuous_infDist_pt _⟩, fun x ↦ ?_⟩
    change Metric.infDist x Uᶜ ≠ 0 ↔ x ∈ U
    rw [ne_iff_lt_or_gt, or_iff_right (not_lt_of_ge Metric.infDist_nonneg),
      ← hU.isClosed_compl.notMem_iff_infDist_pos hc]
    simp
  · have hU' : U = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hc)
    simp only [hU', mem_univ, iff_true]
    exact ⟨ContinuousMap.const X 1, fun _ ↦ one_ne_zero⟩

/-- A Gδ subspace of a metrizable space becomes closed on adjoining a
countable family of real coordinates. The first projection recovers the
original subspace inclusion. -/
theorem exists_isClosedEmbedding_graph_countableRealPower {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] {A : Set X} (hA : IsGδ A) :
    ∃ g : C(A, ℕ → ℝ),
      IsClosedEmbedding (fun x : A ↦ (x.val, g x)) := by
  let := metrizableSpaceMetric X
  obtain ⟨U, hU, rfl⟩ := hA.eq_iInter_nat
  choose v hv using fun n ↦ exists_continuous_ne_zero_iff_mem_open (hU n)
  have hn (x : (⋂ n, U n : Set X)) (n : ℕ) : v n x ≠ 0 :=
    (hv n x).2 (mem_iInter.mp x.property n)
  let g : C((⋂ n, U n : Set X), ℕ → ℝ) :=
    ⟨fun x n ↦ (v n x)⁻¹, continuous_pi fun n ↦
      ((v n).continuous.comp continuous_subtype_val).inv₀ (fun x ↦ hn x n)⟩
  have hg : Continuous (fun x : (⋂ n, U n : Set X) ↦ (x.val, g x)) :=
    continuous_subtype_val.prodMk g.continuous
  refine ⟨g, ⟨⟨.of_comp hg continuous_fst IsInducing.subtypeVal,
    fun x y h ↦ Subtype.ext (congrArg Prod.fst h)⟩, ?_⟩⟩
  have heq : range (fun x : (⋂ n, U n : Set X) ↦ (x.val, g x)) =
      ⋂ n, {p : X × (ℕ → ℝ) | v n p.1 * p.2 n = 1} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.mpr fun n ↦ mul_inv_cancel₀ (hn x n)
    · intro hp
      have hmul (n : ℕ) : v n p.1 * p.2 n = 1 := mem_iInter.mp hp n
      have hz (n : ℕ) : v n p.1 ≠ 0 := by
        intro h
        simpa [h] using hmul n
      let x : (⋂ n, U n : Set X) := ⟨p.1, mem_iInter.mpr fun n ↦ (hv n p.1).1 (hz n)⟩
      refine ⟨x, Prod.ext rfl (funext fun n ↦ ?_)⟩
      change (v n p.1)⁻¹ = p.2 n
      apply mul_left_cancel₀ (hz n)
      rw [mul_inv_cancel₀ (hz n), hmul n]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_eq
    (((v n).continuous.comp continuous_fst).mul ((continuous_apply n).comp continuous_snd))
    continuous_const

/-- Lemma 4.1, closed embedding of a separable completely metrizable
space in a countable power of the real line. -/
theorem exists_isClosedEmbedding_countableRealPower (M : Type*) [TopologicalSpace M]
    [IsCompletelyMetrizableSpace M] [SeparableSpace M] :
    ∃ e : M → ℕ → ℝ, IsClosedEmbedding e := by
  obtain ⟨e, he⟩ := exists_isEmbedding_countableRealPower M
  let : IsCompletelyMetrizableSpace (range e) :=
    he.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hA : IsGδ (range e) := TauCeti.isGδ_iff_isCompletelyMetrizableSpace.mpr inferInstance
  obtain ⟨g, hg⟩ := exists_isClosedEmbedding_graph_countableRealPower hA
  let k : ((ℕ → ℝ) × (ℕ → ℝ)) ≃ₜ (ℕ → ℝ) :=
    (Homeomorph.sumPiEquivProdPi ℕ ℕ (fun _ ↦ ℝ)).symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) Equiv.natSumNatEquivNat)
  exact ⟨_, k.isClosedEmbedding.comp (hg.comp he.toHomeomorph.isClosedEmbedding)⟩

/-- The separable complete case of Lemma 4.3. The same countable
real power can be used for every ambient normal domain. -/
theorem exists_closedRealPowerFactor_of_isCompletelyMetrizableSpace {X M : Type*}
    [TopologicalSpace X] [NormalSpace X] [TopologicalSpace M]
    [IsCompletelyMetrizableSpace M] [SeparableSpace M]
    {A : Set X} (hA : IsClosed A) (g : C(A, M)) :
    ∃ (e : M → ℕ → ℝ) (q : C(X, ℕ → ℝ)), IsClosedEmbedding e ∧
      ∀ a : A, q a.val = e (g a) := by
  obtain ⟨e, he⟩ := exists_isClosedEmbedding_countableRealPower M
  let f : C(A, ℕ → ℝ) := ⟨e ∘ g, he.continuous.comp g.continuous⟩
  obtain ⟨q, hq⟩ := f.exists_extension' hA.isClosedEmbedding_subtypeVal
  exact ⟨e, q, he, fun a ↦ congrFun hq a⟩

end UWCommons.MichaelSelections
