module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Prescribed selections in compact metrizable subsets

The compact-convex selection result of Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382, §3, gives a selection on a normal
space for a lower semicontinuous correspondence with nonempty compact convex
values in a separable Banach space. Together with Example 1.3*, it also
gives the following result. Let $X$ be normal and $E$ a Hausdorff locally
convex real topological vector space. Suppose a lower semicontinuous
correspondence on $X$ has nonempty closed convex values, all contained in
a single compact metrizable subspace of $E$. Every continuous selection on
a closed subset of $X$ extends to a continuous selection on $X$.

A countable family of continuous linear functionals separates points of the
compact subspace. Rescaling the functionals on that subspace and weighting
them by a summable geometric sequence embeds the subspace in `ℓ¹`, where
the compact-convex selection theorem applies.
-/

public section

open Set Topology TopologicalSpace
open scoped ENNReal

namespace UWCommons.MichaelSelections

section CompactMetrizable

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem exists_seq_separating_of_metrizable [SeparatingDual ℝ E]
    {K : Set E} [MetrizableSpace K] (hK : IsCompact K) :
    ∃ l : ℕ → E →L[ℝ] ℝ, ∀ x y : K, x ≠ y → ∃ n, l n x ≠ l n y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (l : E →L[ℝ] ℝ) : Set (K × K) := {p | l p.1 ≠ l p.2}
  let D : Set (K × K) := {p | p.1 ≠ p.2}
  have hU (l : E →L[ℝ] ℝ) : IsOpen (U l) :=
    isOpen_ne_fun (l.continuous.comp (continuous_subtype_val.comp continuous_fst))
      (l.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hcover : D ⊆ ⋃ l, U l := by
    intro p hp
    obtain ⟨l, hl⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ)
      (fun h ↦ hp (Subtype.ext h))
    exact mem_iUnion.mpr ⟨l, hl⟩
  obtain ⟨l, hl⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover U hU hcover
  exact ⟨l, fun x y hxy ↦ mem_iUnion.mp (hl (show (x, y) ∈ D from hxy))⟩

/-- A compact metrizable subspace of a real topological vector space with separating
dual embeds in `ℓ¹(ℕ, ℝ)`. The embedding preserves all convex combinations of pairs
that belong to the subspace. The subspace itself need not be convex. -/
theorem exists_convexCombination_embedding_lp_of_isCompact [SeparatingDual ℝ E]
    {K : Set E} [MetrizableSpace K] (hK : IsCompact K) :
    ∃ e : K → lp (fun _ : ℕ ↦ ℝ) 1, IsEmbedding e ∧
      ∀ (x y : K) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        ∀ h : a • (x : E) + b • (y : E) ∈ K,
          e ⟨a • (x : E) + b • (y : E), h⟩ = a • e x + b • e y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨l, hl⟩ := exists_seq_separating_of_metrizable hK
  let L := lp (fun _ : ℕ ↦ ℝ) 1
  let lK (n : ℕ) : C(K, ℝ) := ⟨fun x ↦ l n x, (l n).continuous.comp continuous_subtype_val⟩
  let w (n : ℕ) : ℝ := (1 / 2) ^ n
  let c (n : ℕ) : ℝ := w n / (1 + ‖lK n‖)
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hc (n : ℕ) : 0 < c n := div_pos (hw n) (by positivity)
  let term (n : ℕ) : C(K, L) :=
    ⟨fun x ↦ lp.single 1 n (c n * lK n x),
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 n).continuous.comp
        (continuous_const.mul (lK n).continuous)⟩
  have hterm (n : ℕ) : ‖term n‖ ≤ w n := by
    apply (ContinuousMap.norm_le (term n) (hw n).le).mpr
    intro x
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (c n * lK n x)‖ ≤ w n
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_mul, Real.norm_of_nonneg (hc n).le]
    calc
      c n * ‖lK n x‖ ≤ c n * (1 + ‖lK n‖) := by
        gcongr
        exact (ContinuousMap.norm_coe_le_norm (lK n) x).trans (by linarith)
      _ = w n := div_mul_cancel₀ _ (by positivity)
  have hwSum : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable term := hwSum.of_norm_bounded hterm
  let e : C(K, L) := ∑' n, term n
  have he (x : K) (n : ℕ) : e x n = c n * l n x := by
    let ev : C(K, L) →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).comp (ContinuousMap.evalCLM ℝ x)
    have heval (m : ℕ) : ev (term m) = if n = m then c m * l m x else 0 := by
      change lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (c m * l m x) n = _
      rw [lp.single_apply, Pi.single_apply]
    calc
      e x n = ∑' m, ev (term m) := (ev.hasSum hs.hasSum).tsum_eq.symm
      _ = c n * l n x := (tsum_congr heval).trans (tsum_ite_eq' n _)
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨n, hn⟩ := hl x y hne
    apply hn
    have h := congrArg (fun z : L ↦ z n) hxy
    rw [he, he] at h
    exact mul_left_cancel₀ (hc n).ne' h
  refine ⟨e, (e.continuous.isClosedEmbedding hinj).isEmbedding, ?_⟩
  intro x y a b _ _ _ h
  apply lp.ext
  funext n
  change e ⟨_, h⟩ n = a * e x n + b * e y n
  rw [he, he, he]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

end CompactMetrizable

section Selection

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- The §3 compact-convex selection theorem and Example 1.3* give prescribed
selection on normal spaces for closed convex values contained in a single
compact metrizable subset of a Hausdorff locally convex space. -/
theorem exists_selection_extend_of_isCompact_metrizable
    {K : Set E} [MetrizableSpace K] (hK : IsCompact K)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hsub : ∀ x, F x ⊆ K) {A : Set X} (hA : IsClosed A)
    {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨e, he, hcomb⟩ := exists_convexCombination_embedding_lp_of_isCompact hK
  let L := lp (fun _ : ℕ ↦ ℝ) 1
  let : SeparableSpace L := lp.separableSpace ENNReal.one_ne_top
  let G (x : X) : Set L := e '' (Subtype.val ⁻¹' F x)
  have hG : LowerHemicontinuous G := by
    apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
    intro U hU
    obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.mp (hU.preimage he.continuous)
    have hhits : {x | (G x ∩ U).Nonempty} = {x | (F x ∩ V).Nonempty} := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyU⟩
        exact ⟨y, hy, show y ∈ Subtype.val ⁻¹' V from hUV ▸ hyU⟩
      · rintro ⟨y, hyF, hyV⟩
        let z : K := ⟨y, hsub x hyF⟩
        exact ⟨e z, ⟨z, hyF, rfl⟩, show z ∈ e ⁻¹' U from hUV ▸ hyV⟩
    rw [hhits]
    exact lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF V hV
  have hGne (x : X) : (G x).Nonempty := by
    obtain ⟨y, hy⟩ := hne x
    exact ⟨e ⟨y, hsub x hy⟩, ⟨⟨y, hsub x hy⟩, hy, rfl⟩⟩
  have hGcompact (x : X) : IsCompact (G x) :=
    ((hclosed x).preimage continuous_subtype_val).isCompact.image he.continuous
  have hGconv (x : X) : Convex ℝ (G x) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    have hm : a • (y : E) + b • (z : E) ∈ F x := hconv x hy hz ha hb hab
    exact ⟨⟨_, hsub x hm⟩, hm, hcomb y z a b ha hb hab (hsub x hm)⟩
  let gK : C(A, K) := ⟨fun x ↦ ⟨g x, hsub x (hg x)⟩, g.continuous.subtype_mk _⟩
  let ge : C(A, L) := ⟨e ∘ gK, he.continuous.comp gK.continuous⟩
  obtain ⟨s, hs, hsg⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
    hG hGne hGconv (fun x ↦ Or.inl (hGcompact x)) hA
    (g := ge) (fun x ↦ ⟨gK x, hg x, rfl⟩)
  have hsrange (x : X) : s x ∈ range e := (image_subset_range _ _) (hs x)
  let sRange : C(X, range e) :=
    ⟨fun x ↦ ⟨s x, hsrange x⟩, s.continuous.subtype_mk _⟩
  let f : C(X, E) := ⟨fun x ↦ ((he.toHomeomorph.symm (sRange x)) : E),
    continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp sRange.continuous)⟩
  have hf {x : X} {y : K} (hy : e y = s x) : f x = y := by
    change ((he.toHomeomorph.symm (sRange x)) : E) = y
    have h : sRange x = he.toHomeomorph y := Subtype.ext hy.symm
    rw [h, Homeomorph.symm_apply_apply]
  refine ⟨f, fun x ↦ ?_, ContinuousMap.ext fun x ↦ ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hs x
    exact (hf hy').symm ▸ hy
  · exact hf (DFunLike.congr_fun hsg x).symm

end Selection

end UWCommons.MichaelSelections
