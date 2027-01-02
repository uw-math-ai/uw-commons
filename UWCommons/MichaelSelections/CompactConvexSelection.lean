module

public import UWCommons.MichaelSelections.PointFiniteCover
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.SelectionPrinciples.StarCovering

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Tactic.Module
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Compact convex values in Michael's selection theorem

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, §3, <https://doi.org/10.2307/1969615>.

A lower semicontinuous correspondence from a collectionwise normal space to a
real Banach space has a continuous selection if each value is nonempty convex
and either compact or the whole space. For a separable Banach space, normality
suffices. If the values are only assumed nonempty, closed and convex in a
separable Banach space, normality and countable paracompactness suffice.

The proofs below give these forward implications for real Fréchet targets.
The approximation uses a locally finite refinement of translates of a convex
zero neighborhood in the target. Compact fibers meet finitely many members
of this refinement. For the whole-space fibers, a previous approximation
provides a distinguished local choice. A decreasing basis of absolutely
convex zero neighborhoods gives a uniform limit of the successive
approximations.

For a Banach target the same argument works when the noncompact fibers
have a continuous nearest-point rule depending on the parameter and
the point being projected. Projecting the preceding approximation
provides the distinguished local choice in those fibers. In particular,
the exceptional fibers may be closed balls, with the same center and
radius throughout the family.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Pointwise Uniformity

namespace UWCommons.MichaelSelections

universe u v w

/-- A separable set meets only countably many members of a locally finite
open family. Each such member contains a point of the countable set
whose closure contains the separable set. -/
theorem countable_hit_of_isSeparable {E ι : Type*} [TopologicalSpace E] {D : ι → Set E}
    (hD : LocallyFinite D) (hDo : ∀ i, IsOpen (D i)) {S : Set E} (hS : IsSeparable S) :
    {i | (S ∩ D i).Nonempty}.Countable := by
  obtain ⟨A, hA, hSA⟩ := hS
  refine (hA.biUnion fun a _ ↦ (hD.point_finite a).countable).mono ?_
  rintro i ⟨y, hy, hyD⟩
  obtain ⟨a, haD, haA⟩ := mem_closure_iff.mp (hSA hy) (D i) (hDo i) hyD
  exact mem_iUnion₂.mpr ⟨a, haA, haD⟩

section Approximate

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private def CoverRefiner {X : Type u} [TopologicalSpace X] (O : Set X) (ι : Type w) : Prop :=
  ∀ (U : ι → Set X), (∀ i, IsOpen (U i)) →
    Oᶜ ⊆ ⋃ i, U i → (∀ x ∈ Oᶜ, {i | x ∈ U i}.Finite) →
      ∃ (J : Type w) (W : J → Set X) (label : J → Option ι), (∀ j, IsOpen (W j)) ∧
        (⋃ j, W j) = univ ∧ LocallyFinite W ∧ ∀ j, W j ⊆ (label j).elim O U

private theorem mem_add_iff_exists_sub_mem {D : Type*} [AddCommGroup D] {s V : Set D} {z : D} :
    z ∈ s + V ↔ ∃ y ∈ s, z - y ∈ V := by
  constructor
  · rintro ⟨y, hy, v, hv, rfl⟩
    exact ⟨y, hy, by simpa using hv⟩
  · rintro ⟨y, hy, hv⟩
    exact ⟨y, hy, z - y, hv, add_sub_cancel _ _⟩

private theorem isOpen_hit_sub {F : X → Set E} (hF : LowerHemicontinuous F)
    (c : C(X, E)) {V : Set E} (hV : IsOpen V) : IsOpen {x | c x ∈ F x + V} := by
  have hcut : LowerHemicontinuous (fun x ↦ F x ∩ {y | c x - y ∈ V}) := by
    apply hF.inter_hasOpenCGraph
    exact hV.preimage ((c.continuous.comp continuous_fst).sub continuous_snd)
  simpa only [mem_add_iff_exists_sub_mem, inter_univ, Set.Nonempty, mem_inter_iff, mem_ofPred_eq]
    using lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hcut univ isOpen_univ

variable [Module ℝ E] [ContinuousSMul ℝ E] [NormalSpace X]

/-- Convex averaging of the local choices supplied by a locally finite refinement. -/
private theorem exists_near_of_locallyFinite_cover
    {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x)) {V : Set E} (hV : Convex ℝ V)
    {J : Type*} {W : J → Set X} (hWo : ∀ j, IsOpen (W j))
    (hWc : ⋃ j, W j = univ) (hWf : LocallyFinite W) (a : J → C(X, E))
    (ha : ∀ j x, x ∈ W j → a j x ∈ F x + V) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x + V := by
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ W
    hWo hWf (ge_of_eq hWc)
  let f : C(X, E) := ⟨fun x ↦ ∑ᶠ j, p j x • a j x,
    hp.continuous_finsum_smul hWo (fun j ↦ (a j).continuous.continuousOn)⟩
  exact ⟨f, fun x ↦ p.finsum_smul_mem_convex (mem_univ x)
    (fun j hj ↦ ha j x (hp j (subset_closure hj))) ((hconv x).add hV)⟩

omit [Module ℝ E] [ContinuousSMul ℝ E] in
/-- Translates by a dense family suffice to cover the target for any
open zero neighborhood. The direction of subtraction matches the
error in the approximation. -/
private theorem dense_translate_cover {ι : Type w} {b : ι → E} (hb : DenseRange b)
    {V : Set E} (hV : IsOpen V) (hV₀ : 0 ∈ V) :
    (⋃ i, {y | b i - y ∈ V}) = univ := by
  rw [iUnion_eq_univ_iff]
  intro y
  have hOpen : IsOpen {a | a - y ∈ V} := hV.preimage (continuous_id.sub continuous_const)
  have hy : y ∈ {a | a - y ∈ V} := by simpa
  obtain ⟨_, ha, ⟨i, rfl⟩⟩ := hb.inter_open_nonempty _ hOpen ⟨y, hy⟩
  exact ⟨i, ha⟩

/-- An approximate selection when values are contained in compact sets wherever
the distinguished continuous map fails to be an approximate selection. -/
private theorem exists_near_of_compact_outside [ParacompactSpace E]
    {ι : Type w} {b : ι → E} (hb : DenseRange b)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (c : C(X, E))
    {V : Set E} (hVo : IsOpen V) (hVc : Convex ℝ V) (hV₀ : 0 ∈ V)
    {O : Set X} (hX : CoverRefiner O ι) (hnear : ∀ x ∈ O, c x ∈ F x + V)
    (hcomp : ∀ x ∈ Oᶜ, ∃ K, IsCompact K ∧ F x ⊆ K) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x + V := by
  obtain ⟨D, hDo, hDc, hDf, hDb⟩ := precise_refinement (fun i ↦ {y | b i - y ∈ V})
    (fun _ ↦ hVo.preimage (continuous_const.sub continuous_id)) (dense_translate_cover hb hVo hV₀)
  let U : ι → Set X := fun i ↦ {x | (F x ∩ D i).Nonempty}
  have hU (i : ι) : IsOpen (U i) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ (hDo i)
  have hUc : Oᶜ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨y, hy⟩ := hne x
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hDc y
    exact mem_iUnion_of_mem i ⟨y, hy, hi⟩
  have hUf (x : X) (hx : x ∈ Oᶜ) : {i | x ∈ U i}.Finite := by
    obtain ⟨K, hK, hFK⟩ := hcomp x hx
    exact (hDf.finite_nonempty_inter_compact hK).subset fun i ⟨y, hyF, hyD⟩ ↦
      ⟨y, hyD, hFK hyF⟩
  obtain ⟨J, W, label, hWo, hWc, hWf, hWU⟩ := hX U hU hUc hUf
  let a : J → C(X, E) := fun j ↦ (label j).elim c (fun i ↦ ContinuousMap.const X (b i))
  apply exists_near_of_locallyFinite_cover hconv hVc hWo hWc hWf a
  intro j x hx
  have h := hWU j hx
  cases hj : label j with
  | none =>
    rw [hj] at h
    simpa only [a, hj, Option.elim_none] using hnear x h
  | some i =>
    rw [hj] at h
    obtain ⟨y, hy, hyD⟩ := h
    apply mem_add_iff_exists_sub_mem.mpr
    refine ⟨y, hy, ?_⟩
    simpa only [a, hj, Option.elim_some, ContinuousMap.const_apply, mem_ofPred_eq] using hDb i hyD

end Approximate

section Limit

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [T2Space E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
  [CompleteSpace E]

omit [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- A first-countable uniform additive group is paracompact by metrization of
its countably generated uniformity. The metric is only used for this fact. -/
private theorem paracompactSpace_of_uniformAddGroup : ParacompactSpace E := by
  let : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := pseudoMetrizableSpacePseudoMetric E
  infer_instance

omit [T2Space E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] in
/-- Iteratively improve the approximation inside shrinking neighborhoods
of the previous selection, and take the uniform limit. The uniform Cauchy
argument follows Kevin H. Wilson's proof in Mathlib's
`LowerHemicontinuous.exists_continuous_selection`. -/
private theorem exists_selection_of_adjusted_approximation
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {V : ℕ → Set E} (hV : (𝓝 (0 : E)).HasAntitoneBasis V)
    (hBasic : ∀ n, IsOpen (V n) ∧ AbsConvex ℝ (V n) ∧ V (n + 1) + V (n + 1) ⊆ V n)
    {S : Set X} (adjust : C(X × E, E))
    (hstart : ∀ x ∈ S, adjust (x, 0) ∈ F x)
    (hmove : ∀ x ∈ S, ∀ (y : E) (n : ℕ), y ∈ F x + V (n + 1) →
      adjust (x, y) ∈ F x ∧ y - adjust (x, y) ∈ V n)
    (approx : ∀ (G : X → Set E), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) → (∀ x, G x ⊆ F x) →
      ∀ (c : C(X, E)) (V : Set E), IsOpen V → Convex ℝ V → 0 ∈ V →
        (∀ x ∈ S, c x ∈ G x) →
        ∃ f : C(X, E), ∀ x, f x ∈ G x + V) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  have hzero (n : ℕ) : 0 ∈ V n := mem_of_mem_nhds (hV.mem n)
  obtain ⟨g, hg⟩ := approx F hF hne hconv (fun _ ↦ Subset.rfl)
    (adjust.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X 0)))
    (V 2) (hBasic 2).1 (hBasic 2).2.1.2 (hzero 2) hstart
  have step (n : ℕ) (g : C(X, E)) (hg : ∀ x, g x ∈ F x + V (n + 2)) :
      ∃ f : C(X, E), (∀ x, f x ∈ F x + V (n + 3)) ∧
        ∀ x, f x - g x ∈ V n := by
    let G (x : X) := F x ∩ {y | g x - y ∈ V (n + 1)}
    have hG : LowerHemicontinuous G := hF.inter_hasOpenCGraph
      ((hBasic (n + 1)).1.preimage ((g.continuous.comp continuous_fst).sub continuous_snd))
    have hGne (x : X) : (G x).Nonempty :=
      mem_add_iff_exists_sub_mem.mp (Set.add_subset_add_left (hV.antitone (Nat.le_succ _)) (hg x))
    have hGc (x : X) : Convex ℝ (G x) := by
      have hs : Convex ℝ (V (n + 1)) := (hBasic (n + 1)).2.1.2
      refine (hconv x).inter ?_
      let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E (g x) - AffineMap.id ℝ E
      exact hs.affine_preimage A
    obtain ⟨f, hf⟩ := approx G hG hGne hGc (fun _ ↦ inter_subset_left)
      (adjust.comp ((ContinuousMap.id X).prodMk g))
      (V (n + 3)) (hBasic (n + 3)).1 (hBasic (n + 3)).2.1.2 (hzero (n + 3))
      (fun x hx ↦ hmove x hx (g x) (n + 1) (hg x))
    refine ⟨f, fun x ↦ Set.add_subset_add_right inter_subset_left (hf x), fun x ↦ ?_⟩
    obtain ⟨y, hy, hyf⟩ := mem_add_iff_exists_sub_mem.mp (hf x)
    have hy₁ : f x - y ∈ V (n + 1) := hV.antitone (show n + 1 ≤ n + 3 by omega) hyf
    have hy₂ : y - g x ∈ V (n + 1) := by
      rw [← neg_sub]
      exact (hBasic (n + 1)).2.1.1.neg_mem_iff.mpr hy.2
    have hsum := (hBasic n).2.2 (Set.add_mem_add hy₁ hy₂)
    simpa only [sub_add_sub_cancel] using hsum
  choose next hnext using step
  let a (n : ℕ) : {f : C(X, E) // ∀ x, f x ∈ F x + V (n + 2)} :=
    Nat.rec ⟨g, hg⟩ (fun n f ↦ ⟨next n f.val f.property, (hnext n f.val f.property).1⟩) n
  have hdiff (n : ℕ) (x : X) : (a (n + 1)).val x - (a n).val x ∈ V n :=
    (hnext n (a n).val (a n).property).2 x
  have tail (d k j : ℕ) (x : X) (hj : k + 1 ≤ j) :
      (a (j + d)).val x - (a j).val x ∈ V k := by
    induction d generalizing k j with
    | zero => simpa using hzero k
    | succ d ih =>
      have hfirst := hV.antitone hj (hdiff j x)
      have hrest := ih (k + 1) (j + 1) (by omega)
      have heq : j + 1 + d = j + (d + 1) := by omega
      rw [heq] at hrest
      simpa only [sub_add_sub_cancel] using (hBasic k).2.2 (Set.add_mem_add hrest hfirst)
  have hCauchy : UniformCauchySeqOn (fun n x ↦ (a n).val x) atTop univ := by
    intro U hU
    obtain ⟨k, -, hk⟩ := hV.toHasBasis.uniformity_of_nhds_zero.mem_iff.mp hU
    filter_upwards [(eventually_ge_atTop (k + 1)).prod_mk (eventually_ge_atTop (k + 1))]
      with ⟨i, j⟩ ⟨hi, hj⟩ x _
    apply hk
    rcases le_total i j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact tail d k i x hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hneg := (hBasic k).2.1.1.neg_mem_iff.mpr (tail d k j x hj)
      change (a j).val x - (a (j + d)).val x ∈ V k
      simpa only [neg_sub] using hneg
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hCauchy.cauchySeq (mem_univ x))
  have hcont : Continuous f := by
    simpa using (hCauchy.tendstoUniformlyOn_of_tendsto fun x _ ↦ hf x).continuousOn
      (.of_forall fun n ↦ (a n).val.continuous.continuousOn)
  refine ⟨⟨f, hcont⟩, fun x ↦ ?_⟩
  change f x ∈ F x
  rw [← (hclosed x).iInter_closure_add_right_eq hV.toHasBasis]
  refine mem_iInter₂.mpr fun n _ ↦ mem_closure_of_tendsto (hf x) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact Set.add_subset_add_left (hV.antitone (hm.trans (Nat.le_add_right m 2))) ((a m).property x)

omit [T2Space E] in
private theorem exists_selection_of_approximation
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    (approx : ∀ (G : X → Set E), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) → (∀ x, G x ⊆ F x) →
      ∀ (c : C(X, E)) (V : Set E), IsOpen V → Convex ℝ V → 0 ∈ V →
        (∀ x, F x = univ → c x ∈ G x) →
        ∃ f : C(X, E), ∀ x, f x ∈ G x + V) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨V, hV, hBasic⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  exact exists_selection_of_adjusted_approximation hF hne hconv hclosed hV
    (fun n ↦ ⟨(hBasic n).1, (hBasic n).2.1, (hBasic n).2.2.1⟩)
    (S := {x | F x = univ}) ⟨Prod.snd, continuous_snd⟩
    (fun x hx ↦ hx.symm ▸ mem_univ _)
    (fun x hx y n _ ↦ ⟨hx.symm ▸ mem_univ _, by
      simpa only [ContinuousMap.coe_mk, sub_self] using mem_of_mem_nhds (hV.mem n)⟩) approx

variable [NormalSpace X]

private theorem exists_selection_of_coverRefiner
    {ι : Type w} {b : ι → E} (hb : DenseRange b) (hX : ∀ O : Set X, IsOpen O → CoverRefiner O ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let : ParacompactSpace E := paracompactSpace_of_uniformAddGroup
  have hclosed (x : X) : IsClosed (F x) :=
    (hcomp x).elim IsCompact.isClosed (fun h ↦ h ▸ isClosed_univ)
  apply exists_selection_of_approximation hF hne hconv hclosed
  intro G hG hGne hGc hGF c V hVo hVc hV₀ hc
  let O : Set X := {x | c x ∈ G x + V}
  apply exists_near_of_compact_outside hb hG hGne hGc c hVo hVc hV₀
    (hX O (isOpen_hit_sub hG c hVo)) (fun _ hx ↦ hx)
  intro x (hx : ¬ c x ∈ G x + V)
  rcases hcomp x with h | h
  · exact ⟨F x, h, hGF x⟩
  · exact (hx ⟨c x, hc x h, 0, hV₀, add_zero _⟩).elim

/-- The compact convex selection argument uses point-finite open covers
indexed by a dense family in the target. -/
theorem exists_selection_of_pointFiniteOpenRefinements {ι : Type w} {b : ι → E}
    (hb : DenseRange b)
    (hX : HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦
      ∀ x, {i | x ∈ U i}.Finite))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let : ParacompactSpace E := paracompactSpace_of_uniformAddGroup
  apply exists_selection_of_approximation hF hne hconv (fun x ↦ (hcomp x).isClosed)
  intro G hG hGne hGc hGF c V hVo hVc hV₀ _
  apply exists_near_of_compact_outside hb hG hGne hGc c hVo hVc hV₀
    (O := ∅) _ (fun _ hx ↦ hx.elim) (fun x _ ↦ ⟨F x, hcomp x, hGF x⟩)
  intro U hU hcov hfin
  have hUc : ⋃ i, U i = univ := by simpa using hcov
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := hX U hU hUc (fun x ↦ hfin x (by simp))
  exact ⟨ι, W, some, hWo, hWc, hWf, hWU⟩

/-- Locally finite refinability of point-finite open covers suffices for
compact convex selection in a real Fréchet space. Each compact fiber meets
only finitely many members of a locally finite target cover. -/
theorem exists_selection_of_pointFiniteCoverRefinements
    (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_pointFiniteOpenRefinements denseRange_id (hX E) hF hne hconv hcomp

/-- The compact-or-whole selection theorem for a collectionwise normal domain
and a real Fréchet target. -/
theorem exists_selection_of_collectionwiseNormal (hX : CollectionwiseNormalSpace X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_coverRefiner (b := id) denseRange_id
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_collectionwiseNormal hX hO hU hc hf)
    hF hne hconv hcomp

/-- For separable Fréchet targets, normality suffices for the compact-or-whole
selection theorem. -/
theorem exists_selection_of_separableSpace [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨b, hb⟩ := exists_dense_seq E
  exact exists_selection_of_coverRefiner hb
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_countable_pointFinite hO hU hc hf)
    hF hne hconv hcomp

/-- Compact-or-whole selection uses discrete expansions indexed by a dense
family in the target. -/
theorem exists_selection_of_disjointOpenExpansions {ι : Type w} [Infinite ι]
    {b : ι → E} (hb : DenseRange b) (hX : HasDisjointOpenExpansions X ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_coverRefiner hb
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_disjointOpenExpansions hX hO hU hc hf)
    hF hne hconv hcomp

omit [T2Space E] in
/-- A dense family in the target indexes all open covers needed in the
successive approximations to a closed convex selection. -/
theorem exists_selection_of_openRefinements {ι : Type w} {b : ι → E} (hb : DenseRange b)
    (hX : HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  apply exists_selection_of_approximation hF hne hconv hclosed
  intro G hG hGne hGc _ _ V hVo hVc hV₀ _
  let U (i : ι) := {x | (G x ∩ {y | b i - y ∈ V}).Nonempty}
  have hUo (i : ι) : IsOpen (U i) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hG _
      (hVo.preimage (continuous_const.sub continuous_id))
  have hUc : ⋃ i, U i = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    obtain ⟨y, hy⟩ := hGne x
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (dense_translate_cover hb hVo hV₀) y
    exact ⟨n, y, hy, hn⟩
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := hX U hUo hUc trivial
  refine exists_near_of_locallyFinite_cover hGc hVc hWo hWc hWf
    (fun n ↦ ContinuousMap.const X (b n)) (fun n x hx ↦ ?_)
  exact mem_add_iff_exists_sub_mem.mpr (hWU n hx)

/-- A space has locally finite open refinements of point-countable covers
with indices in the given universe. -/
@[expose] def HasLocallyFiniteRefinementsOfPointCountableCovers
    (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ ι : Type v, HasLocallyFiniteOpenRefinements (PointCountable (ι := ι) (X := X))

/-- On a normal space where point-countable covers admit locally finite open
refinements, closed convex values in a real Fréchet space admit selection
provided each value is separable. The ambient space may be nonseparable. -/
theorem exists_selection_of_pointCountableCoverRefinements
    (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    (hsep : ∀ x, IsSeparable (F x)) : ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let : ParacompactSpace E := paracompactSpace_of_uniformAddGroup
  apply exists_selection_of_approximation hF hne hconv hclosed
  intro G hG hGne hGc hGF _ V hVo hVc hV₀ _
  obtain ⟨D, hDo, hDc, hDf, hDV⟩ := precise_refinement (fun z : E ↦ {y | z - y ∈ V})
    (fun _ ↦ hVo.preimage (continuous_const.sub continuous_id))
    (dense_translate_cover denseRange_id hVo hV₀)
  let U (z : E) := {x | (G x ∩ D z).Nonempty}
  have hUo (z : E) : IsOpen (U z) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hG _ (hDo z)
  have hUc : ⋃ z, U z = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨y, hy⟩ := hGne x
    obtain ⟨z, hz⟩ := iUnion_eq_univ_iff.mp hDc y
    exact ⟨z, y, hy, hz⟩
  have hUp : PointCountable U := fun x ↦
    countable_hit_of_isSeparable hDf hDo ((hsep x).mono (hGF x))
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := hX E U hUo hUc hUp
  refine exists_near_of_locallyFinite_cover hGc hVc hWo hWc hWf
    (ContinuousMap.const X) (fun z x hx ↦ ?_)
  obtain ⟨y, hy, hyD⟩ := hWU z hx
  exact mem_add_iff_exists_sub_mem.mpr ⟨y, hy, hDV z hyD⟩

omit [T2Space E] in
/-- A normal countably paracompact source admits selections for lower
hemicontinuous nonempty closed convex correspondences into separable real
Fréchet spaces. Only countable covers are needed in the approximation step. -/
theorem exists_selection_of_countablyParacompactSpace
    [CountablyParacompactSpace X] [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨b, hb⟩ := exists_dense_seq E
  exact exists_selection_of_openRefinements hb
    (fun U hU hUc _ ↦ CountablyParacompactSpace.precise_refinement U hU hUc)
    hF hne hconv hclosed

end Limit

section Banach

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-!
The compact-or-whole implication of Michael's §3 and its closed-ball
variant allow an exceptional value which varies with the parameter.
On a collectionwise normal domain, a lower hemicontinuous correspondence
into a real Banach space with nonempty compact convex fibers or fibers
equal to prescribed closed balls admits a continuous selection, provided
the ball center and its nonnegative radius are continuous. For a separable
target a normal domain suffices. Each ball has a nearest-point choice
which is continuous also in the center, the radius and the point to
be projected.
-/

private theorem exists_selection_of_approxNearest_on
    [NormalSpace X] {ι : Type w} {b : ι → E} (hb : DenseRange b)
    (hX : ∀ O : Set X, IsOpen O → CoverRefiner O ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {S : Set X} (hcompact : ∀ x ∉ S, IsCompact (F x)) (P : C(X × E, E))
    {k : ℝ} (hk : 0 < k)
    (hP : ∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧
      ∀ z ∈ F x, dist y (P (x, y)) ≤ k * dist y z) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let r : ℝ := min (1 / 2) k⁻¹
  have hr : 0 < r := lt_min (by norm_num) (inv_pos.mpr hk)
  have hr₂ : r ≤ 1 / 2 := min_le_left _ _
  have hkr : k * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le).trans_eq (mul_inv_cancel₀ hk.ne')
  let V (n : ℕ) := Metric.ball (0 : E) (r ^ n)
  have hV : (𝓝 (0 : E)).HasAntitoneBasis V :=
    ⟨Metric.nhds_basis_ball_pow hr (hr₂.trans_lt (by norm_num)),
      fun _ _ h ↦ Metric.ball_subset_ball (pow_le_pow_of_le_one hr.le (hr₂.trans (by norm_num)) h)⟩
  have hBasics (n : ℕ) : IsOpen (V n) ∧ AbsConvex ℝ (V n) ∧ V (n + 1) + V (n + 1) ⊆ V n := by
    have hp : 0 < r ^ (n + 1) := pow_pos hr _
    refine ⟨Metric.isOpen_ball, ⟨balanced_ball_zero (𝕜 := ℝ) (E := E), convex_ball (0 : E) _⟩, ?_⟩
    change Metric.ball (0 : E) _ + Metric.ball (0 : E) _ ⊆ Metric.ball (0 : E) _
    rw [ball_add_ball hp hp, zero_add]
    apply Metric.ball_subset_ball
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hr₂ (pow_nonneg hr.le n)]
  have hstart (x : X) (hx : x ∈ S) := (hP x hx 0).1
  have hmove (x : X) (hx : x ∈ S) (y : E) (n : ℕ) (hy : y ∈ F x + V (n + 1)) :
      P (x, y) ∈ F x ∧ y - P (x, y) ∈ V n := by
    obtain ⟨z, hz, hyz⟩ := mem_add_iff_exists_sub_mem.mp hy
    refine ⟨(hP x hx y).1, ?_⟩
    change y - P (x, y) ∈ Metric.ball 0 _
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    have hdist : dist y z < r ^ (n + 1) := by
      simpa only [V, Metric.mem_ball, dist_eq_norm, sub_zero] using hyz
    calc
      dist y (P (x, y)) ≤ k * dist y z := (hP x hx y).2 z hz
      _ < k * r ^ (n + 1) := mul_lt_mul_of_pos_left hdist hk
      _ = r ^ n * (k * r) := by rw [pow_succ, mul_left_comm]
      _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left hkr (pow_nonneg hr.le n)
      _ = r ^ n := mul_one _
  apply exists_selection_of_adjusted_approximation hF hne hconv hclosed hV hBasics P hstart hmove
  intro G hG hGne hGc hGF c V hVo hVc hV₀ hc
  let O : Set X := {x | c x ∈ G x + V}
  apply exists_near_of_compact_outside hb hG hGne hGc c hVo hVc hV₀
    (hX O (isOpen_hit_sub hG c hVo)) (fun _ hx ↦ hx)
  intro x (hx : ¬ c x ∈ G x + V)
  have hxS : x ∉ S := fun h ↦ hx ⟨c x, hc x h, 0, hV₀, add_zero _⟩
  exact ⟨F x, hcompact x hxS, hGF x⟩

/-- In the compact-or-whole selection argument a continuous rule on the
exceptional fibers can choose within any fixed positive factor of the
nearest-point distance. The factor controls the rate of approximation. -/
theorem exists_selection_of_collectionwiseNormal_of_approxNearest_on (hX : CollectionwiseNormalSpace X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {S : Set X} (hcompact : ∀ x ∉ S, IsCompact (F x)) (P : C(X × E, E)) {k : ℝ} (hk : 0 < k)
    (hP : ∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧
      ∀ z ∈ F x, dist y (P (x, y)) ≤ k * dist y z) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_approxNearest_on denseRange_id
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_collectionwiseNormal hX hO hU hc hf)
    hF hne hconv hclosed hcompact P hk hP

/-- For a separable Banach target, normality suffices when the continuous
rule on exceptional fibers has a fixed nearest-point approximation factor. -/
theorem exists_selection_of_normalSpace_of_approxNearest_on [NormalSpace X] [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {S : Set X} (hcompact : ∀ x ∉ S, IsCompact (F x)) (P : C(X × E, E)) {k : ℝ} (hk : 0 < k)
    (hP : ∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧
      ∀ z ∈ F x, dist y (P (x, y)) ≤ k * dist y z) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨b, hb⟩ := exists_dense_seq E
  exact exists_selection_of_approxNearest_on hb
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_countable_pointFinite hO hU hc hf)
    hF hne hconv hclosed hcompact P hk hP

/-- A collectionwise normal domain admits continuous selections if each
noncompact fiber has a nearest-point map supplied by a single continuous
rule on the product of the source and the Banach target. The rule can
apply on an arbitrary subset of the parameter space. -/
theorem exists_selection_of_collectionwiseNormal_of_nearest_on (hX : CollectionwiseNormalSpace X)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {S : Set X} (hcompact : ∀ x ∉ S, IsCompact (F x)) (P : C(X × E, E))
    (hP : ∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧
      ∀ z ∈ F x, dist y (P (x, y)) ≤ dist y z) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_collectionwiseNormal_of_approxNearest_on hX hF hne hconv hclosed hcompact P
    zero_lt_one (by simpa only [one_mul] using hP)

/-- For separable Banach targets, normality suffices for the selection
theorem with a continuous nearest-point rule on the exceptional fibers. -/
theorem exists_selection_of_normalSpace_of_nearest_on [NormalSpace X] [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hclosed : ∀ x, IsClosed (F x))
    {S : Set X} (hcompact : ∀ x ∉ S, IsCompact (F x)) (P : C(X × E, E))
    (hP : ∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧
      ∀ z ∈ F x, dist y (P (x, y)) ≤ dist y z) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_normalSpace_of_approxNearest_on hF hne hconv hclosed hcompact P zero_lt_one
    (by simpa only [one_mul] using hP)

omit [CompleteSpace E] in
/-- Radial projection is a nearest-point choice for a closed ball in
any real normed space. -/
private theorem dist_projClosedBall_le {c : E} {r : ℝ} (hr : 0 ≤ r) (y : E)
    {z : E} (hz : z ∈ Metric.closedBall c r) :
    dist y (TauCeti.projClosedBall c r y) ≤ dist y z := by
  by_cases hy : y ∈ Metric.closedBall c r
  · simp [TauCeti.projClosedBall_of_mem_closedBall hy, dist_nonneg]
  have hy' : r < ‖y - c‖ := lt_of_not_ge fun h ↦ hy (mem_closedBall_iff_norm.mpr h)
  have hnorm : 0 < ‖y - c‖ := hr.trans_lt hy'
  have hc : 0 ≤ 1 - r / ‖y - c‖ := sub_nonneg.mpr ((div_le_one₀ hnorm).mpr hy'.le)
  calc
    dist y (TauCeti.projClosedBall c r y) = ‖y - c‖ - r := by
      rw [dist_eq_norm, TauCeti.projClosedBall_of_lt_norm_sub hy',
        show y - (c + (r / ‖y - c‖) • (y - c)) = (1 - r / ‖y - c‖) • (y - c) by module,
        norm_smul, Real.norm_of_nonneg hc, sub_mul, one_mul, div_mul_cancel₀ _ hnorm.ne']
    _ ≤ dist y z := by
      have h := dist_triangle y z c
      rw [dist_eq_norm y c] at h
      linarith [Metric.mem_closedBall.mp hz]

omit [TopologicalSpace X] [CompleteSpace E] in
private theorem continuous_projClosedBall_parameters :
    Continuous (fun p : (E × ℝ) × E ↦ TauCeti.projClosedBall p.1.1 (max p.1.2 0) p.2) := by
  have hdiff : Continuous (fun p : (E × ℝ) × E ↦ p.2 - p.1.1) :=
    continuous_snd.sub (continuous_fst.comp continuous_fst)
  have hnorm := hdiff.norm
  have hcenter : Continuous (fun p : (E × ℝ) × E ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hr : Continuous (fun p : (E × ℝ) × E ↦ max p.1.2 0) :=
    (continuous_snd.comp continuous_fst).max continuous_const
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 - p.1.1 = 0
  · have heq : p.2 = p.1.1 := sub_eq_zero.mp hp
    have hvalue : TauCeti.projClosedBall p.1.1 (max p.1.2 0) p.2 = p.1.1 := by
      rw [heq, TauCeti.projClosedBall_center]
    apply ContinuousAt.congr (f := fun q : (E × ℝ) × E ↦
      q.1.1 + (TauCeti.projClosedBall q.1.1 (max q.1.2 0) q.2 - q.1.1)) _
      (Filter.Eventually.of_forall fun q ↦ by abel_nf)
    apply hcenter.continuousAt.add
    change Tendsto (fun q : (E × ℝ) × E ↦
      TauCeti.projClosedBall q.1.1 (max q.1.2 0) q.2 - q.1.1) (𝓝 p)
        (𝓝 (TauCeti.projClosedBall p.1.1 (max p.1.2 0) p.2 - p.1.1))
    rw [hvalue, sub_self]
    apply squeeze_zero_norm (a := fun q : (E × ℝ) × E ↦ ‖q.2 - q.1.1‖)
    · intro q
      by_cases hq : ‖q.2 - q.1.1‖ ≤ max q.1.2 0
      · rw [TauCeti.projClosedBall_of_norm_sub_le hq]
      · exact (TauCeti.norm_projClosedBall_sub_le (le_max_right _ _) _).trans
          (lt_of_not_ge hq).le
    · have ht : Tendsto _ (𝓝 p) (𝓝 ‖p.2 - p.1.1‖) := hnorm.continuousAt
      simpa only [hp, norm_zero] using ht
  · have hnear : ∀ᶠ q : (E × ℝ) × E in 𝓝 p, 0 < ‖q.2 - q.1.1‖ :=
      (isOpen_lt continuous_const hnorm).mem_nhds (norm_pos_iff.mpr hp)
    let f (q : (E × ℝ) × E) :=
      q.1.1 + min 1 (max q.1.2 0 / ‖q.2 - q.1.1‖) • (q.2 - q.1.1)
    have hratio : ContinuousAt (fun q : (E × ℝ) × E ↦
        min 1 (max q.1.2 0 / ‖q.2 - q.1.1‖)) p :=
      continuousAt_const.min (hr.continuousAt.div hnorm.continuousAt (norm_ne_zero_iff.mpr hp))
    have hf : ContinuousAt f p := hcenter.continuousAt.add (hratio.smul hdiff.continuousAt)
    apply hf.congr_of_eventuallyEq
    filter_upwards [hnear] with q hq
    dsimp only [f]
    by_cases h : ‖q.2 - q.1.1‖ ≤ max q.1.2 0
    · rw [TauCeti.projClosedBall_of_norm_sub_le h, min_eq_left ((one_le_div hq).mpr h), one_smul]
      abel
    · rw [TauCeti.projClosedBall_of_lt_norm_sub (lt_of_not_ge h),
        min_eq_right ((div_le_one₀ hq).mpr (lt_of_not_ge h).le)]

private theorem exists_selection_of_compact_or_movingClosedBall
    [NormalSpace X] {ι : Type w} {b : ι → E} (hb : DenseRange b)
    (hX : ∀ O : Set X, IsOpen O → CoverRefiner O ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let S := {x | F x = Metric.closedBall (c x) (r x)}
  have hclosed (x : X) : IsClosed (F x) :=
    (hcomp x).elim IsCompact.isClosed fun h ↦ h ▸ Metric.isClosed_closedBall
  let args : C(X × E, (E × ℝ) × E) :=
    ((c.prodMk r).comp ⟨Prod.fst, continuous_fst⟩).prodMk ⟨Prod.snd, continuous_snd⟩
  refine exists_selection_of_approxNearest_on hb hX hF hne hconv hclosed
    (S := S) (fun x hx ↦ (hcomp x).resolve_right hx)
    ⟨_, continuous_projClosedBall_parameters.comp args.continuous⟩ zero_lt_one ?_
  simp only [one_mul]
  intro x (hx : F x = Metric.closedBall (c x) (r x)) y
  change TauCeti.projClosedBall (c x) (max (r x) 0) y ∈ F x ∧
    ∀ z ∈ F x, dist y (TauCeti.projClosedBall (c x) (max (r x) 0) y) ≤ dist y z
  rw [hx, max_eq_left (hr x)]
  exact ⟨TauCeti.mem_closedBall_projClosedBall (hr x) y,
    fun _ hz ↦ dist_projClosedBall_le (hr x) y hz⟩

/-- The compact-or-moving-ball theorem with disjoint expansions indexed by
a dense family in the Banach target. -/
theorem exists_selection_of_disjointOpenExpansions_of_compact_or_movingClosedBall
    [NormalSpace X] {ι : Type w} [Infinite ι] {b : ι → E}
    (hb : DenseRange b) (hX : HasDisjointOpenExpansions X ι)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_compact_or_movingClosedBall hb
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_disjointOpenExpansions hX hO hU hc hf)
    hF hne hconv c r hr hcomp

/-- A continuous center and radius may specify the closed-ball fibers in
the compact-or-closed-ball selection theorem on a collectionwise normal space. -/
theorem exists_selection_of_collectionwiseNormal_of_compact_or_movingClosedBall
    (hX : CollectionwiseNormalSpace X) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_compact_or_movingClosedBall denseRange_id
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_collectionwiseNormal hX hO hU hc hf)
    hF hne hconv c r hr hcomp

/-- A normal domain suffices for compact convex or moving closed-ball
fibers in a separable real Banach space. -/
theorem exists_selection_of_normalSpace_of_compact_or_movingClosedBall
    [NormalSpace X] [SeparableSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (c : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall (c x) (r x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨b, hb⟩ := exists_dense_seq E
  exact exists_selection_of_compact_or_movingClosedBall hb
    (fun _ hO _ hU hc hf ↦ exists_locallyFinite_refinement_of_countable_pointFinite hO hU hc hf)
    hF hne hconv c r hr hcomp

/-- The compact-or-whole part of Michael's §3 characterization still
holds with a fixed closed ball in place of the whole Banach space. -/
theorem exists_selection_of_collectionwiseNormal_of_compact_or_closedBall
    (hX : CollectionwiseNormalSpace X) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall c r) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_collectionwiseNormal_of_compact_or_movingClosedBall hX hF hne hconv
    (ContinuousMap.const X c) (ContinuousMap.const X r) (fun _ ↦ hr) hcomp

/-- For a separable Banach target, the compact-or-closed-ball selection
theorem needs only normality of the source. -/
theorem exists_selection_of_normalSpace_of_compact_or_closedBall
    [NormalSpace X] [SeparableSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hcomp : ∀ x, IsCompact (F x) ∨ F x = Metric.closedBall c r) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_normalSpace_of_compact_or_movingClosedBall hF hne hconv
    (ContinuousMap.const X c) (ContinuousMap.const X r) (fun _ ↦ hr) hcomp

end Banach

end UWCommons.MichaelSelections
