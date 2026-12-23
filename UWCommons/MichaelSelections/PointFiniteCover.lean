module

public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Separation.PerfectlyNormal
public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.Separation.BingHanner

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.Normed.Lp.lpSpace
import PaperLib.Topology.Baire.SigmaDiscreteFamily

/-!
# Point-finite covers in the compact-valued selection argument

For the compact-valued parts of Michael's *Continuous Selections. I*, §3,
<https://doi.org/10.2307/1969615>, an open cover of the target yields a cover
of the domain by lower inverses. A compact value meets only finitely many
members of a locally finite family in the target. On a collectionwise normal
domain, such a point-finite open cover admits a locally finite open refinement.

The version here allows one distinguished open set outside which the cover is
point-finite. This is used when some values of the correspondence are the
whole target space.

The same locally finite refinement of countably many layers proves
paracompactness for collectionwise normal T₁ spaces covered by countably
many closed discrete sets.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped lp

namespace UWCommons.MichaelSelections

universe u v

/-- The supports of a partition of unity can be refined by countably many
discrete families of closed sets, each indexed by the original labels. -/
theorem exists_sigmaDiscrete_closed_cover_of_partitionOfUnity {X ι : Type*}
    [TopologicalSpace X] {U : ι → Set X} (ρ : PartitionOfUnity ι X univ)
    (hρ : ρ.IsSubordinate U) :
    ∃ D : ℕ → ι → Set X, (∀ n i, IsClosed (D n i)) ∧ (∀ n i, D n i ⊆ U i) ∧
      (∀ n, IsDiscreteFamily (D n)) ∧ ⋃ n, ⋃ i, D n i = univ := by
  classical
  let e (i : ι) : ℓ¹(ι, ℝ) := lp.single 1 i 1
  let f (x : X) : ℓ¹(ι, ℝ) := ∑ᶠ i, ρ i x • e i
  have hf : Continuous f := ρ.continuous_finsum_smul (g := fun i _ ↦ e i)
    (fun _ _ _ ↦ continuousAt_const)
  have hcoord (x : X) (i : ι) : f x i = ρ i x := by
    let L := lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i
    change L (∑ᶠ j, ρ j x • e j) = ρ i x
    rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun j _ ↦ e j), map_sum]
    simp only [map_smul, smul_eq_mul]
    have he (j : ι) : L (e j) = if j = i then 1 else 0 := by
      change e j i = _
      rw [lp.single_apply]
      split_ifs with h
      · subst j
        exact Pi.single_eq_same i 1
      · exact Pi.single_eq_of_ne (fun heq ↦ h heq.symm) 1
    simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hi : i ∈ ρ.finsupport x
    · simp [hi]
    · have hz : ρ i x = 0 := not_not.mp (fun h ↦ hi ((ρ.mem_finsupport x).mpr h))
      simp [hi, hz]
  let P := range f
  let V (i : ι) : Set P := {z | 0 < z.val i}
  have hVo (i : ι) : IsOpen (V i) :=
    isOpen_lt continuous_const ((lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i).continuous.comp
      continuous_subtype_val)
  have hV : ⋃ i, V i = univ := iUnion_eq_univ_iff.mpr fun z ↦ by
    obtain ⟨x, hx⟩ := z.property
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    exact ⟨i, by change 0 < z.val i; rw [← hx, hcoord]; exact hi⟩
  obtain ⟨B, _, hBV, hB, hBd⟩ := exists_isSigmaDiscreteFamily_isOpen_refinement V hVo hV
  let F : X → P := fun x ↦ ⟨f x, mem_range_self x⟩
  have hF : Continuous F := hf.subtype_mk _
  let A (n : ℕ) (i : ι) := F ⁻¹' B n i
  have hA (n : ℕ) (i : ι) : closure (A n i) ⊆ U i := by
    apply (closure_mono (t := Function.support (ρ i)) ?_).trans (hρ i)
    intro x hx
    have hi : 0 < f x i := hBV n i hx
    rw [hcoord] at hi
    exact hi.ne'
  refine ⟨fun n i ↦ closure (A n i), fun _ _ ↦ isClosed_closure, hA,
    fun n ↦ ((hBd n).preimage_continuous hF).closure, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hB (F x)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  exact ⟨n, mem_iUnion_of_mem i (subset_closure hi)⟩

/-- A closed subset of a paracompact Hausdorff space covered by ambient open
sets admits a refinement by countably many discrete families of ambient
closed sets, with every member still lying in the corresponding open set. -/
theorem exists_sigmaDiscrete_closed_refinement {X ι : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {K : Set X} (hK : IsClosed K)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ D : ℕ → ι → Set X, (∀ n i, IsClosed (D n i)) ∧ (∀ n i, D n i ⊆ U i) ∧
      (∀ n, IsDiscreteFamily (D n)) ∧ K ⊆ ⋃ n, ⋃ i, D n i := by
  classical
  let W (i : Option ι) : Set X := i.elim Kᶜ U
  have hWo (i : Option ι) : IsOpen (W i) := by
    cases i with
    | none => exact hK.isOpen_compl
    | some i => exact hU i
  have hW : ⋃ i, W i = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (by rw [hW])
  obtain ⟨D, hDc, hDW, hDd, hD⟩ := exists_sigmaDiscrete_closed_cover_of_partitionOfUnity ρ hρ
  refine ⟨fun n i ↦ D n (some i), fun n i ↦ hDc n (some i), fun n i ↦ hDW n (some i),
    fun n ↦ (hDd n).comp_injective (Option.some_injective ι), ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hD x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  cases i with
  | none => exact (hDW n none hi hx).elim
  | some i => exact mem_iUnion_of_mem n (mem_iUnion_of_mem i hi)

/-- Open covers indexed by `ι` admit locally finite open refinements
with the same indexing, provided the covers satisfy `P`. -/
@[expose] def HasLocallyFiniteOpenRefinements {X : Type u} [TopologicalSpace X]
    {ι : Type v} (P : (ι → Set X) → Prop) : Prop :=
  ∀ (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ → P U →
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i

/-- Every point-finite open cover with index type in universe `v` has a
locally finite open refinement with the same index type. -/
@[expose] def HasLocallyFiniteRefinementsOfPointFiniteCovers (X : Type u)
    [TopologicalSpace X] : Prop :=
  ∀ ι : Type v, HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦
    ∀ x, {i | x ∈ U i}.Finite)

/-- Restrict a cover refinement hypothesis to a smaller indexing type
by inserting empty opens at the extra indices. -/
theorem HasLocallyFiniteOpenRefinements.of_embedding
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type*} (e : κ ↪ ι)
    {P : (ι → Set X) → Prop} {Q : (κ → Set X) → Prop}
    (h : HasLocallyFiniteOpenRefinements P)
    (hP : ∀ U, Q U → P (Function.extend e U fun _ ↦ ∅)) :
    HasLocallyFiniteOpenRefinements Q := by
  classical
  intro U hU hcover hQ
  let W := Function.extend e U fun _ ↦ ∅
  have hWe (k : κ) : W (e k) = U k := e.injective.extend_apply U _ k
  have hWempty {i : ι} (hi : i ∉ range e) : W i = ∅ :=
    Function.extend_apply' U _ i hi
  have hWo (i : ι) : IsOpen (W i) := by
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      rw [hWe]
      exact hU k
    · rw [hWempty hi]
      exact isOpen_empty
  have hWcover : ⋃ i, W i = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
    obtain ⟨k, hk⟩ := iUnion_eq_univ_iff.mp hcover x
    exact ⟨e k, (hWe k).symm ▸ hk⟩
  obtain ⟨V, hVo, hVc, hVf, hVW⟩ := h W hWo hWcover (hP U hQ)
  refine ⟨V ∘ e, fun k ↦ hVo (e k), iUnion_eq_univ_iff.mpr fun x ↦ ?_,
    hVf.comp_injective e.injective, fun k ↦ (hWe k) ▸ hVW (e k)⟩
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVc x
  by_cases hie : i ∈ range e
  · obtain ⟨k, rfl⟩ := hie
    exact ⟨k, hi⟩
  · exact ((hWempty hie) ▸ hVW i hi : x ∈ (∅ : Set X)).elim

/-- Padding a point-finite family by empty opens preserves point-finiteness. -/
theorem pointFinite_extend_empty {X : Type u} {ι : Type v} {κ : Type*}
    (e : κ ↪ ι) {U : κ → Set X} (hU : ∀ x, {k | x ∈ U k}.Finite) (x : X) :
    {i | x ∈ Function.extend e U (fun _ ↦ ∅) i}.Finite := by
  classical
  refine ((hU x).image e).subset fun i hi ↦ ?_
  change x ∈ Function.extend e U (fun _ ↦ ∅) i at hi
  by_cases he : i ∈ range e
  · obtain ⟨k, rfl⟩ := he
    exact ⟨k, by simpa only [mem_ofPred_eq, e.injective.extend_apply] using hi, rfl⟩
  · rw [Function.extend_apply' U _ _ he] at hi
    exact hi.elim

/-- Refining all covers of a given size also refines any cover whose
index set embeds into that size. -/
theorem HasLocallyFiniteOpenRefinements.of_indexEmbedding
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type*}
    (h : HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True)) (e : κ ↪ ι) :
    HasLocallyFiniteOpenRefinements (fun _ : κ → Set X ↦ True) :=
  h.of_embedding e (fun _ _ ↦ trivial)

/-- The same monotonicity applies when only point-finite covers are tested. -/
theorem HasLocallyFiniteOpenRefinements.of_pointFinite_indexEmbedding
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type*}
    (h : HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦ ∀ x, {i | x ∈ U i}.Finite))
    (e : κ ↪ ι) :
    HasLocallyFiniteOpenRefinements (fun U : κ → Set X ↦ ∀ x, {k | x ∈ U k}.Finite) :=
  h.of_embedding e (fun _ hU ↦ pointFinite_extend_empty e hU)

/-- Discrete closed families indexed by a fixed type admit pairwise
disjoint open expansions. This is collectionwise normality restricted to
that size of family. -/
@[expose] def HasDisjointOpenExpansions (X : Type u) [TopologicalSpace X] (ι : Type v) : Prop :=
  ∀ K : ι → Set X, IsDiscreteFamily K → (∀ i, IsClosed (K i)) →
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j))

/-- The expansion property for larger discrete families also applies to
smaller families, by padding with empty closed sets. -/
theorem HasDisjointOpenExpansions.of_embedding {X : Type u} [TopologicalSpace X]
    {ι : Type v} {κ : Type*} (h : HasDisjointOpenExpansions X ι) (e : κ ↪ ι) :
    HasDisjointOpenExpansions X κ := by
  classical
  intro K hK hKc
  let F := Function.extend e K fun _ ↦ ∅
  have hFe (k : κ) : F (e k) = K k := e.injective.extend_apply K _ k
  have hFempty {i : ι} (hi : i ∉ range e) : F i = ∅ := Function.extend_apply' K _ i hi
  have hFc (i : ι) : IsClosed (F i) := by
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      rw [hFe]
      exact hKc k
    · rw [hFempty hi]
      exact isClosed_empty
  have hFd : IsDiscreteFamily F := by
    intro x
    obtain ⟨V, hVo, hxV, hV⟩ := hK x
    have hsub : {i | (V ∩ F i).Nonempty} ⊆ e '' {k | (V ∩ K k).Nonempty} := by
      intro i hi
      by_cases he : i ∈ range e
      · obtain ⟨k, rfl⟩ := he
        exact ⟨k, by simpa only [mem_ofPred_eq, hFe] using hi, rfl⟩
      · simp [hFempty he] at hi
    exact ⟨V, hVo, hxV, (hV.image e).anti hsub⟩
  obtain ⟨U, hUo, hFU, hUd⟩ := h F hFd hFc
  exact ⟨U ∘ e, fun k ↦ hUo (e k), fun k ↦ hFe k ▸ hFU (e k),
    fun _ _ hne ↦ hUd (fun he ↦ hne (e.injective he))⟩

section Expansions

variable {X ι : Type*} [TopologicalSpace X] [NormalSpace X]

/-- Disjoint open expansions of a discrete closed family can be shrunk to a
discrete open family, even when further open support constraints are imposed. -/
private theorem discrete_open_expansion {F G U : ι → Set X}
    (hF : IsDiscreteFamily F) (hFc : ∀ i, IsClosed (F i)) (hGo : ∀ i, IsOpen (G i))
    (hFG : ∀ i, F i ⊆ G i) (hGd : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hUo : ∀ i, IsOpen (U i)) (hFU : ∀ i, F i ⊆ U i) :
    ∃ V : ι → Set X, IsDiscreteFamily V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, F i ⊆ V i) ∧ (∀ i, V i ⊆ U i) := by
  let W : ι → Set X := fun i ↦ G i ∩ U i
  have hWo (i : ι) : IsOpen (W i) := (hGo i).inter (hUo i)
  have hFW (i : ι) : F i ⊆ W i := fun x hx ↦ ⟨hFG i hx, hFU i hx⟩
  have hWd : Pairwise (fun i j ↦ Disjoint (W i) (W j)) :=
    fun _ _ hij ↦ (hGd hij).mono inter_subset_left inter_subset_left
  obtain ⟨O, hOo, hFO, hOW⟩ := normal_exists_closure_subset
    (hF.locallyFinite.isClosed_iUnion hFc) (isOpen_iUnion hWo) (iUnion_mono hFW)
  refine ⟨fun i ↦ O ∩ W i, ?_, fun i ↦ hOo.inter (hWo i),
    fun i x hx ↦ ⟨hFO (mem_iUnion_of_mem i hx), hFW i hx⟩,
    fun _ ↦ inter_subset_right.trans inter_subset_right⟩
  intro x
  by_cases hx : x ∈ closure O
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hOW hx)
    refine ⟨W i, hWo i, hxi, ?_⟩
    have heq (j : ι) (hj : (W i ∩ (O ∩ W j)).Nonempty) : j = i := by
      obtain ⟨y, hyi, -, hyj⟩ := hj
      exact not_ne_iff.mp fun hji ↦ disjoint_left.mp (hWd hji.symm) hyi hyj
    exact fun j hj k hk ↦ (heq j hj).trans (heq k hk).symm
  · refine ⟨(closure O)ᶜ, isClosed_closure.isOpen_compl, hx, ?_⟩
    intro i hi
    obtain ⟨y, hy, hyO, -⟩ := hi
    exact (hy (subset_closure hyO)).elim

/-- Normality supplies disjoint open expansions for countable discrete closed families. -/
theorem exists_pairwiseDisjoint_open_of_countable_discrete [Countable ι]
    {F : ι → Set X} (hF : IsDiscreteFamily F) (hFc : ∀ i, IsClosed (F i)) :
    ∃ G : ι → Set X, (∀ i, IsOpen (G i)) ∧ (∀ i, F i ⊆ G i) ∧
      Pairwise (fun i j ↦ Disjoint (G i) (G j)) := by
  classical
  obtain ⟨rank, hrank⟩ := exists_injective_nat ι
  let U (i : ι) : Set X := (⋃ j : {j : ι // j ≠ i}, F j)ᶜ
  have hFu := hF.locallyFinite
  have hUo (i : ι) : IsOpen (U i) :=
    ((hFu.comp_injective (Subtype.val_injective (p := fun j : ι ↦ j ≠ i))).isClosed_iUnion
      (fun j ↦ hFc j.val)).isOpen_compl
  have hFU (i : ι) : F i ⊆ U i := by
    intro x hxi hxU
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hxU
    exact disjoint_left.mp (hF.pairwise_disjoint hj) hxj hxi
  have hU_unique {i j : ι} {x : X} (hx : x ∈ F i) (hUj : x ∈ U j) : i = j := by
    by_contra hij
    exact hUj (mem_iUnion_of_mem ⟨i, hij⟩ hx)
  obtain ⟨V, hFV, hVo, hVU⟩ := exists_subset_iUnion_closure_subset
    (hFu.isClosed_iUnion hFc) hUo
    (fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (finite_singleton i).subset fun j hj ↦ (hU_unique hi hj).symm)
    (iUnion_mono hFU)
  have hFVi (i : ι) : F i ⊆ V i := by
    intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hFV (mem_iUnion_of_mem i hx))
    rwa [hU_unique hx (hVU j (subset_closure hxj))]
  let G (i : ι) : Set X := V i \ ⋃ j ∈ {j | rank j < rank i}, closure (V j)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    have hfin : {j | rank j < rank i}.Finite :=
      (finite_lt_nat (rank i)).preimage hrank.injOn
    exact (hVo i).sdiff (hfin.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  · intro i x hx
    refine ⟨hFVi i hx, ?_⟩
    intro hxcl
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxcl
    exact (Nat.ne_of_lt hj) (congrArg rank (hU_unique hx (hVU j hxj)).symm)
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    rcases (lt_or_gt_of_ne (fun h ↦ hij (hrank h))) with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, subset_closure hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, subset_closure hxj.1⟩)

end Expansions

section Layers

variable {X : Type u} {ι : Type v} [TopologicalSpace X]

/-- The points of `A` belonging to at most `n` members of the cover. -/
private def level (A : Set X) (U : ι → Set X) (n : ℕ) : Set X :=
  A \ ⋃ s : {s : Finset ι // s.card > n}, ⋂ i ∈ (s : Finset ι), U i

private theorem isClosed_level {A : Set X} {U : ι → Set X}
    (hA : IsClosed A) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    IsClosed (level A U n) :=
  hA.sdiff (isOpen_iUnion fun s ↦ s.val.finite_toSet.isOpen_biInter fun i _ ↦ hU i)

omit [TopologicalSpace X] in
private theorem level_iff {A : Set X} {U : ι → Set X} {n : ℕ} {x : X} :
    x ∈ level A U n ↔
      x ∈ A ∧ ∀ s : Finset ι, (∀ i ∈ s, x ∈ U i) → s.card ≤ n := by
  simp only [level, Set.mem_sdiff, mem_iUnion, mem_iInter, Subtype.exists, not_exists]
  exact and_congr_right fun _ ↦ ⟨fun h s hs ↦ le_of_not_gt fun hn ↦ h s hn hs,
    fun h s hn hs ↦ (not_lt_of_ge (h s hs)) hn⟩

omit [TopologicalSpace X] in
private theorem level_active {A : Set X} {U : ι → Set X} {n : ℕ} {x : X}
    (hx : x ∈ A) (hfin : {i | x ∈ U i}.Finite) :
    x ∈ level A U n ↔ hfin.toFinset.card ≤ n := by
  rw [level_iff]
  refine ⟨fun h ↦ h.2 _ (fun i hi ↦ hfin.mem_toFinset.mp hi),
    fun h ↦ ⟨hx, fun s hs ↦ (Finset.card_le_card ?_).trans h⟩⟩
  exact fun i hi ↦ hfin.mem_toFinset.mpr (hs i hi)

private abbrev AtLevel (ι : Type*) (n : ℕ) := {s : Finset ι // s.card = n + 1}

private abbrev piece (A : Set X) (U : ι → Set X) (H : Set X) {n : ℕ}
    (s : AtLevel ι n) : Set X :=
  (A \ H) \ ⋃ i : {i : ι // i ∉ (s : Finset ι)}, U i

omit [TopologicalSpace X] in
private theorem piece_pattern {A H : Set X} {U : ι → Set X} {n : ℕ}
    (hH : level A U n ⊆ H) {s : AtLevel ι n} {x : X} (hx : x ∈ piece A U H s) :
    ∀ i, x ∈ U i ↔ i ∈ (s : Finset ι) := by
  classical
  have hs : {i | x ∈ U i} ⊆ (s : Set ι) :=
    fun i hi ↦ by_contra fun his ↦ hx.2 (mem_iUnion_of_mem ⟨i, his⟩ hi)
  have hfin : {i | x ∈ U i}.Finite := s.val.finite_toSet.subset hs
  have hsub : hfin.toFinset ⊆ s.val := fun i hi ↦ hs (hfin.mem_toFinset.mp hi)
  have hn : n < hfin.toFinset.card := lt_of_not_ge fun hc ↦
    hx.1.2 (hH ((level_active hx.1.1 hfin).mpr hc))
  have heq : hfin.toFinset = s.val := Finset.eq_of_subset_of_card_le hsub
    (s.property.trans_le (Nat.succ_le_of_lt hn))
  exact fun i ↦ by rw [← heq, hfin.mem_toFinset]; rfl

omit [TopologicalSpace X] in
private theorem piece_cover {A H : Set X} {U : ι → Set X} {n : ℕ}
    (hH : level A U n ⊆ H) (hfinite : ∀ x ∈ A, {i | x ∈ U i}.Finite) :
    level A U (n + 1) ⊆ H ∪ ⋃ s : AtLevel ι n, piece A U H s := by
  intro x hx
  by_cases hxH : x ∈ H
  · exact Or.inl hxH
  have hxA := (level_iff.mp hx).1
  let hf := hfinite x hxA
  have hcard : hf.toFinset.card = n + 1 := le_antisymm
    ((level_active hxA hf).mp hx)
    (Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ hxH (hH ((level_active hxA hf).mpr h))))
  refine Or.inr (mem_iUnion_of_mem ⟨hf.toFinset, hcard⟩ ⟨⟨hxA, hxH⟩, ?_⟩)
  rintro h
  obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp h
  exact hi (hf.mem_toFinset.mpr hxi)

private theorem discrete_piece {A H : Set X} {U : ι → Set X} {n : ℕ}
    (hA : IsClosed A) (hHo : IsOpen H) (hU : ∀ i, IsOpen (U i))
    (hH : level A U n ⊆ H) (hf : ∀ x ∈ A, {i | x ∈ U i}.Finite) : IsDiscreteFamily (piece A U H (n := n)) := by
  intro x
  by_cases hx : x ∈ level A U (n + 1) \ H
  · obtain ⟨s, hs⟩ := mem_iUnion.mp (((piece_cover hH hf) hx.1).resolve_left hx.2)
    let V : Set X := ⋂ i ∈ s.val, U i
    refine ⟨V, s.val.finite_toSet.isOpen_biInter (fun i _ ↦ hU i), ?_, ?_⟩
    · exact mem_iInter₂.mpr fun i hi ↦ (piece_pattern hH hs i).mpr hi
    have heq (t : AtLevel ι n) (ht : (V ∩ piece A U H t).Nonempty) : t = s := by
      obtain ⟨y, hyV, hyP⟩ := ht
      apply Subtype.ext
      have hsub : s.val ⊆ t.val := fun i hi ↦
        (piece_pattern hH hyP i).mp (mem_iInter₂.mp hyV i hi)
      exact (Finset.eq_of_subset_of_card_le hsub (s.property.trans t.property.symm).ge).symm
    exact fun i hi j hj ↦ (heq i hi).trans (heq j hj).symm
  · have hc := (isClosed_level hA hU (n + 1)).sdiff hHo
    refine ⟨(level A U (n + 1) \ H)ᶜ, hc.isOpen_compl, hx, ?_⟩
    intro s hs
    obtain ⟨y, hy, hys⟩ := hs
    have hpattern := piece_pattern hH hys
    have hfin : {i | y ∈ U i}.Finite :=
      s.val.finite_toSet.subset fun i hi ↦ (hpattern i).mp hi
    have heq : hfin.toFinset = s.val := Finset.ext fun i ↦
      (hfin.mem_toFinset).trans (hpattern i)
    exact (hy ⟨(level_active hys.1.1 hfin).mpr (by rw [heq, s.property]), hys.1.2⟩).elim


variable [NormalSpace X]

private theorem expand_layer {A H : Set X} {U : ι → Set X} {n : ℕ}
    (hA : IsClosed A) (hU : ∀ i, IsOpen (U i)) (hHo : IsOpen H) (hH : level A U n ⊆ H)
    (hf : ∀ x ∈ A, {i | x ∈ U i}.Finite)
    (expand : ∀ F : AtLevel ι n → Set X, IsDiscreteFamily F → (∀ i, IsClosed (F i)) →
      ∃ G : AtLevel ι n → Set X, (∀ i, IsOpen (G i)) ∧ (∀ i, F i ⊆ G i) ∧
        Pairwise (fun i j ↦ Disjoint (G i) (G j))) :
    ∃ V : AtLevel ι n → Set X, (∀ s, IsOpen (V s)) ∧ LocallyFinite V ∧
      (∀ s, V s ⊆ ⋂ i ∈ s.val, U i) ∧ level A U (n + 1) ⊆ H ∪ ⋃ s, V s := by
  have hC := discrete_piece hA hHo hU hH hf
  have hCc (s : AtLevel ι n) : IsClosed (piece A U H s) :=
    (hA.sdiff hHo).sdiff (isOpen_iUnion fun i ↦ hU i.val)
  obtain ⟨G, hGo, hCG, hGd⟩ := expand _ hC hCc
  obtain ⟨V, hVd, hVo, hCV, hVU⟩ := discrete_open_expansion hC hCc hGo hCG hGd
    (fun s ↦ s.val.finite_toSet.isOpen_biInter fun i _ ↦ hU i)
    (fun s x hx ↦ mem_iInter₂.mpr fun i hi ↦ (piece_pattern hH hx i).mpr hi)
  exact ⟨V, hVo, hVd.locallyFinite,
    hVU, (piece_cover hH hf).trans (union_subset_union_right H (iUnion_mono hCV))⟩

omit [NormalSpace X] in
/-- A countable union of locally finite layers can be made locally finite by
deleting from each layer the earlier closed sets. -/
private theorem locallyFinite_cut_layers {J : ℕ → Type*} {V : ∀ n, J n → Set X}
    (hV : ∀ n, LocallyFinite (V n)) {K : ℕ → Set X} {x : X} {m : ℕ}
    (hx : x ∈ interior (K m)) :
    ∃ N ∈ 𝓝 x, {i : Sigma J | ((V i.1 i.2 \ ⋃ k < i.1, K k) ∩ N).Nonempty}.Finite := by
  choose N hN hNf using fun n ↦ hV n x
  let W := interior (K m) ∩ ⋂ n ≤ m, N n
  have hW : W ∈ 𝓝 x :=
    inter_mem (isOpen_interior.mem_nhds hx) ((biInter_mem (finite_le_nat m)).mpr fun n _ ↦ hN n)
  have hfin : (⋃ n ≤ m, Sigma.mk n '' {j | (V n j ∩ N n).Nonempty}).Finite :=
    (finite_le_nat m).biUnion fun n _ ↦ (hNf n).image (Sigma.mk n)
  refine ⟨W, hW, hfin.subset ?_⟩
  rintro ⟨n, j⟩ ⟨y, hyV, hyW⟩
  have hnm : n ≤ m := le_of_not_gt fun hmn ↦
    hyV.2 (mem_iUnion₂.mpr ⟨m, hmn, interior_subset hyW.1⟩)
  exact mem_iUnion₂.mpr ⟨n, hnm, j, ⟨y, hyV.1, mem_iInter₂.mp hyW.2 n hnm⟩, rfl⟩

/-- An open cover that is point-finite off a distinguished open set has a locally
finite open refinement whenever the discrete closed families indexed by each
finite-multiplicity layer can be expanded to disjoint open families. -/
private theorem refine_cover_with_distinguished {O : Set X} (hO : IsOpen O)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hc : Oᶜ ⊆ ⋃ i, U i)
    (hf : ∀ x ∈ Oᶜ, {i | x ∈ U i}.Finite)
    (expand : ∀ n (F : AtLevel ι n → Set X), IsDiscreteFamily F →
      (∀ i, IsClosed (F i)) → ∃ G : AtLevel ι n → Set X, (∀ i, IsOpen (G i)) ∧
        (∀ i, F i ⊆ G i) ∧ Pairwise (fun i j ↦ Disjoint (G i) (G j))) :
    ∃ (J : Type v) (W : J → Set X) (label : J → Option ι), (∀ j, IsOpen (W j)) ∧
      (⋃ j, W j) = univ ∧ LocallyFinite W ∧ ∀ j, W j ⊆ (label j).elim O U := by
  classical
  let A := Oᶜ
  let H (n : ℕ) := {S : Set X // IsOpen S ∧ level A U n ⊆ S}
  have hzero : ∅ ∈ {S : Set X | IsOpen S ∧ level A U 0 ⊆ S} := by
    refine ⟨isOpen_empty, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (level_iff.mp hx).1)
    have h := (level_iff.mp hx).2 {i} (fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hi)
    simp at h
  let V (n : ℕ) (S : H n) := (expand_layer hO.isClosed_compl hU S.property.1
    S.property.2 hf (expand n)).choose
  have hV (n : ℕ) (S : H n) := (expand_layer hO.isClosed_compl hU S.property.1
    S.property.2 hf (expand n)).choose_spec
  let S : ∀ n, H n := fun n ↦ Nat.rec (motive := H) ⟨∅, hzero⟩
    (fun k R ↦ ⟨R.val ∪ ⋃ j, V k R j, R.property.1.union (isOpen_iUnion (hV k R).1),
      (hV k R).2.2.2⟩) n
  have hSUnion (n : ℕ) : S n = (⋃ k < n, ⋃ j, V k (S k) j : Set X) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change (S n).val ∪ (⋃ j, V n (S n) j) = ⋃ k < n + 1, ⋃ j, V k (S k) j
      rw [ih, biUnion_lt_succ]
  have hK (n : ℕ) : ∃ B, IsOpen B ∧ level A U n ⊆ B ∧ closure B ⊆ (S n).val :=
    normal_exists_closure_subset (isClosed_level hO.isClosed_compl hU n)
      (S n).property.1 (S n).property.2
  choose B hBo hAB hBS using hK
  let T := ⋃ n, B n
  have hAT : A ⊆ T := by
    intro x hx
    let hfx := hf x hx
    exact mem_iUnion_of_mem _ (hAB _ ((level_active hx hfx).mpr le_rfl))
  obtain ⟨B₀, hB₀o, hB₀, hB₀O⟩ := normal_exists_closure_subset
    (isOpen_iUnion hBo).isClosed_compl hO (compl_subset_comm.mp hAT)
  let J₀ := Σ n : ℕ, AtLevel ι n
  let K (n : ℕ) := closure (B (n + 1))
  let W₀ (j : J₀) := (V j.1 (S j.1) j.2 \ ⋃ k < j.1, K k) \ closure B₀
  let W : Option J₀ → Set X := fun j ↦ j.elim O W₀
  have hlabel (n : ℕ) (s : AtLevel ι n) : ∃ i, i ∈ s.val :=
    Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos n)
  let label : Option J₀ → Option ι := Option.map fun j ↦ (hlabel j.1 j.2).choose
  refine ⟨Option J₀, W, label, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨n, j⟩)
    · exact hO
    · exact (((hV n (S n)).1 j).sdiff
        ((finite_lt_nat n).isClosed_biUnion fun k _ ↦ isClosed_closure)).sdiff isClosed_closure
  · rw [iUnion_eq_univ_iff]
    intro x
    by_cases hxO : x ∈ O
    · exact ⟨none, hxO⟩
    have hxT : x ∈ T := hAT hxO
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxT
    have hExist : ∃ k, ∃ j, x ∈ V k (S k) j := by
      have hxS : x ∈ (S n).val := hBS n (subset_closure hxn)
      rw [hSUnion n] at hxS
      obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp hxS
      obtain ⟨j, hj⟩ := mem_iUnion.mp hk
      exact ⟨k, j, hj⟩
    obtain ⟨j, hj⟩ := Nat.find_spec hExist
    refine ⟨some ⟨Nat.find hExist, j⟩, ⟨⟨hj, ?_⟩, fun hx ↦ hxO (hB₀O hx)⟩⟩
    intro hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    have hxS : x ∈ (S (k + 1)).val := hBS (k + 1) hxk
    rw [hSUnion] at hxS
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hxS
    exact Nat.find_min hExist (lt_of_le_of_lt (Nat.le_of_lt_succ hl) hk) (mem_iUnion.mp hxl)
  · rw [locallyFinite_option]
    intro x
    by_cases hxT : x ∈ T
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hxT
      cases n with
      | zero =>
        have hemp : B 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
          (hBS 0 (subset_closure hy) : y ∈ (∅ : Set X))
        simp [hemp] at hn
      | succ m =>
        have hxm : x ∈ interior (K m) := mem_interior_iff_mem_nhds.mpr
          (mem_of_superset ((hBo (m + 1)).mem_nhds hn) subset_closure)
        obtain ⟨N, hNx, hN⟩ := locallyFinite_cut_layers
          (V := fun n ↦ V n (S n)) (fun n ↦ (hV n (S n)).2.1) hxm
        exact ⟨N, hNx, hN.subset fun i hi ↦ by
          obtain ⟨y, hy, hyN⟩ := hi
          exact ⟨y, hy.1, hyN⟩⟩
    · refine ⟨B₀, hB₀o.mem_nhds (hB₀ hxT), finite_empty.subset ?_⟩
      rintro i ⟨y, hy, hyB₀⟩
      exact (hy.2 (subset_closure hyB₀)).elim
  · rintro (_ | ⟨n, j⟩)
    · exact Subset.rfl
    · exact sdiff_subset.trans (sdiff_subset.trans fun x hx ↦
        mem_iInter₂.mp ((hV n (S n)).2.2.1 j hx) _ (hlabel n j).choose_spec)

/-- The relative point-finite refinement lemma for collectionwise normal spaces. -/
theorem exists_locallyFinite_refinement_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) {O : Set X} (hO : IsOpen O)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hc : Oᶜ ⊆ ⋃ i, U i)
    (hf : ∀ x ∈ Oᶜ, {i | x ∈ U i}.Finite) :
    ∃ (J : Type v) (W : J → Set X) (label : J → Option ι), (∀ j, IsOpen (W j)) ∧
      (⋃ j, W j) = univ ∧ LocallyFinite W ∧ ∀ j, W j ⊆ (label j).elim O U := by
  have : CollectionwiseNormalSpace X := hX
  exact refine_cover_with_distinguished hO hU hc hf (fun _ _ hFd hFc ↦
    CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen hFc hFd)

/-- The countable relative point-finite refinement lemma under normality. -/
theorem exists_locallyFinite_refinement_of_countable_pointFinite [Countable ι]
    {O : Set X} (hO : IsOpen O) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hc : Oᶜ ⊆ ⋃ i, U i) (hf : ∀ x ∈ Oᶜ, {i | x ∈ U i}.Finite) :
    ∃ (J : Type v) (W : J → Set X) (label : J → Option ι), (∀ j, IsOpen (W j)) ∧
      (⋃ j, W j) = univ ∧ LocallyFinite W ∧ ∀ j, W j ⊆ (label j).elim O U :=
  refine_cover_with_distinguished hO hU hc hf
    (fun _ _ ↦ exists_pairwiseDisjoint_open_of_countable_discrete)

/-- The relative point-finite cover lemma only needs expansions for discrete
families of the same infinite cardinality as the original cover. -/
theorem exists_locallyFinite_refinement_of_disjointOpenExpansions [Infinite ι]
    (hX : HasDisjointOpenExpansions X ι) {O : Set X} (hO : IsOpen O)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hc : Oᶜ ⊆ ⋃ i, U i)
    (hf : ∀ x ∈ Oᶜ, {i | x ∈ U i}.Finite) :
    ∃ (J : Type v) (W : J → Set X) (label : J → Option ι), (∀ j, IsOpen (W j)) ∧
      (⋃ j, W j) = univ ∧ LocallyFinite W ∧ ∀ j, W j ⊆ (label j).elim O U := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_finset_of_infinite ι)
  exact refine_cover_with_distinguished hO hU hc hf fun n ↦
    hX.of_embedding ((Function.Embedding.subtype (fun s : Finset ι ↦
      s.card = n + 1)).trans e.toEmbedding)

end Layers

/-- Every collectionwise normal T₁ space that is a countable union of closed
discrete sets is paracompact. Expand a layer of singletons inside the original
cover, then delete earlier closed shrunk layers to obtain local finiteness. -/
theorem paracompactSpace_of_collectionwiseNormal_closedDiscrete_cover
    {X : Type u} [TopologicalSpace X] [T1Space X] [CollectionwiseNormalSpace X]
    {K : ℕ → Set X} (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n))
    (hcover : ⋃ n, K n = univ) : ParacompactSpace X where
  locallyFinite_refinement ι U hU hUc := by
    classical
    choose i hi using iUnion_eq_univ_iff.mp hUc
    have hsingleton (n : ℕ) : IsDiscreteFamily (fun x : K n ↦ ({x.val} : Set X)) := by
      intro x
      by_cases hx : x ∈ K n
      · obtain ⟨O, hO, hOK⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hK n).2 x hx
        have hxO : x ∈ O := ((show x ∈ O ∩ K n by rw [hOK]; exact mem_singleton x)).1
        refine ⟨O, hO, hxO, ?_⟩
        have hpoint (y : K n) (hy : (O ∩ {y.val}).Nonempty) : y.val = x := by
          obtain ⟨z, hz, hzy⟩ := hy
          have heq := mem_singleton_iff.mp hzy
          exact mem_singleton_iff.mp (hOK ▸ (⟨heq ▸ hz, y.property⟩ : y.val ∈ O ∩ K n))
        exact fun y hy z hz ↦ Subtype.ext ((hpoint y hy).trans (hpoint z hz).symm)
      · refine ⟨(K n)ᶜ, (hK n).1.isOpen_compl, hx, ?_⟩
        intro y hy
        obtain ⟨z, hz, hzy⟩ := hy
        exact (hz ((mem_singleton_iff.mp hzy).symm ▸ y.property)).elim
    have hstep (n : ℕ) : ∃ V : K n → Set X, LocallyFinite V ∧ (∀ x, IsOpen (V x)) ∧
        K n ⊆ ⋃ x, V x ∧ ∀ x, V x ⊆ U (i x.val) := by
      obtain ⟨G, hGo, hKG, hGd⟩ :=
        CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen
          (fun _ : K n ↦ isClosed_singleton) (hsingleton n)
      obtain ⟨V, hVd, hVo, hKV, hVU⟩ :=
        discrete_open_expansion (hsingleton n) (fun _ ↦ isClosed_singleton) hGo hKG hGd
          (fun x ↦ hU (i x.val)) (fun x ↦ singleton_subset_iff.mpr (hi x.val))
      exact ⟨V, hVd.locallyFinite, hVo,
        fun x hx ↦ mem_iUnion_of_mem ⟨x, hx⟩ (hKV ⟨x, hx⟩ (mem_singleton x)), hVU⟩
    choose V hVf hVo hKV hVU using hstep
    choose O hOo hKO hOV using fun n ↦
      normal_exists_closure_subset (hK n).1 (isOpen_iUnion (hVo n)) (hKV n)
    let W (j : Σ n, K n) := V j.1 j.2 \ ⋃ k < j.1, closure (O k)
    refine ⟨Σ n, K n, W, fun j ↦ (hVo _ _).sdiff ?_, ?_, ?_,
      fun j ↦ ⟨i j.2.val, sdiff_subset.trans (hVU _ _)⟩⟩
    · exact (finite_lt_nat j.1).isClosed_biUnion fun _ _ ↦ isClosed_closure
    · apply iUnion_eq_univ_iff.mpr
      intro x
      obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.mp hcover x
      have hex : ∃ n, ∃ j, x ∈ V n j := ⟨m, mem_iUnion.mp (hKV m hm)⟩
      obtain ⟨j, hj⟩ := Nat.find_spec hex
      refine ⟨⟨Nat.find hex, j⟩, hj, ?_⟩
      rintro hk
      obtain ⟨k, hkn, hxk⟩ := mem_iUnion₂.mp hk
      exact Nat.find_min hex hkn (mem_iUnion.mp (hOV k hxk))
    · intro x
      obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.mp hcover x
      have hxm : x ∈ interior (closure (O m)) :=
        interior_maximal subset_closure (hOo m) (hKO m hm)
      exact locallyFinite_cut_layers hVf (K := fun n ↦ closure (O n)) hxm

section PerfectNormality

variable {X : Type*} [TopologicalSpace X]

/-- In a perfectly normal space each open set is a countable union of closed sets. -/
theorem exists_closed_nat_cover_of_isOpen [PerfectlyNormalSpace X]
    {U : Set X} (hU : IsOpen U) :
    ∃ A : ℕ → Set X, (∀ m, IsClosed (A m)) ∧ (⋃ m, A m) = U := by
  obtain ⟨B, hBo, hB⟩ := isGδ_iff_eq_iInter_nat.mp hU.isClosed_compl.isGδ
  refine ⟨fun m ↦ (B m)ᶜ, fun m ↦ (hBo m).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hB, compl_compl]

/-- Perfect normality gives the closed-interior refinements of monotone open
covers in the countable paracompactness criterion. -/
theorem countablyParacompactSpace_of_perfectlyNormal [PerfectlyNormalSpace X] :
    CountablyParacompactSpace X := by
  rw [countablyParacompactSpace_iff_monotone_open_cover]
  intro W hWo hWmono hWcov
  choose A hAc hAu using fun i ↦ exists_closed_nat_cover_of_isOpen (hWo i)
  have hA (i j : ℕ) : A i j ⊆ W i := fun x hx ↦ hAu i ▸ mem_iUnion_of_mem j hx
  choose B hBo hAB hBW using fun i j ↦ normal_exists_closure_subset (hAc i j) (hWo i) (hA i j)
  let F (n : ℕ) := ⋃ i ≤ n, ⋃ j ≤ n, closure (B i j)
  refine ⟨F, ?_, ?_, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  · intro n
    exact (finite_le_nat n).isClosed_biUnion fun i _ ↦
      (finite_le_nat n).isClosed_biUnion fun j _ ↦ isClosed_closure
  · intro n x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, _, hx⟩ := mem_iUnion₂.mp hx
    exact hWmono hi (hBW i j hx)
  · obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hWcov x
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hAu i ▸ hi)
    refine ⟨max i j, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset ((hBo i j).mem_nhds (hAB i j hj)) fun y hy ↦ ?_
    exact mem_iUnion₂.mpr ⟨i, le_max_left _ _, mem_iUnion₂.mpr ⟨j, le_max_right _ _, subset_closure hy⟩⟩

end PerfectNormality

end UWCommons.MichaelSelections
