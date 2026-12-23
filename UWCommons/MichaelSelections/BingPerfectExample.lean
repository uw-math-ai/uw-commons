module

public import Mathlib.Topology.Order.WithTop
public import UWCommons.MichaelSelections.BingExample

import UWCommons.MichaelSelections.PointFiniteCover

/-!
# A perfectly normal space with an unexpandable discrete family

Ernest Michael, *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Proposition 5.1 and the proof of Theorem 3.1(c),
p. 798, uses Bing's Example H. For any uncountable type of labels there is a
perfectly normal Hausdorff space with a discrete closed family of singleton
sets indexed by the labels and with no disjoint open expansion. The same
example separates perfect normality from the compact-or-whole Banach
selection property in §3 of Michael's *Continuous Selections. I*.

The construction here uses Bing's Example G and the convergent sequence
`WithTop ℕ`. Over every finite level keep a copy of the Boolean cube.
At the limit level keep only the marked points. The Bing–Hanner
modification isolates every point in the finite levels. The limit level
is a closed Gδ. A single Boolean coordinate separates any partition of its
marked points. Point-countable open families that meet the limit level
remain countable: group them by the first finite level above which their
chosen open cylinders are present, then use the result for Example G
on each group.

* R. H. Bing, *Metrization of topological spaces*, Canadian J. Math. **3**
  (1951), 175–186, Examples G and H, <https://doi.org/10.4153/cjm-1951-022-3>.
* E. Michael, *Some extension theorems for continuous functions*,
  <https://doi.org/10.2140/pjm.1953.3.789>.
* E. Michael, *Continuous Selections. I*, Ann. of Math. **63** (1956), 361–382,
  <https://doi.org/10.2307/1969615>.
-/

public section

open Filter Set TopologicalSpace Topology

namespace UWCommons.MichaelSelections

namespace BingPerfectExample

/-- The product of Example G with a convergent sequence, with only the marked
points retained in the limit level. -/
abbrev Levels (D : Type*) :=
  {p : BingExample D × WithTop ℕ // p.2 = ⊤ → p.1 ∈ range BingExample.marked}

/-- The limit level of the sequence of cubes. -/
def limitLevel (D : Type*) : Set (Levels D) := {p | p.val.2 = ⊤}

end BingPerfectExample

/-- The discrete modification of the sequence of cubes, retaining the
product neighborhoods at marked points of the limit level. -/
abbrev BingPerfectExample (D : Type*) :=
  BingHanner (BingPerfectExample.Levels D) (BingPerfectExample.limitLevel D)

namespace BingPerfectExample

variable {D : Type*}

/-- The marked point of the limit level corresponding to a label. -/
noncomputable def marked (d : D) : BingPerfectExample D :=
  BingHanner.of ⟨(BingExample.marked d, ⊤), fun _ ↦ mem_range_self d⟩

/-- Put a point of the cube in the indicated finite level. -/
def atLevel (n : ℕ) (x : BingExample D) : BingPerfectExample D :=
  BingHanner.of ⟨(x, n), fun h ↦ (WithTop.coe_ne_top h).elim⟩

/-- Projection to the coordinates of the Boolean cube. -/
def coordinates (x : BingPerfectExample D) : BingExample D := x.val.val.1

/-- Projection to the finite or limit level. -/
def level (x : BingPerfectExample D) : WithTop ℕ := x.val.val.2

theorem continuous_coordinates : Continuous (coordinates (D := D)) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_val_bingHanner)

theorem continuous_level : Continuous (level (D := D)) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_val_bingHanner)

@[simp] theorem coordinates_marked (d : D) :
    coordinates (marked d) = BingExample.marked d := by
  unfold coordinates marked
  rfl

@[simp] theorem level_marked (d : D) : level (marked d) = ⊤ := by
  unfold level marked
  rfl

theorem marked_injective : Function.Injective (marked (D := D)) :=
  fun _ _ h ↦ BingExample.marked_injective (congrArg coordinates h)

theorem mem_range_marked_iff {x : BingPerfectExample D} :
    x ∈ range marked ↔ level x = ⊤ := by
  constructor
  · rintro ⟨d, rfl⟩
    exact level_marked d
  · intro hx
    obtain ⟨d, hd⟩ := x.val.property hx
    refine ⟨d, BingHanner.val_injective (Subtype.ext ?_)⟩
    exact Prod.ext hd hx.symm

theorem isClosed_range_marked : IsClosed (range (marked (D := D))) := by
  rw [show range (marked (D := D)) = level ⁻¹' {⊤} from
    Set.ext fun _ ↦ mem_range_marked_iff]
  exact isClosed_singleton.preimage continuous_level

theorem isOpen_of_disjoint_range_marked {V : Set (BingPerfectExample D)}
    (hV : Disjoint V (range marked)) : IsOpen V :=
  isOpen_of_subset_compl_bingHanner fun _ hx hm ↦
    Set.disjoint_left.mp hV hx (mem_range_marked_iff.mpr hm)

/-- An open set can be enlarged by arbitrary isolated points. -/
private theorem isOpen_union_of_marked_subset {V S : Set (BingPerfectExample D)}
    (hV : IsOpen V) (hS : S ∩ range marked ⊆ V) : IsOpen (V ∪ S) := by
  have heq : V ∪ S = V ∪ (S \ range marked) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · by_cases hm : x ∈ range marked
        · exact Or.inl (hS ⟨hx, hm⟩)
        · exact Or.inr ⟨hx, hm⟩
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx.1
  rw [heq]
  exact hV.union (isOpen_of_disjoint_range_marked
    (Set.disjoint_left.mpr fun _ hx hm ↦ hx.2 hm))

private theorem isClopen_coordinate (A : Set D) :
    IsClopen {x : BingPerfectExample D | coordinates x A = true} := by
  have hc := (BingExample.continuous_eval A).comp (continuous_coordinates (D := D))
  exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete {true}).preimage hc⟩

instance : T2Space (BingPerfectExample D) := inferInstanceAs (T2Space (BingHanner _ _))

instance : NormalSpace (BingPerfectExample D) := by
  constructor
  intro S T hS hT hST
  let A := marked ⁻¹' S
  let C := {x : BingPerfectExample D | coordinates x A = true}
  have hC : IsClopen C := isClopen_coordinate A
  let V := C \ T
  let W := Cᶜ \ S
  have hmem (d : D) : marked d ∈ C ↔ marked d ∈ S :=
    BingExample.marked_apply_eq_true_iff d A
  have hSV : S ∩ range marked ⊆ V := by
    rintro _ ⟨hx, d, rfl⟩
    exact ⟨(hmem d).mpr hx, fun h ↦ Set.disjoint_left.mp hST hx h⟩
  have hTW : T ∩ range marked ⊆ W := by
    rintro _ ⟨hx, d, rfl⟩
    refine ⟨fun h ↦ Set.disjoint_left.mp hST ((hmem d).mp h) hx, ?_⟩
    exact fun h ↦ Set.disjoint_left.mp hST h hx
  refine ⟨V ∪ S, W ∪ T, isOpen_union_of_marked_subset (hC.2.sdiff hT) hSV,
    isOpen_union_of_marked_subset (hC.1.isOpen_compl.sdiff hS) hTW,
    subset_union_right, subset_union_right, Set.disjoint_left.mpr ?_⟩
  rintro x (hxV | hxS) (hxW | hxT)
  · exact hxW.1 hxV.1
  · exact hxV.2 hxT
  · exact hxW.2 hxS
  · exact Set.disjoint_left.mp hST hxS hxT

/-- Every subset is a Gδ, since one coordinate distinguishes its marked
points and the open tails eventually exclude each unmarked point. -/
theorem isGδ_set (S : Set (BingPerfectExample D)) : IsGδ S := by
  let A := marked ⁻¹' S
  let C := {x : BingPerfectExample D | coordinates x A = true}
  let V (n : ℕ) := C ∩ level ⁻¹' Ioi (n : WithTop ℕ)
  have hV (n : ℕ) : IsOpen (V n) :=
    (isClopen_coordinate A).2.inter (isOpen_Ioi.preimage continuous_level)
  have hmem (d : D) : marked d ∈ C ↔ marked d ∈ S :=
    BingExample.marked_apply_eq_true_iff d A
  have hSV (n : ℕ) : S ∩ range marked ⊆ V n := by
    rintro _ ⟨hx, d, rfl⟩
    exact ⟨(hmem d).mpr hx, WithTop.coe_lt_top n⟩
  refine isGδ_iff_eq_iInter_nat.mpr
    ⟨fun n ↦ V n ∪ S, fun n ↦ isOpen_union_of_marked_subset (hV n) (hSV n), ?_⟩
  ext x
  refine ⟨fun hx ↦ mem_iInter.mpr fun _ ↦ Or.inr hx, fun hx ↦ ?_⟩
  by_contra hxS
  have hxV (n : ℕ) : x ∈ V n := (mem_iInter.mp hx n).resolve_right hxS
  have htop : level x = ⊤ := by
    by_contra h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    have hlt : (n : WithTop ℕ) < level x := (hxV n).2
    rw [← hn] at hlt
    exact (lt_irrefl (n : WithTop ℕ)) hlt
  obtain ⟨d, rfl⟩ := mem_range_marked_iff.mpr htop
  exact hxS ((hmem d).mp (hxV 0).1)

instance : PerfectlyNormalSpace (BingPerfectExample D) where
  closed_gdelta {S} _ := isGδ_set S

/-- The marked points form a discrete closed family of singletons. -/
theorem isDiscreteFamily_marked : IsDiscreteFamily (fun d : D ↦ {marked d}) := by
  intro x
  obtain ⟨U, hU, hxU, hUd⟩ := BingExample.isDiscreteFamily_marked (coordinates x)
  refine ⟨coordinates ⁻¹' U, hU.preimage continuous_coordinates, hxU, ?_⟩
  rintro i ⟨_, hxi, hUi⟩ j ⟨_, hxj, hUj⟩
  obtain rfl := mem_singleton_iff.mp hUi
  obtain rfl := mem_singleton_iff.mp hUj
  exact hUd ⟨_, hxi, mem_singleton _⟩ ⟨_, hxj, mem_singleton _⟩

/-- An open neighborhood of a marked point contains an open cube
neighborhood in every sufficiently high finite level. -/
private theorem exists_tail_of_isOpen {V : Set (BingPerfectExample D)} (hV : IsOpen V)
    {d : D} (hd : marked d ∈ V) :
    ∃ (W : Set (BingExample D)) (N : ℕ), IsOpen W ∧ BingExample.marked d ∈ W ∧
      ∀ n ≥ N, ∀ x ∈ W, atLevel n x ∈ V := by
  obtain ⟨U, hU, S, hS, rfl⟩ := isOpen_bingHanner_iff.mp hV
  have hdU : (marked d).val ∈ U := hd.resolve_right fun h ↦ hS h rfl
  obtain ⟨P, hP, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨W, J, hW, hJ, hdW, hdJ, hP⟩ :=
    isOpen_prod_iff.mp hP _ _ hdU
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (WithTop.tendsto_coe_atTop (ι := ℕ) (hJ.mem_nhds hdJ))
  exact ⟨W, N, hW, hdW, fun n hn x hx ↦ Or.inl (hP ⟨hx, hN n hn⟩)⟩

/-- A point-countable open family meeting the limit level is countable. -/
theorem countable_of_pointCountable_of_mem_range_marked {ι : Type*}
    {V : ι → Set (BingPerfectExample D)} (hVo : ∀ i, IsOpen (V i))
    (hVc : ∀ x, {i | x ∈ V i}.Countable) (hV : ∀ i, ∃ d, marked d ∈ V i) : Countable ι := by
  choose d hd using hV
  choose W N hWo hWd hWN using fun i ↦ exists_tail_of_isOpen (hVo i) (hd i)
  have hN (n : ℕ) : {i | N i = n}.Countable := by
    apply Set.countable_coe_iff.mp
    let I := {i // N i = n}
    refine BingExample.countable_of_pointCountable_of_mem_range_marked (ι := I)
      (V := fun i ↦ W i.val) (fun i ↦ hWo i.val) (fun x ↦ ?_) (fun i ↦ ⟨d i.val, hWd i.val⟩)
    refine ((hVc (atLevel n x)).preimage Subtype.val_injective).mono ?_
    exact fun i hi ↦ hWN i.val n i.property.le x hi
  rw [← countable_univ_iff]
  have heq : (⋃ n, {i | N i = n}) = (univ : Set ι) :=
    iUnion_eq_univ_iff.mpr fun i ↦ ⟨N i, rfl⟩
  rw [← heq]
  exact countable_iUnion hN

/-- Every point-countable open cover has a precise locally finite open
refinement. Its countably many terms meeting the limit level suffice
there, and all points in finite levels are isolated. -/
theorem exists_locallyFinite_open_refinement_of_pointCountable {ι : Type*}
    (U : ι → Set (BingPerfectExample D)) (hUo : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ)
    (hUcount : ∀ x, {i | x ∈ U i}.Countable) :
    ∃ V : ι → Set (BingPerfectExample D), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  let : CountablyParacompactSpace (BingPerfectExample D) :=
    countablyParacompactSpace_of_perfectlyNormal
  apply exists_locallyFinite_open_refinement_of_countable_at_nonisolated
    (S := range marked) (fun x hx ↦ isOpen_singleton_bingHanner
      (fun h ↦ hx (mem_range_marked_iff.mpr h))) U hUo hUc
  apply Set.countable_coe_iff.mp
  refine countable_of_pointCountable_of_mem_range_marked
    (fun i ↦ hUo i.val) (fun x ↦ (hUcount x).preimage Subtype.val_injective) ?_
  rintro ⟨i, _, ⟨d, rfl⟩, hd⟩
  exact ⟨d, hd⟩

/-- A disjoint open family meeting the limit level is countable. -/
theorem countable_of_pairwiseDisjoint_of_mem_range_marked {ι : Type*}
    {V : ι → Set (BingPerfectExample D)} (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hV : ∀ i, ∃ d, marked d ∈ V i) : Countable ι :=
  countable_of_pointCountable_of_mem_range_marked hVo (fun _ ↦ Set.Subsingleton.countable
    fun _ hi _ hj ↦ by_contra fun hij ↦ Set.disjoint_left.mp (hVd hij) hi hj) hV

/-- The uncountable marked family has no disjoint open expansion, although
the ambient space is perfectly normal. -/
theorem not_collectionwiseNormalSpace [Uncountable D] :
    ¬ CollectionwiseNormalSpace (BingPerfectExample D) := by
  intro h
  let : CollectionwiseNormalSpace (BingPerfectExample D) := h
  obtain ⟨V, hVo, hsub, hVd⟩ := CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen
    (fun _ ↦ isClosed_singleton) (isDiscreteFamily_marked (D := D))
  exact not_countable (countable_of_pairwiseDisjoint_of_mem_range_marked hVo hVd
    (fun d ↦ ⟨d, hsub d (mem_singleton _)⟩))

end BingPerfectExample

end UWCommons.MichaelSelections
