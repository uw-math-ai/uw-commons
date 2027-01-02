module

public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Separation.BingHanner

import PaperLib.SetTheory.Forcing.InfiniteSunflower

/-!
# Bing's Example G and the domain hypotheses in Michael's selection theorems

For a set (D), form the cube ({0,1}^{mathcal P(D)}). Each (d : D) gives the
point whose coordinate at (A subseteq D) is one exactly when (d in A).
Leave the product neighborhoods at these points and isolate all other points.

The resulting space is completely normal and every countable open cover of
any subspace has a disjoint open refinement. For uncountable (D), the
distinguished points form a discrete closed family of singletons with no
disjoint open expansion. More generally, an open point-countable family
can have only countably many members meeting the distinguished set.
Shanin's uncountable Δ-system lemma gives an uncountable family of
finite-coordinate cylinders whose prescriptions agree wherever their
supports overlap. A single point belongs to all those cylinders.

This separates two characterizations in Ernest Michael, *Continuous
Selections. I*, Annals of Mathematics **63** (1956), 361–382, §3,
<https://doi.org/10.2307/1969615>. Normality and countable paracompactness
characterize closed convex selection with separable Banach targets.
Collectionwise normality characterizes compact-or-whole convex selection with
arbitrary Banach targets. The space is from R. H. Bing, *Metrization of
topological spaces*, Canadian Journal of Mathematics **3** (1951), 175–186,
Example G, <https://doi.org/10.4153/cjm-1951-022-3>.
-/

public section

open Filter Set TopologicalSpace Topology

namespace UWCommons.MichaelSelections

universe u

/-- The underlying set of Bing's Example G, with one Boolean coordinate for
every subset of the set of distinguished points. -/
@[expose] def BingExample (D : Type u) := Set D → Bool

namespace BingExample

variable {D : Type u}

instance instCoeFun : CoeFun (BingExample D) (fun _ ↦ Set D → Bool) where
  coe x := x

/-- The distinguished point corresponding to an element of `D`. -/
noncomputable def marked (d : D) : BingExample D := fun A ↦ by
  classical
  exact if d ∈ A then true else false

theorem marked_apply_eq_true_iff (d : D) (A : Set D) : marked d A = true ↔ d ∈ A := by
  classical
  simp [marked]

theorem marked_injective : Function.Injective (marked (D := D)) := by
  intro d e h
  have he : marked e {d} = true :=
    h ▸ (marked_apply_eq_true_iff _ _).mpr (mem_singleton d)
  exact (mem_singleton_iff.mp ((marked_apply_eq_true_iff _ _).mp he)).symm

/-- A basic cylinder keeps the coordinates in a finite set fixed. -/
@[expose] def cylinder (R : Finset (Set D)) (x : BingExample D) : Set (BingExample D) :=
  {y | ∀ A ∈ R, y A = x A}

private theorem mem_cylinder_self (R : Finset (Set D)) (x : BingExample D) :
    x ∈ cylinder R x := fun _ _ ↦ rfl

private theorem cylinder_subset_of_mem {R : Finset (Set D)} {x y : BingExample D}
    (hy : y ∈ cylinder R x) : cylinder R y ⊆ cylinder R x :=
  fun _ hz A hA ↦ (hz A hA).trans (hy A hA)

noncomputable instance : TopologicalSpace (BingExample D) where
  IsOpen U := ∀ d, marked d ∈ U → ∃ R : Finset (Set D), cylinder R (marked d) ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨∅, subset_univ _⟩
  isOpen_inter U V hU hV := by
    classical
    rintro d ⟨hdU, hdV⟩
    obtain ⟨R, hR⟩ := hU d hdU
    obtain ⟨S, hS⟩ := hV d hdV
    exact ⟨R ∪ S, fun x hx ↦ ⟨hR (fun A hA ↦ hx A (Finset.mem_union_left _ hA)),
      hS (fun A hA ↦ hx A (Finset.mem_union_right _ hA))⟩⟩
  isOpen_sUnion U hU := by
    intro d hd
    obtain ⟨V, hVU, hdV⟩ := mem_sUnion.mp hd
    obtain ⟨R, hR⟩ := hU V hVU d hdV
    exact ⟨R, hR.trans (subset_sUnion_of_mem hVU)⟩

private theorem exists_cylinder_subset {U : Set (BingExample D)} (hU : IsOpen U)
    {d : D} (hd : marked d ∈ U) :
    ∃ R : Finset (Set D), cylinder R (marked d) ⊆ U :=
  hU d hd

private theorem isOpen_cylinder (R : Finset (Set D)) (x : BingExample D) :
    IsOpen (cylinder R x) :=
  fun _ h ↦ ⟨R, cylinder_subset_of_mem h⟩

private theorem isOpen_of_disjoint_range_marked {U : Set (BingExample D)}
    (h : Disjoint U (range marked)) : IsOpen U :=
  fun d hd ↦ (disjoint_left.mp h hd (mem_range_self d)).elim

/-- Evaluation at every subset of `D` is continuous. -/
theorem continuous_eval (A : Set D) : Continuous (fun x : BingExample D ↦ x A) := by
  classical
  apply continuous_def.mpr
  intro V _ d hd
  refine ⟨{A}, fun x hx ↦ ?_⟩
  change x A ∈ V
  rwa [hx A (Finset.mem_singleton_self A)]

instance : T2Space (BingExample D) := by
  apply t2Space_iff_nhds.mpr
  intro x y hxy
  have h : ∃ A, x A ≠ y A := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨A, hA⟩ := h
  refine ⟨{z : BingExample D | z A = x A}, ?_, {z : BingExample D | z A = y A}, ?_, ?_⟩
  · exact ((isOpen_discrete ({x A} : Set Bool)).preimage (continuous_eval A)).mem_nhds
      (mem_singleton (x A))
  · exact ((isOpen_discrete ({y A} : Set Bool)).preimage (continuous_eval A)).mem_nhds
      (mem_singleton (y A))
  · exact disjoint_left.mpr fun z hx hy ↦ hA (hx.symm.trans hy)

/-- The points outside the distinguished family are isolated. -/
theorem isOpen_singleton_of_not_mem_range_marked {x : BingExample D}
    (hx : x ∉ range marked) : IsOpen ({x} : Set (BingExample D)) :=
  isOpen_of_disjoint_range_marked (by simpa using hx)

theorem isClosed_range_marked : IsClosed (range (marked (D := D))) :=
  by simpa only [compl_compl] using
    (isOpen_of_disjoint_range_marked disjoint_compl_left).isClosed_compl

private theorem isOpen_with_isolated_points {V : Set (BingExample D)} (hV : IsOpen V)
    {S : Set (BingExample D)} (hS : S ∩ range marked ⊆ V) : IsOpen (V ∪ S) := by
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
    (disjoint_left.mpr fun _ hx hm ↦ hx.2 hm))

/-- A single coordinate separates the marked points of any separated sets.
The remaining points are isolated, so they can be added individually within
the complements of the opposite closures. -/
instance : CompletelyNormalSpace (BingExample D) := by
  constructor
  intro S T hST hTS
  let A := marked ⁻¹' S
  let C := {x : BingExample D | x A = true}
  have hC : IsClopen C :=
    ⟨(isClosed_discrete ({true} : Set Bool)).preimage (continuous_eval A),
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_eval A)⟩
  let V := C \ closure T
  let W := Cᶜ \ closure S
  have hSV : S ∩ range marked ⊆ V := by
    rintro _ ⟨hx, d, rfl⟩
    exact ⟨(marked_apply_eq_true_iff _ _).mpr hx, fun h ↦ disjoint_left.mp hTS hx h⟩
  have hTW : T ∩ range marked ⊆ W := by
    rintro _ ⟨hx, d, rfl⟩
    refine ⟨fun h ↦ ?_, fun h ↦ disjoint_left.mp hST h hx⟩
    exact disjoint_left.mp hST (subset_closure ((marked_apply_eq_true_iff _ _).mp h)) hx
  refine separatedNhds_iff_disjoint.mp ⟨V ∪ S, W ∪ T,
    isOpen_with_isolated_points (hC.2.sdiff isClosed_closure) hSV,
    isOpen_with_isolated_points (hC.1.isOpen_compl.sdiff isClosed_closure) hTW,
    subset_union_right, subset_union_right, disjoint_left.mpr ?_⟩
  rintro x (hxV | hxS) (hxW | hxT)
  · exact hxW.1 hxV.1
  · exact hxV.2 (subset_closure hxT)
  · exact hxW.2 (subset_closure hxS)
  · exact disjoint_left.mp hST (subset_closure hxS) hxT

/-- The distinguished points are a discrete closed family of singletons. -/
theorem isDiscreteFamily_marked : IsDiscreteFamily (fun d : D ↦ {marked d}) := by
  classical
  intro x
  by_cases hx : x ∈ range marked
  · obtain ⟨d, rfl⟩ := hx
    let R : Finset (Set D) := {{d}}
    refine ⟨cylinder R (marked d), isOpen_cylinder R (marked d), mem_cylinder_self R _, ?_⟩
    have only_d (e : D) (he : (cylinder R (marked d) ∩ {marked e}).Nonempty) :
        e = d := by
      obtain ⟨y, hy, he⟩ := he
      obtain rfl := mem_singleton_iff.mp he
      exact mem_singleton_iff.mp ((marked_apply_eq_true_iff _ _).mp
        ((hy {d} (Finset.mem_singleton_self _)).trans ((marked_apply_eq_true_iff _ _).mpr
          (mem_singleton d))))
    exact fun i hi j hj ↦ (only_d i hi).trans (only_d j hj).symm
  · refine ⟨{x}, isOpen_singleton_of_not_mem_range_marked hx, mem_singleton x, ?_⟩
    rintro i ⟨y, hy, hi⟩ _ _
    exact (hx ⟨i, (mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hy)⟩).elim

/-- Every countable open cover of every subspace has a pairwise disjoint
open refinement with the original index set. Distinct labels of the marked
points are separated by Boolean coordinates. Each remaining point can be
assigned to an open set independently because it is isolated. -/
theorem exists_pairwiseDisjoint_open_refinement_nat (S : Set (BingExample D))
    (U : ℕ → Set S) (hU : ∀ n, IsOpen (U n)) (hcover : ⋃ n, U n = univ) :
    ∃ V : ℕ → Set S, (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧
      (∀ n, V n ⊆ U n) ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
  classical
  choose label hlabel using iUnion_eq_univ_iff.mp hcover
  let A (n : ℕ) : Set D := {d | ∃ x : S, x.val = marked d ∧ label x = n}
  let C (n : ℕ) : Set S := {x | x.val (A n) = true}
  have hC (n : ℕ) : IsClopen (C n) := by
    have hc := (continuous_eval (A n)).comp (continuous_subtype_val (p := (· ∈ S)))
    exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hc,
      (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
  have hmark (x : S) {d : D} (hd : x.val = marked d) (n : ℕ) :
      x ∈ C n ↔ label x = n := by
    change x.val (A n) = true ↔ label x = n
    rw [hd, marked_apply_eq_true_iff]
    exact ⟨fun ⟨y, hy, hyn⟩ ↦ (congrArg label (Subtype.ext (hd.trans hy.symm))).trans hyn,
      fun h ↦ ⟨x, hd, h⟩⟩
  let W (n : ℕ) := (U n ∩ C n) ∩ ⋂ k ∈ Finset.range n, (C k)ᶜ
  have hWo (n : ℕ) : IsOpen (W n) :=
    ((hU n).inter (hC n).2).inter (isOpen_biInter_finset fun k _ ↦ (hC k).1.isOpen_compl)
  have hW_cover_marked (x : S) {d : D} (hd : x.val = marked d) : x ∈ W (label x) := by
    refine ⟨⟨hlabel x, (hmark x hd _).mpr rfl⟩, mem_iInter₂.mpr fun k hk h ↦ ?_⟩
    exact (Finset.mem_range.mp hk).ne' ((hmark x hd k).mp h)
  have hWd : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    have disjoint_of_lt {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) :=
      disjoint_left.mpr fun _ hi hj ↦ mem_iInter₂.mp hj.2 i (Finset.mem_range.mpr hij) hi.1.2
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_of_lt h
    · exact (disjoint_of_lt h).symm
  let L (n : ℕ) : Set S := {x | label x = n ∧ x ∉ ⋃ k, W k}
  have hLo (n : ℕ) : IsOpen (L n) := by
    have heq : L n = ⋃ x ∈ L n, ({x} : Set S) := by
      ext y
      simp
    rw [heq]
    refine isOpen_biUnion fun x hx ↦ ?_
    have hxm : x.val ∉ range marked := by
      rintro ⟨d, hd⟩
      exact hx.2 (mem_iUnion_of_mem _ (hW_cover_marked x hd.symm))
    have heq : ({x} : Set S) = Subtype.val ⁻¹' {x.val} := by
      ext y
      exact mem_singleton_iff.trans (Subtype.ext_iff.trans mem_singleton_iff.symm)
    rw [heq]
    exact (isOpen_singleton_of_not_mem_range_marked hxm).preimage continuous_subtype_val
  let V (n : ℕ) := W n ∪ L n
  refine ⟨V, fun n ↦ (hWo n).union (hLo n), iUnion_eq_univ_iff.mpr fun x ↦ ?_,
    fun n x hx ↦ ?_, fun i j hij ↦ disjoint_left.mpr ?_⟩
  · by_cases hx : x ∈ ⋃ n, W n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨label x, Or.inr ⟨rfl, hx⟩⟩
  · rcases hx with h | h
    · exact h.1.1
    · exact h.1 ▸ hlabel x
  · rintro x (hi | hi) (hj | hj)
    · exact disjoint_left.mp (hWd hij) hi hj
    · exact hj.2 (mem_iUnion_of_mem i hi)
    · exact hi.2 (mem_iUnion_of_mem j hj)
    · exact hij (hi.1.symm.trans hj.1)

instance (S : Set (BingExample D)) : CountablyParacompactSpace S := by
  constructor
  intro U hU hcover
  obtain ⟨V, hVo, hVc, hVU, hVd⟩ := exists_pairwiseDisjoint_open_refinement_nat S U hU hcover
  refine ⟨ULift ℕ, fun i ↦ V i.down, fun i ↦ hVo _, ?_, ?_, fun i ↦ ⟨i.down, hVU _⟩⟩
  · exact iUnion_eq_univ_iff.mpr fun x ↦
      let ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hVc x
      ⟨ULift.up n, hn⟩
  · intro x
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hVc x
    refine ⟨V j, (hVo j).mem_nhds hj, (finite_singleton (ULift.up j)).subset ?_⟩
    rintro ⟨i⟩ ⟨y, hyi, hyj⟩
    suffices i = j by subst i; exact mem_singleton _
    by_contra hij
    exact disjoint_left.mp (hVd hij) hyi hyj

instance : CountablyParacompactSpace (BingExample D) := by
  let e := Homeomorph.Set.univ (BingExample D)
  exact e.countablyParacompactSpace_iff.mp inferInstance

/-- At most countably many members of a point-countable open family can
contain distinguished points. For an uncountable family, the pinned
finite-support Δ-system theorem gives compatible coordinate prescriptions
on uncountably many cylinders. Their common point contradicts point
countability. -/
theorem countable_of_pointCountable_of_mem_range_marked {ι : Type*}
    {V : ι → Set (BingExample D)} (hVo : ∀ i, IsOpen (V i))
    (hVcount : ∀ x, {i | x ∈ V i}.Countable)
    (hV : ∀ i, ∃ d, marked d ∈ V i) : Countable ι := by
  classical
  by_contra h
  choose d hd using hV
  choose R hR using fun i ↦ exists_cylinder_subset (hVo i) (hd i)
  let supp (i : ι) : Set (Set D) := R i
  have hfib (F : Set (Set D)) (_ : F.Finite) (g : F → Bool) :
      {i ∈ (univ : Set ι) | supp i = F ∧ ∀ A : F, marked (d i) A.val = g A}.Countable := by
    let x : BingExample D := fun A ↦ if hA : A ∈ F then g ⟨A, hA⟩ else false
    apply (hVcount x).mono
    rintro i ⟨_, hi, hval⟩
    apply hR i
    intro A hA
    have hAF : A ∈ F := hi ▸ hA
    change (if hA : A ∈ F then g ⟨A, hA⟩ else false) = marked (d i) A
    rw [dite_eq_left hAF, hval ⟨A, hAF⟩]
  obtain ⟨root, _, T, _, hTc, hagree⟩ :=
    Forcing.exists_uncountable_sunflower_agree_on_core
      (mt countable_univ_iff.mp h) (supp := supp) (fun i _ ↦ (R i).finite_toSet)
      (fun i A ↦ marked (d i) A : ι → Set D → Bool) hfib
  let x : BingExample D := fun A ↦
    if hA : ∃ i ∈ T, A ∈ supp i then marked (d hA.choose) A else false
  apply hTc ((hVcount x).mono ?_)
  intro i hi
  apply hR i
  intro A hA
  have hT : ∃ j ∈ T, A ∈ supp j := ⟨i, hi, hA⟩
  change (if hA : ∃ j ∈ T, A ∈ supp j then marked (d hA.choose) A else false) =
    marked (d i) A
  rw [dite_eq_left hT]
  obtain ⟨hj, hAj⟩ := hT.choose_spec
  by_cases heq : hT.choose = i
  · rw [heq]
  · obtain ⟨hroot, hval⟩ := hagree hj hi heq
    have hAr : A ∈ root := hroot ▸ ⟨hAj, hA⟩
    exact hval A hAr

/-- A disjoint family of open sets meeting the distinguished set is
point-countable, so it can have only countably many members. -/
theorem countable_of_pairwiseDisjoint_of_mem_range_marked {ι : Type*}
    {V : ι → Set (BingExample D)} (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hV : ∀ i, ∃ d, marked d ∈ V i) : Countable ι :=
  countable_of_pointCountable_of_mem_range_marked hVo (fun _ ↦ Set.Subsingleton.countable
    fun _ hi _ hj ↦ by_contra fun hij ↦ disjoint_left.mp (hVd hij) hi hj) hV

end BingExample

/-- On a countably paracompact space, an indexed open cover has a precise
locally finite open refinement if only countably many of its terms meet the
set of nonisolated points. Any remaining point can be assigned to a cover
term in an open singleton. -/
theorem exists_locallyFinite_open_refinement_of_countable_at_nonisolated
    {X ι : Type*} [TopologicalSpace X] [CountablyParacompactSpace X] {S : Set X}
    (hS : ∀ x ∉ S, IsOpen ({x} : Set X)) (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ)
    (hcount : {i | ∃ x ∈ S, x ∈ U i}.Countable) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  classical
  let J := {i : ι // ∃ x ∈ S, x ∈ U i}
  have : Countable J := hcount.to_subtype
  let A := ⋃ j : J, U j.val
  have hAo : IsOpen A := isOpen_iUnion fun j ↦ hUo j
  have hAm : S ⊆ A := by
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hUc x
    exact mem_iUnion_of_mem (⟨i, x, hx, hi⟩ : J) hi
  have hopen {T : Set X} (hT : Disjoint T S) : IsOpen T := by
    rw [← biUnion_of_singleton T]
    exact isOpen_biUnion fun x hx ↦ hS x (fun hxS ↦ Set.disjoint_left.mp hT hx hxS)
  have hA_disj : Disjoint Aᶜ S :=
    disjoint_left.mpr fun _ hx hs ↦ hx (hAm hs)
  let Q (k : Option J) := k.elim Aᶜ (fun j ↦ U j.val)
  have hQo (k : Option J) : IsOpen (Q k) := by
    cases k
    · exact hopen hA_disj
    · exact hUo _
  have hQc : ⋃ k, Q k = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
    by_cases hx : x ∈ A
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨some j, hj⟩
    · exact ⟨none, hx⟩
  obtain ⟨W, hWo, hWc, hWlf, hWQ⟩ := CountablyParacompactSpace.precise_refinement Q hQo hQc
  let key (i : ι) : Option J := if h : ∃ x ∈ S, x ∈ U i then some ⟨i, h⟩ else none
  have hkey (i : ι) (j : J) (h : key i = some j) : i = j.val := by
    unfold key at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · cases h
  let B (k : Option J) := W k ∩ A
  have hB_none : B none = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hWQ none h.1 h.2)
  let W' (i : ι) := B (key i)
  have hW'lf : LocallyFinite W' := by
    apply (hWlf.subset (g := B) (fun _ ↦ inter_subset_left)).comp_injOn
    intro i hi j _ hij
    cases he : key i with
    | none =>
      change (B (key i)).Nonempty at hi
      rw [he, hB_none] at hi
      exact (hi.ne_empty rfl).elim
    | some k => exact (hkey i k he).trans (hkey j k (hij.symm.trans he)).symm
  have hW'U (i : ι) : W' i ⊆ U i := by
    cases he : key i with
    | none => simp only [W', he, hB_none, empty_subset]
    | some j =>
      intro x hx
      have hxW : x ∈ W (key i) := hx.1
      rw [he] at hxW
      exact (hkey i j he).symm ▸ hWQ (some j) hxW
  choose label hlabel using iUnion_eq_univ_iff.mp hUc
  let L (i : ι) := {x | x ∉ A ∧ label x = i}
  have hLo (i : ι) : IsOpen (L i) :=
    hopen (hA_disj.mono_left fun _ hx ↦ hx.1)
  let V (i : ι) := W' i ∪ L i
  refine ⟨V, fun i ↦ ((hWo (key i)).inter hAo).union (hLo i),
    iUnion_eq_univ_iff.mpr fun x ↦ ?_, fun x ↦ ?_, fun i x hx ↦ ?_⟩
  · by_cases hx : x ∈ A
    · obtain ⟨k, hk⟩ := iUnion_eq_univ_iff.mp hWc x
      cases k with
      | none => exact (hWQ none hk hx).elim
      | some j =>
        refine ⟨j.val, Or.inl ?_⟩
        have he : key j.val = some j := dite_eq_left j.property
        simpa only [W', he, B] using (show x ∈ W (some j) ∩ A from ⟨hk, hx⟩)
    · exact ⟨label x, Or.inr ⟨hx, rfl⟩⟩
  · by_cases hx : x ∈ A
    · obtain ⟨N, hNx, hNf⟩ := hW'lf x
      refine ⟨N ∩ A, inter_mem hNx (hAo.mem_nhds hx), hNf.subset ?_⟩
      rintro i ⟨y, hy | hy, hyN, hyA⟩
      · exact ⟨y, hy, hyN⟩
      · exact (hy.1 hyA).elim
    · have hx' : x ∉ S := fun h ↦ disjoint_left.mp hA_disj hx h
      refine ⟨{x}, (hS x hx').mem_nhds (mem_singleton _),
        (finite_singleton (label x)).subset ?_⟩
      rintro i ⟨y, hy, hyx⟩
      obtain rfl := mem_singleton_iff.mp hyx
      rcases hy with h | h
      · exact (hx h.2).elim
      · exact h.2.symm
  · rcases hx with hx | hx
    · exact hW'U i hx
    · exact hx.2 ▸ hlabel x

namespace BingExample

variable {D : Type u}

/-- A point-countable open cover of Example G has a precise locally finite
open refinement. -/
theorem exists_locallyFinite_open_refinement_of_pointCountable {ι : Type*}
    (U : ι → Set (BingExample D)) (hUo : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ)
    (hUcount : ∀ x, {i | x ∈ U i}.Countable) :
    ∃ V : ι → Set (BingExample D), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  apply exists_locallyFinite_open_refinement_of_countable_at_nonisolated
    (S := range marked) (fun _ ↦ isOpen_singleton_of_not_mem_range_marked) U hUo hUc
  apply Set.countable_coe_iff.mp
  refine countable_of_pointCountable_of_mem_range_marked
    (fun i ↦ hUo i.val) (fun x ↦ (hUcount x).preimage Subtype.val_injective) ?_
  rintro ⟨i, _, ⟨d, rfl⟩, hd⟩
  exact ⟨d, hd⟩

/-- An uncountable distinguished family has no pairwise disjoint open
expansion. In particular, Bing's example is not collectionwise normal. -/
theorem not_collectionwiseNormalSpace [Uncountable D] :
    ¬ CollectionwiseNormalSpace (BingExample D) := by
  intro h
  let : CollectionwiseNormalSpace (BingExample D) := h
  obtain ⟨V, hVo, hsub, hVd⟩ := CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen
    (fun _ ↦ isClosed_singleton) (isDiscreteFamily_marked (D := D))
  exact not_countable (countable_of_pairwiseDisjoint_of_mem_range_marked hVo hVd
    (fun d ↦ ⟨d, hsub d (mem_singleton _)⟩))

/-- A countable sequence of neighborhoods of a marked point restricts at
most countably many coordinates. Changing an unused coordinate shows that
the intersection cannot be the singleton. -/
theorem not_isGDelta_singleton_marked [Uncountable D] (d : D) :
    ¬ IsGδ ({marked d} : Set (BingExample D)) := by
  classical
  intro h
  obtain ⟨U, hUo, hU⟩ := h.eq_iInter_nat
  have hd (n : ℕ) : marked d ∈ U n :=
    mem_iInter.mp (hU ▸ mem_singleton (marked d)) n
  choose R hR using fun n ↦ exists_cylinder_subset (hUo n) (hd n)
  let K : Set (Set D) := ⋃ n, (R n : Set (Set D))
  have hK : K.Countable := countable_iUnion fun n ↦ (R n).countable_toSet
  have hKne : K ≠ univ := by
    intro heq
    have hcnt : (univ : Set D).Countable := by
      simpa only [heq, preimage_univ] using hK.preimage
        (singleton_injective : Function.Injective (fun e : D ↦ ({e} : Set D)))
    exact not_countable_univ hcnt
  obtain ⟨A, hA⟩ := nonempty_compl.mpr hKne
  let x : BingExample D := fun B ↦ if B = A then !marked d B else marked d B
  have hx (n : ℕ) : x ∈ U n := by
    apply hR n
    intro B hB
    change (if B = A then !marked d B else marked d B) = marked d B
    rw [ite_eq_right (show B ≠ A from fun hBA ↦ hA (mem_iUnion_of_mem n (hBA ▸ hB)))]
  have hxd : x = marked d := mem_singleton_iff.mp (hU.symm ▸ mem_iInter.mpr hx)
  have hbit : (!marked d A) = marked d A := by
    have he := congrArg (fun y : BingExample D ↦ y A) hxd
    simpa only [x, instCoeFun, ite_true] using he
  exact (Bool.not_eq_self _).mp hbit

end BingExample

end UWCommons.MichaelSelections
