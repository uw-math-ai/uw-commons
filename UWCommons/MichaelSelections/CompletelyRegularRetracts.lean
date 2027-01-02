module

public import UWCommons.MichaelSelections.MetrizableSubspaceExtension

import Mathlib.Order.Filter.Cocardinal
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Polish
import PaperLib.Topology.Compactification.DieudonneCompletion

/-!
# Absolute retracts for completely regular Hausdorff spaces

Michael's *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, <https://doi.org/10.2140/pjm.1953.3.789>,
Theorem 3.2(e), pp. 793–794, states that a metrizable absolute retract
for metrizable spaces is an absolute retract for completely regular
Hausdorff spaces exactly when it is compact. A metrizable absolute
neighborhood retract for metrizable spaces is an absolute neighborhood
retract for completely regular Hausdorff spaces exactly when it is
locally compact and separable.

Proposition 5.3, pp. 799–800, gives the necessary compactness and local
compactness for arbitrary completely regular Hausdorff absolute
(neighborhood) retracts. The test space here uses a discrete set with one
adjoined point and a cocardinal neighborhood filter. It has the simultaneous
stabilization property used in Michael's ordinal construction.

Proposition 2.5, p. 792, credited to Hu, says that a completely regular
Hausdorff absolute retract (respectively absolute neighborhood retract)
for completely regular Hausdorff spaces is an absolute extensor
(respectively absolute neighborhood extensor) for normal Hausdorff spaces.

Lemma 4.4, p. 796, relates local compactness to being open in every
Hausdorff space in which the given space sits densely, or locally closed
in every Hausdorff space in which it is embedded. The reverse implications
here use complete regularity to supply a compact Hausdorff ambient space.
Lemma 4.6 gives two compactification statements. A compact subspace is
closed in a compact Hausdorff compactification of the full domain. A
locally compact σ-compact subspace is closed in a locally compact σ-compact
extension of a neighborhood.

The retraction characterization relies on the closed-subset Banach extension
and the metric factorization used in Theorem 3.2(b) and (d). These build
on the selection theorem of *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, Theorem 3.2″ and footnote 3.
-/

open Set Filter Topology TopologicalSpace

namespace UWCommons.MichaelSelections

universe u v

@[instance_reducible] private def adjoinFilterPoint {I : Type u} (l : Filter I) : TopologicalSpace (Option I) where
  IsOpen s := none ∈ s → Option.some ⁻¹' s ∈ l
  isOpen_univ := by simp
  isOpen_inter _ _ hs ht hp := inter_mem (hs hp.1) (ht hp.2)
  isOpen_sUnion S hS hp := by
    obtain ⟨s, hsS, hps⟩ := mem_sUnion.mp hp
    exact mem_of_superset (hS s hsS hps) (preimage_mono (subset_sUnion_of_mem hsS))

section FilterPoint

variable {I : Type u} {l : Filter I}

private theorem adjoinFilterPoint_isOpen {s : Set (Option I)} :
    @IsOpen _ (adjoinFilterPoint l) s ↔ (none ∈ s → Option.some ⁻¹' s ∈ l) :=
  Iff.rfl

private theorem isClopen_adjoinFilterPoint_some
    (h : ∀ i : I, ∀ᶠ j in l, j ≠ i) (i : I) :
    let := adjoinFilterPoint l
    IsClopen ({some i} : Set (Option I)) := by
  let := adjoinFilterPoint l
  refine ⟨isOpen_compl_iff.mp (adjoinFilterPoint_isOpen.mpr fun _ ↦ ?_),
    adjoinFilterPoint_isOpen.mpr (by simp)⟩
  exact (h i).mono fun j hj hji ↦ hj (Option.some.inj hji)

private theorem t1Space_adjoinFilterPoint (h : ∀ i : I, ∀ᶠ j in l, j ≠ i) :
    @T1Space _ (adjoinFilterPoint l) := by
  let := adjoinFilterPoint l
  refine ⟨fun x ↦ ?_⟩
  ·
    cases x with
    | none => exact isOpen_compl_iff.mp (adjoinFilterPoint_isOpen.mpr (by simp))
    | some i => exact (isClopen_adjoinFilterPoint_some h i).isClosed

private theorem completelyRegularSpace_adjoinFilterPoint
    (h : ∀ i : I, ∀ᶠ j in l, j ≠ i) :
    @CompletelyRegularSpace _ (adjoinFilterPoint l) := by
  let := adjoinFilterPoint l
  let : ZeroDimensionalSpace (Option I) :=
    zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mpr fun x ↦
      ⟨fun s ↦ ⟨fun hs ↦ by
        obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.mp hs
        cases x with
        | none =>
          exact ⟨t, ⟨⟨isOpen_compl_iff.mp (adjoinFilterPoint_isOpen.mpr fun h' ↦
            (h' hxt).elim), hto⟩, hxt⟩, hts⟩
        | some i =>
          exact ⟨{some i}, ⟨isClopen_adjoinFilterPoint_some h i, mem_singleton _⟩,
            singleton_subset_iff.mpr (hts hxt)⟩,
        fun ⟨t, ⟨ht, hx⟩, hts⟩ ↦ mem_of_superset (ht.isOpen.mem_nhds hx) hts⟩⟩
  infer_instance

private theorem tendsto_some_adjoinFilterPoint :
    let := adjoinFilterPoint l
    Tendsto (Option.some : I → Option I) l (𝓝 none) := by
  let := adjoinFilterPoint l
  refine tendsto_def.mpr fun s hs ↦ ?_
  obtain ⟨t, hts, hto, hnt⟩ := mem_nhds_iff.mp hs
  exact mem_of_superset ((adjoinFilterPoint_isOpen.mp hto) hnt) (preimage_mono hts)

end FilterPoint

section RetractionTest

variable {Y K : Type u} [TopologicalSpace Y] [TopologicalSpace K] [T35Space K]
  {e : Y → K}

/-- If a completely regular Hausdorff space retracts from a neighborhood in
every completely regular Hausdorff space in which it is embedded as a
closed subset, then its image in any completely regular Hausdorff space
is a retract of an open neighborhood. In the global case the retraction
is defined on the entire ambient space.

The auxiliary domain contains one copy of the entire ambient space per
isolated index, and a copy of the embedded space at the filter point.
Continuity at the filter point forces a common isolated slice on which
a retraction still fixes every point of the embedded space. -/
private theorem retract_open_of_closedEmbedding_test (he : IsEmbedding e)
    {global : Prop}
    (test : ∀ (X : Type u) [TopologicalSpace X] [T35Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          (∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ∧ (global → U = univ)) :
    ∃ (V : Set K) (_ : IsOpen V) (heV : range e ⊆ V) (r : C(V, Y)),
      (∀ y : Y, r ⟨e y, heV (mem_range_self y)⟩ = y) ∧ (global → V = univ) := by
  let : T2Space Y := he.t2Space
  let c := Order.succ (max (Cardinal.mk Y) Cardinal.aleph0)
  have hc : c.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have hYc : Cardinal.mk Y < c := (le_max_left _ _).trans_lt
    (Order.lt_succ (max (Cardinal.mk Y) Cardinal.aleph0))
  obtain ⟨I, hI⟩ : ∃ I : Type u, Cardinal.mk I = c := CanLift.prf c trivial
  let l : Filter I := Filter.cocardinal I hc
  have hl : l.NeBot := by
    rw [neBot_iff]
    intro ht
    have h0 : (∅ : Set I) ∈ l := ht ▸ Filter.mem_bot
    have hh := Filter.mem_cocardinal.mp h0
    simp only [compl_empty, Cardinal.mk_univ, hI] at hh
    exact lt_irrefl _ hh
  let : TopologicalSpace (Option I) := adjoinFilterPoint l
  let : T1Space (Option I) := t1Space_adjoinFilterPoint Filter.eventually_cocardinal_ne
  let : T35Space (Option I) :=
    @T35Space.mk _ _ inferInstance
      (completelyRegularSpace_adjoinFilterPoint Filter.eventually_cocardinal_ne)
  let S : Set (Option I × K) := {p | p.1 = none → p.2 ∈ range e}
  let j (y : Y) : S := ⟨(none, e y), fun _ ↦ mem_range_self y⟩
  have hjc : Continuous j := (continuous_const.prodMk he.continuous).subtype_mk _
  have hj : IsClosedEmbedding j := by
    refine ⟨⟨.of_comp hjc (continuous_snd.comp continuous_subtype_val) he.isInducing,
      fun y z h ↦ he.injective (congrArg (fun x : S ↦ x.val.2) h)⟩, ?_⟩
    have heq : range j = (fun x : S ↦ x.val.1) ⁻¹' {none} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rfl
      · intro hx
        have hxn : x.val.1 = none := hx
        obtain ⟨y, hy⟩ := x.property hxn
        exact ⟨y, Subtype.ext (Prod.ext hxn.symm hy)⟩
    exact heq ▸ isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  obtain ⟨U, hU, hjU, r, hr, hglob⟩ := test S j hj
  let point (i : I) (x : K) : S := ⟨(some i, x), fun h ↦ (Option.some_ne_none _ h).elim⟩
  have ht (y : Y) : Tendsto (fun i ↦ point i (e y)) l (𝓝 (j y)) := by
    rw [IsInducing.subtypeVal.tendsto_nhds_iff]
    exact tendsto_some_adjoinFilterPoint.prodMk_nhds tendsto_const_nhds
  have hstay (y : Y) : ∀ᶠ i in l, point i (e y) ∈ U :=
    (ht y).eventually (hU.mem_nhds (hjU (mem_range_self y)))
  have hfix (y : Y) : ∀ᶠ i in l, ∃ h : point i (e y) ∈ U, r ⟨point i (e y), h⟩ = y := by
    have havoid (z : Y) : ∀ᶠ i in l,
        ∀ h : point i (e y) ∈ U, r ⟨point i (e y), h⟩ ≠ z ∨ y = z := by
      by_cases hz : y = z
      · exact Eventually.of_forall fun _ _ ↦ Or.inr hz
      let W : Set U := r ⁻¹' ({z}ᶜ : Set Y)
      have hWo : IsOpen W := isClosed_singleton.isOpen_compl.preimage r.continuous
      have hjW : j y ∈ Subtype.val '' W :=
        ⟨⟨j y, hjU (mem_range_self y)⟩, by simpa [W, hr y] using hz, rfl⟩
      filter_upwards [(ht y).eventually ((hU.isOpenMap_subtype_val _ hWo).mem_nhds hjW)] with i hi h
      obtain ⟨p, hp, hpval⟩ := hi
      have heq : p = ⟨point i (e y), h⟩ := Subtype.ext hpval
      exact Or.inl (heq ▸ hp)
    filter_upwards [hstay y, (eventually_cardinal_forall hYc).mpr havoid] with i hi hz
    refine ⟨hi, ?_⟩
    exact ((hz (r ⟨point i (e y), hi⟩) hi).resolve_left (not_not_intro rfl)).symm
  obtain ⟨i, hi⟩ := ((eventually_cardinal_forall hYc).mpr hfix).exists
  let k : C(K, S) := ⟨point i, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let V := k ⁻¹' U
  have heV : range e ⊆ V := by
    rintro _ ⟨y, rfl⟩
    exact (hi y).choose
  refine ⟨V, hU.preimage k.continuous, heV, r.comp (k.restrictPreimage U), ?_, ?_⟩
  · intro y
    exact (hi y).choose_spec
  · intro hg
    simp [V, hglob hg]

end RetractionTest

public section

/-- Michael, Proposition 5.3, pp. 799–800, global case. A completely
regular Hausdorff absolute retract for completely regular Hausdorff
spaces is compact. -/
theorem compactSpace_of_completelyRegularHausdorffRetract
    {Y : Type u} [TopologicalSpace Y] [T35Space Y]
    (h : ∀ (X : Type u) [TopologicalSpace X] [T35Space X]
      (j : Y → X), IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) :
    CompactSpace Y := by
  obtain ⟨V, _, heV, r, hr, hV⟩ := retract_open_of_closedEmbedding_test
    (isEmbedding_stoneCechUnit (X := Y)) (global := True) (fun X _ _ j hj ↦ by
      obtain ⟨f, hf⟩ := h X j hj
      exact ⟨univ, isOpen_univ, subset_univ _, f.restrict univ, hf, fun _ ↦ rfl⟩)
  have : CompactSpace V := isCompact_iff_compactSpace.mp (hV trivial ▸ isCompact_univ)
  exact (show Function.Surjective r from fun y ↦
    ⟨⟨stoneCechUnit y, heV (mem_range_self y)⟩, hr y⟩).compactSpace r.continuous

/-- Michael, Proposition 5.3, pp. 799–800, neighborhood case. A completely
regular Hausdorff absolute neighborhood retract for completely regular
Hausdorff spaces is locally compact. -/
theorem locallyCompactSpace_of_completelyRegularHausdorffNeighborhoodRetract
    {Y : Type u} [TopologicalSpace Y] [T35Space Y]
    (h : ∀ (X : Type u) [TopologicalSpace X] [T35Space X]
      (j : Y → X), IsClosedEmbedding j →
        ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) :
    LocallyCompactSpace Y := by
  obtain ⟨V, hVo, heV, r, hr, _⟩ := retract_open_of_closedEmbedding_test
    (isEmbedding_stoneCechUnit (X := Y)) (global := False) (fun X _ _ j hj ↦ by
      obtain ⟨U, hU, hjU, f, hf⟩ := h X j hj
      exact ⟨U, hU, hjU, f, hf, False.elim⟩)
  have : LocallyCompactSpace V := hVo.locallyCompactSpace
  let j (y : Y) : V := ⟨stoneCechUnit y, heV (mem_range_self y)⟩
  have hj : IsEmbedding j := isEmbedding_stoneCechUnit.codRestrict _ _
  have hclosed : IsClosed (range j) := by
    have heq : range j = {x | j (r x) = x} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact congrArg j (hr y)
      · intro hx
        exact ⟨r x, hx⟩
    rw [heq]
    exact isClosed_eq (hj.continuous.comp r.continuous) continuous_id
  exact IsClosedEmbedding.locallyCompactSpace ⟨hj, hclosed⟩

/-- Michael, Lemma 4.4, p. 796. An embedded locally compact subspace of a
Hausdorff space is locally closed. For the converse use Mathlib's
`IsInducing.locallyCompactSpace` when the ambient space is locally compact. -/
theorem isLocallyClosed_range_of_locallyCompactSpace
    {Y K : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace K] [T2Space K] {e : Y → K} (he : IsEmbedding e) :
    IsLocallyClosed (range e) := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  rintro _ ⟨y, rfl⟩
  obtain ⟨L, hLc, hyL⟩ := exists_compact_mem_nhds y
  obtain ⟨W, hWo, hWe⟩ := he.isInducing.image_eq_isOpen_inter_range isOpen_interior
    (s := interior L)
  have hyW : e y ∈ W := by
    have hym : e y ∈ e '' interior L :=
      mem_image_of_mem e (mem_interior_iff_mem_nhds.mpr hyL)
    rw [hWe] at hym
    exact hym.1
  apply isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr
  refine ⟨W, hWo.mem_nhds hyW, ?_⟩
  have hsub : W ∩ range e ⊆ e '' L := hWe ▸ image_mono interior_subset
  have heq : (Subtype.val : W → K) ⁻¹' range e = Subtype.val ⁻¹' (e '' L) :=
    Set.Subset.antisymm (fun x hx ↦ hsub ⟨x.property, hx⟩)
      (preimage_mono (image_subset_range e L))
  rw [heq]
  exact (hLc.image he.continuous).isClosed.preimage continuous_subtype_val

/-- The dense case of Michael's Lemma 4.4. -/
theorem isOpen_range_of_locallyCompactSpace_of_dense
    {Y K : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace K] [T2Space K] {e : Y → K} (he : IsDenseEmbedding e) :
    IsOpen (range e) := by
  have heq : coborder (range e) = range e := by
    rw [← inter_univ (coborder (range e)), ← he.dense.closure_range, coborder_inter_closure]
  exact heq ▸ (isLocallyClosed_range_of_locallyCompactSpace he.isEmbedding).isOpen_coborder

/-- Michael's Lemma 4.4 for completely regular Hausdorff spaces, in
terms of embeddings into arbitrary Hausdorff spaces. -/
theorem locallyCompactSpace_iff_dense_open_and_locallyClosed
    (Y : Type u) [TopologicalSpace Y] [T35Space Y] :
    (LocallyCompactSpace Y ↔
      ∀ (K : Type u) [TopologicalSpace K] [T2Space K] (e : Y → K),
        IsDenseEmbedding e → IsOpen (range e)) ∧
    (LocallyCompactSpace Y ↔
      ∀ (K : Type u) [TopologicalSpace K] [T2Space K] (e : Y → K),
        IsEmbedding e → IsLocallyClosed (range e)) := by
  have hlocal (ho : IsOpen (range (stoneCechUnit : Y → StoneCech Y))) :
      LocallyCompactSpace Y := by
    have : LocallyCompactSpace (range (stoneCechUnit : Y → StoneCech Y)) := ho.locallyCompactSpace
    exact (isEmbedding_stoneCechUnit (X := Y)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  refine ⟨⟨fun h _ _ _ _ he ↦ isOpen_range_of_locallyCompactSpace_of_dense he, ?_⟩,
    ⟨fun h _ _ _ _ he ↦ isLocallyClosed_range_of_locallyCompactSpace he, ?_⟩⟩
  · intro h
    exact hlocal (h (StoneCech Y) stoneCechUnit isDenseEmbedding_stoneCechUnit)
  · intro h
    have hLoc := h (StoneCech Y) stoneCechUnit (isEmbedding_stoneCechUnit (X := Y))
    have heq : coborder (range (stoneCechUnit : Y → StoneCech Y)) = range stoneCechUnit := by
      rw [← inter_univ (coborder (range (stoneCechUnit : Y → StoneCech Y))),
        ← (denseRange_stoneCechUnit (α := Y)).closure_range, coborder_inter_closure]
    exact hlocal (heq ▸ hLoc.isOpen_coborder)

/-- Michael, Lemma 4.5, p. 796. A σ-compact subset of a locally compact
space is contained in an open σ-compact subspace. -/
theorem exists_open_isSigmaCompact_superset
    {K : Type*} [TopologicalSpace K] [WeaklyLocallyCompactSpace K]
    {A : Set K} (hA : IsSigmaCompact A) :
    ∃ V : Set K, IsOpen V ∧ IsSigmaCompact V ∧ A ⊆ V := by
  classical
  obtain ⟨F, hF, hAF⟩ := hA
  let enlarge (s : {s : Set K // IsCompact s}) : {t : Set K // IsCompact t} :=
    ⟨(exists_compact_superset s.property).choose, (exists_compact_superset s.property).choose_spec.1⟩
  have henlarge (s : {s : Set K // IsCompact s}) : s.val ⊆ interior (enlarge s).val :=
    (exists_compact_superset s.property).choose_spec.2
  let G : ℕ → {s : Set K // IsCompact s} :=
    Nat.rec ⟨F 0, hF 0⟩ (fun n s ↦ enlarge ⟨s.val ∪ F (n + 1), s.property.union (hF (n + 1))⟩)
  have hG (n : ℕ) : (G n).val ⊆ interior (G (n + 1)).val :=
    subset_union_left.trans (henlarge ⟨_, (G n).property.union (hF (n + 1))⟩)
  have hFG (n : ℕ) : F n ⊆ (G n).val := by
    cases n with
    | zero => exact Subset.rfl
    | succ n =>
      exact subset_union_right.trans ((henlarge ⟨_, (G n).property.union (hF (n + 1))⟩).trans
        interior_subset)
  refine ⟨⋃ n, (G n).val, ?_, isSigmaCompact_iUnion_of_isCompact _ (fun n ↦ (G n).property), ?_⟩
  · have heq : (⋃ n, (G n).val) = ⋃ n, interior (G n).val :=
      Subset.antisymm (iUnion_subset fun n ↦ (hG n).trans (subset_iUnion (fun k ↦ interior (G k).val) (n + 1)))
        (iUnion_mono fun _ ↦ interior_subset)
    rw [heq]
    exact isOpen_iUnion fun _ ↦ isOpen_interior
  · rw [← hAF]
    exact iUnion_mono hFG

/-- Michael, Lemma 4.6, p. 796, compact case. The compact subspace is
closed in the Stone–Čech compactification of the ambient space. -/
theorem exists_compactHausdorff_embedding_closed_on_compact
    {X : Type u} [TopologicalSpace X] [T35Space X] {A : Set X} (hA : IsCompact A) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (e : X → K), IsEmbedding e ∧ IsClosed (e '' A) :=
  ⟨StoneCech X, inferInstance, inferInstance, inferInstance, stoneCechUnit,
    isEmbedding_stoneCechUnit, (hA.image continuous_stoneCechUnit).isClosed⟩

/-- Michael, Theorem 3.2(e), pp. 793–794, global case. A metrizable absolute
retract for metrizable spaces is an absolute retract for completely regular
Hausdorff spaces exactly when it is compact. -/
theorem completelyRegularHausdorffRetract_iff_compactSpace
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [T35Space X] (j : Y → X),
      IsClosedEmbedding j → ∃ r : C(X, Y), Function.LeftInverse r j) ↔ CompactSpace Y := by
  have := hY.metrizableSpace
  refine ⟨compactSpace_of_completelyRegularHausdorffRetract, ?_⟩
  intro hcompact X _ _ j hj
  obtain ⟨K, _, _, _, e, he, hclosed⟩ :=
    exists_compactHausdorff_embedding_closed_on_compact (isCompact_range hj.continuous)
  have hej : IsClosedEmbedding (e ∘ j) :=
    ⟨he.comp hj.isEmbedding, (range_comp e j) ▸ hclosed⟩
  have : TietzeExtension.{u, u} Y :=
    (isAbsoluteRetractForMetrizable_iff_tietzeExtension Y).mp hY
  obtain ⟨r, hr⟩ := (ContinuousMap.id Y).exists_extension' hej
  exact ⟨r.comp ⟨e, he.continuous⟩, fun y ↦ congrFun hr y⟩

/-- Michael, Lemma 4.6, p. 796. A locally compact σ-compact subspace of a
compact Hausdorff space is closed in some locally compact σ-compact open
subspace. Combined with the Stone–Čech embedding this gives the ambient
neighborhood stated in Lemma 4.6. -/
theorem exists_open_sigmaCompact_isClosedEmbedding_of_locallyCompactSpace
    {Y K : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : Y → K} (he : IsEmbedding e) :
    ∃ (V : Set K) (_ : IsOpen V) (_ : SigmaCompactSpace V) (heV : range e ⊆ V),
      IsClosedEmbedding (fun y : Y ↦ (⟨e y, heV (mem_range_self y)⟩ : V)) := by
  let W := coborder (range e)
  have hWo : IsOpen W := (isLocallyClosed_range_of_locallyCompactSpace he).isOpen_coborder
  have : LocallyCompactSpace W := hWo.locallyCompactSpace
  let eW (y : Y) : W := ⟨e y, subset_coborder (mem_range_self y)⟩
  have heW : IsEmbedding eW := he.codRestrict _ _
  obtain ⟨V, hVo, hVσ, heWV⟩ := exists_open_isSigmaCompact_superset
    (isSigmaCompact_range heW.continuous)
  let Z : Set K := Subtype.val '' V
  have hZ : IsOpen Z := hWo.isOpenMap_subtype_val V hVo
  have hZσ : SigmaCompactSpace Z :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (hVσ.image continuous_subtype_val)
  have heZ : range e ⊆ Z := by
    rintro _ ⟨y, rfl⟩
    exact ⟨eW y, heWV (mem_range_self y), rfl⟩
  refine ⟨Z, hZ, hZσ, heZ, ⟨he.codRestrict _ _, ?_⟩⟩
  have hEq : (range (fun y : Y ↦ (⟨e y, heZ (mem_range_self y)⟩ : Z))) =
      Subtype.val ⁻¹' closure (range e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact subset_closure (mem_range_self y)
    · intro hx
      have hxW : x.val ∈ W := by
        obtain ⟨z, _, hz⟩ := x.property
        exact hz ▸ z.property
      have hxR : x.val ∈ range e := mem_coborder_iff_imp.mp hxW hx
      obtain ⟨y, hy⟩ := hxR
      exact ⟨y, Subtype.ext hy⟩
  rw [hEq]
  exact isClosed_closure.preimage continuous_subtype_val

/-- Michael, Lemma 4.6, p. 796, locally compact σ-compact case.
An open neighborhood of the prescribed subspace embeds into a locally
compact σ-compact Hausdorff space, where the prescribed subspace is closed. -/
theorem exists_neighborhood_embedding_closed_on_locallyCompact_sigmaCompact
    {X : Type u} [TopologicalSpace X] [T35Space X] {A : Set X}
    [LocallyCompactSpace A] [SigmaCompactSpace A] :
    ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (K : Type u)
      (_ : TopologicalSpace K) (_ : LocallyCompactSpace K) (_ : SigmaCompactSpace K)
      (_ : T2Space K) (e : U → K),
      IsEmbedding e ∧ IsClosed (range (fun a : A ↦ e ⟨a.val, hAU a.property⟩)) := by
  let j : A → StoneCech X := stoneCechUnit ∘ Subtype.val
  have hj : IsEmbedding j := isEmbedding_stoneCechUnit.comp IsEmbedding.subtypeVal
  obtain ⟨V, hVo, hVσ, hjV, hclosed⟩ :=
    exists_open_sigmaCompact_isClosedEmbedding_of_locallyCompactSpace hj
  let U := stoneCechUnit ⁻¹' V
  have hUo : IsOpen U := hVo.preimage continuous_stoneCechUnit
  have hAU : A ⊆ U := fun x hx ↦ hjV (mem_range_self (⟨x, hx⟩ : A))
  let e (x : U) : V := ⟨stoneCechUnit x.val, x.property⟩
  have he : IsEmbedding e := (isEmbedding_stoneCechUnit.comp IsEmbedding.subtypeVal).codRestrict _ _
  exact ⟨U, hUo, hAU, V, inferInstance, hVo.locallyCompactSpace, hVσ, inferInstance,
    e, he, hclosed.isClosed_range⟩

private theorem isCompletelyMetrizableSpace_of_locallyCompactSpace
    (Y : Type*) [TopologicalSpace Y] [MetrizableSpace Y] [LocallyCompactSpace Y] :
    IsCompletelyMetrizableSpace Y := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let e : Y → UniformSpace.Completion Y := (↑)
  have he : IsDenseEmbedding e := UniformSpace.Completion.isDenseEmbedding_coe
  have hopen := isOpen_range_of_locallyCompactSpace_of_dense he
  have : IsCompletelyMetrizableSpace (range e) := hopen.isCompletelyMetrizableSpace
  exact he.isEmbedding.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- Michael, Theorem 3.2(e), pp. 793–794, neighborhood case. A metrizable
absolute neighborhood retract for metrizable spaces is an absolute
neighborhood retract for completely regular Hausdorff spaces exactly when
it is locally compact and separable. -/
theorem completelyRegularHausdorffNeighborhoodRetract_iff_locallyCompactSpace_separableSpace
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    (∀ (X : Type u) [TopologicalSpace X] [T35Space X] (j : Y → X),
      IsClosedEmbedding j →
      ∃ (U : Set X) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
        ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y) ↔
      LocallyCompactSpace Y ∧ SeparableSpace Y := by
  have := hY.metrizableSpace
  constructor
  · intro h
    have hs := (normalNeighborhoodRetract_iff_separable_completelyMetrizable hY).mp
      (fun X _ _ _ j hj ↦ h X j hj)
    exact ⟨locallyCompactSpace_of_completelyRegularHausdorffNeighborhoodRetract h, hs.1⟩
  · rintro ⟨hlocal, hsep⟩ X _ _ j hj
    have : SecondCountableTopology Y := by
      let : MetricSpace Y := metrizableSpaceMetric Y
      exact UniformSpace.secondCountable_of_separable Y
    have hcomplete := isCompletelyMetrizableSpace_of_locallyCompactSpace Y
    let k : C(X, StoneCech X) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    let e : Y → StoneCech X := k ∘ j
    have he : IsEmbedding e := isEmbedding_stoneCechUnit.comp hj.isEmbedding
    obtain ⟨V, hVo, hVσ, heV, heVclosed⟩ :=
      exists_open_sigmaCompact_isClosedEmbedding_of_locallyCompactSpace he
    have : LocallyCompactSpace V := hVo.locallyCompactSpace
    obtain ⟨W, hWo, hVW, r, hr⟩ :=
      (paracompactNeighborhoodRetract_iff_isCompletelyMetrizableSpace hY).mpr hcomplete V
        _ heVclosed
    let U₀ := k ⁻¹' V
    let kV := k.restrictPreimage V
    let U : Set X := Subtype.val '' (kV ⁻¹' W)
    have hU₀ : IsOpen U₀ := hVo.preimage k.continuous
    have hU : IsOpen U := hU₀.isOpenMap_subtype_val _ (hWo.preimage kV.continuous)
    have hsub : U ⊆ U₀ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    let q : C(U, V) :=
      kV.comp ⟨inclusion hsub, continuous_inclusion hsub⟩
    have hq (x : U) : q x ∈ W := by
      obtain ⟨z, hz, heq⟩ := x.property
      have hz' : (inclusion hsub x : U₀) = z := Subtype.ext heq.symm
      change kV (inclusion hsub x) ∈ W
      rwa [hz']
    have hjU : range j ⊆ U := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨j y, heV (mem_range_self y)⟩, hVW (mem_range_self y), rfl⟩
    refine ⟨U, hU, hjU, r.comp ⟨fun x ↦ ⟨q x, hq x⟩, q.continuous.subtype_mk _⟩, ?_⟩
    intro y
    exact hr y

/-- Michael, Proposition 2.5 (Hu), p. 792, global case. A completely regular
Hausdorff absolute retract for completely regular Hausdorff spaces is an
absolute extensor for normal spaces. -/
theorem exists_extension_of_completelyRegularHausdorffRetract
    {Y : Type u} [TopologicalSpace Y] [T35Space Y]
    (h : ∀ (Z : Type u) [TopologicalSpace Z] [T35Space Z]
      (j : Y → Z), IsClosedEmbedding j → ∃ r : C(Z, Y), Function.LeftInverse r j)
    {X : Type v} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) (g : C(A, Y)) :
    ∃ f : C(X, Y), f.restrict A = g := by
  have hcompact := compactSpace_of_completelyRegularHausdorffRetract h
  obtain ⟨ι, e, _, he, hec⟩ := exists_isEmbedding_pi_unitInterval_card_le Y
  obtain ⟨r, hr⟩ := h (ι → unitInterval) e (hec hcompact)
  have : TietzeExtension.{v, 0} unitInterval := tietzeExtension_unitInterval
  have : TietzeExtension.{v, u} (ι → unitInterval) := Pi.instTietzeExtension
  obtain ⟨q, hq⟩ := ContinuousMap.exists_restrict_eq hA
    ((⟨e, he.continuous⟩ : C(Y, ι → unitInterval)).comp g)
  exact ⟨r.comp q, ContinuousMap.ext fun a ↦
    (congrArg r (DFunLike.congr_fun hq a)).trans (hr (g a))⟩

/-- Michael, Proposition 2.5 (Hu), p. 792, neighborhood case. A completely
regular Hausdorff absolute neighborhood retract for completely regular
Hausdorff spaces is an absolute neighborhood extensor for normal spaces. -/
theorem exists_neighborhood_extension_of_completelyRegularHausdorffNeighborhoodRetract
    {Y : Type u} [TopologicalSpace Y] [T35Space Y]
    (h : ∀ (Z : Type u) [TopologicalSpace Z] [T35Space Z]
      (j : Y → Z), IsClosedEmbedding j →
        ∃ (U : Set Z) (_ : IsOpen U) (hjU : range j ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨j y, hjU (mem_range_self y)⟩ = y)
    {X : Type v} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) (g : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, Y)),
      ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a := by
  obtain ⟨ι, e, _, he, _⟩ := exists_isEmbedding_pi_unitInterval_card_le Y
  obtain ⟨V, hV, heV, r, hr, _⟩ := retract_open_of_closedEmbedding_test he
    (global := False) (fun Z _ _ j hj ↦ by
      obtain ⟨U, hU, hjU, f, hf⟩ := h Z j hj
      exact ⟨U, hU, hjU, f, hf, False.elim⟩)
  have : TietzeExtension.{v, 0} unitInterval := tietzeExtension_unitInterval
  have : TietzeExtension.{v, u} (ι → unitInterval) := Pi.instTietzeExtension
  obtain ⟨q, hq⟩ := ContinuousMap.exists_restrict_eq hA
    ((⟨e, he.continuous⟩ : C(Y, ι → unitInterval)).comp g)
  have hq' (a : A) : q a = e (g a) := DFunLike.congr_fun hq a
  have hAU : A ⊆ q ⁻¹' V := by
    intro a ha
    exact mem_preimage.mpr (hq' ⟨a, ha⟩ ▸ heV (mem_range_self (g ⟨a, ha⟩)))
  refine ⟨q ⁻¹' V, hV.preimage q.continuous, hAU, r.comp (q.restrictPreimage V), fun a ↦ ?_⟩
  have ha : q.restrictPreimage V ⟨a.val, hAU a.property⟩ =
      ⟨e (g a), heV (mem_range_self (g a))⟩ := Subtype.ext (hq' a)
  exact (congrArg r ha).trans (hr (g a))

end

end UWCommons.MichaelSelections
