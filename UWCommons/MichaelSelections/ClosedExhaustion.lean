module

public import UWCommons.MichaelSelections.ContinuousSelectionsI

/-!
# Selections on an increasing closed cover

Let `X` be the union of an increasing sequence of closed subspaces, and suppose
that a subset of `X` is closed if its intersection with each subspace is closed
there. Fix a target space and a class of allowed fibers containing all
singletons. If every lower hemicontinuous correspondence with allowed fibers
admits a continuous selection on each subspace, then every such correspondence
on `X` admits a continuous selection extending any compatible prescription on
a closed subset of `X`.

This is a sequential version of the selection argument in Michael's *Some
extension theorems for continuous functions*, Pacific J. Math. **3** (1953),
789–806, Proposition 2.4, pp. 791–792, <https://doi.org/10.2140/pjm.1953.3.789>.
The proof uses the singleton prescription of Example 1.3* of *Continuous
Selections. I*, Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>. The closed convex, compact convex,
compact-or-whole, and separable-fiber tests from §3 then transfer the corresponding
domain conditions from the subspaces to their union. Tau Ceti's
`TauCeti.TopCat.normalSpace_of_isColimit` already gives normality for sequential
colimits along closed embeddings by assembling real separating functions.
-/

public section

open Set Topology TopologicalSpace

namespace UWCommons.MichaelSelections

universe u v

variable {X : Type u} [TopologicalSpace X] {K : ℕ → Set X}

/-- A lower hemicontinuous correspondence on an increasing closed exhaustion
has a continuous selection if each stage has the selection property for
the given target and class of fibers. The topology is determined by the stages,
and the class of fibers contains every singleton. -/
theorem exists_selection_of_closedExhaustion {E : Type v} [TopologicalSpace E]
    (hK : ∀ n, IsClosed (K n)) (hmono : Monotone K) (hcover : ⋃ n, K n = univ)
    (hweak : ∀ S : Set X, (∀ n, IsClosed ((Subtype.val : K n → X) ⁻¹' S)) → IsClosed S)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ n (G : K n → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K n, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  classical
  let Sol (n : ℕ) := {f : C(K n, E) // ∀ x : K n, f x ∈ F x.val}
  have step (n : ℕ) (f : Sol n) :
      ∃ g : Sol (n + 1), ∀ x : K n, g.val ⟨x.val, hmono n.le_succ x.property⟩ = f.val x := by
    let B : Set (K (n + 1)) := Subtype.val ⁻¹' K n
    let p : C(B, K n) :=
      ⟨fun x ↦ ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨g, hg, heq⟩ := exists_selection_extend_of_value_property
      (P := fun _ ↦ P) (fun _ ↦ hsingle) (select (n + 1))
      (hF.comp continuous_subtype_val) (fun x ↦ hPF x.val)
      ((hK n).preimage continuous_subtype_val) (g := f.val.comp p)
      (fun x ↦ f.property (p x))
    refine ⟨⟨g, hg⟩, fun x ↦ ?_⟩
    exact DFunLike.congr_fun heq (⟨⟨x.val, hmono n.le_succ x.property⟩, x.property⟩ : B)
  obtain ⟨f₀, hf₀⟩ := select 0 (F ∘ Subtype.val) (hF.comp continuous_subtype_val)
    (fun x ↦ hPF x.val)
  let f : ∀ n, Sol n := Nat.rec ⟨f₀, hf₀⟩ fun n s ↦ (step n s).choose
  have hstep (n : ℕ) (x : K n) : (f (n + 1)).val ⟨x.val, hmono n.le_succ x.property⟩ =
      (f n).val x := (step n (f n)).choose_spec x
  have hagree {n m : ℕ} (h : n ≤ m) (x : X) (hx : x ∈ K n) :
      (f m).val ⟨x, hmono h hx⟩ = (f n).val ⟨x, hx⟩ := by
    induction h with
    | refl => rfl
    | @step m h ih => exact (hstep m ⟨x, hmono h hx⟩).trans ih
  have hhit (x : X) : ∃ n, x ∈ K n := mem_iUnion.mp (hcover ▸ mem_univ x)
  choose index hindex using hhit
  let g (x : X) := (f (index x)).val ⟨x, hindex x⟩
  have hg (n : ℕ) (x : K n) : g x.val = (f n).val x := by
    rcases le_total (index x.val) n with h | h
    · exact (hagree h x.val (hindex x.val)).symm
    · exact hagree h x.val x.property
  have hcont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro S hS
    exact hweak (g ⁻¹' S) fun n ↦
      hS.preimage ((f n).val.continuous.congr fun x ↦ (hg n x).symm)
  exact ⟨⟨g, hcont⟩, fun x ↦ (f (index x)).property ⟨x, hindex x⟩⟩

/-- Selection on each stage of a closed exhaustion gives selection with a
prescription on any closed subset of the union, for a class of fibers that
contains all singletons. The topology of the union is determined by the
topologies of the stages. -/
theorem exists_selection_extend_of_closedExhaustion {E : Type v} [TopologicalSpace E]
    (hK : ∀ n, IsClosed (K n)) (hmono : Monotone K) (hcover : ⋃ n, K n = univ)
    (hweak : ∀ S : Set X, (∀ n, IsClosed ((Subtype.val : K n → X) ⁻¹' S)) → IsClosed S)
    {P : Set E → Prop} (hsingle : ∀ y, P {y})
    (select : ∀ n (G : K n → Set E), LowerHemicontinuous G → (∀ x, P (G x)) →
      ∃ f : C(K n, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property (P := fun _ ↦ P) (fun _ ↦ hsingle)
    (fun _ ↦ exists_selection_of_closedExhaustion hK hmono hcover hweak hsingle select)
    hF hPF hA hg

section Characterizations

variable (hK : ∀ n, IsClosed (K n)) (hmono : Monotone K) (hcover : ⋃ n, K n = univ)
  (hweak : ∀ S : Set X, (∀ n, IsClosed ((Subtype.val : K n → X) ⁻¹' S)) → IsClosed S)

include hK hmono hcover hweak

/-- A space with the topology determined by an increasing closed cover is
paracompact Hausdorff exactly when each stage is. The sufficient implication
uses both directions of Michael's Theorem 3.2″. -/
theorem paracompactHausdorff_iff_closedExhaustion :
    (T2Space X ∧ ParacompactSpace X) ↔ ∀ n, T2Space (K n) ∧ ParacompactSpace (K n) := by
  constructor
  · rintro ⟨hT, hP⟩ n
    exact ⟨inferInstance, (hK n).isClosedEmbedding_subtypeVal.paracompactSpace⟩
  · intro hstage
    have : T1Space X := ⟨fun x ↦ hweak {x} fun n ↦ by
      have : T2Space (K n) := (hstage n).1
      exact (subsingleton_singleton.preimage Subtype.val_injective).isClosed⟩
    apply paracompactHausdorff_iff_hasClosedConvexSelections.{u, u}.mpr
    intro E _ _ _ F hF hne hc hv
    refine exists_selection_of_closedExhaustion (E := E) hK hmono hcover hweak
      (P := fun S : Set E ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
      (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ hF
      (fun x ↦ ⟨hne x, hc x, hv x⟩)
    intro n G hG hGprops
    have : T2Space (K n) := (hstage n).1
    exact (paracompactHausdorff_iff_hasClosedConvexSelections.mp (hstage n)) E G hG
      (fun x ↦ (hGprops x).1) (fun x ↦ (hGprops x).2.1) (fun x ↦ (hGprops x).2.2)

/-- The compact-or-whole equivalence of §3 gives the closed-exhaustion
criterion for collectionwise normality. -/
theorem collectionwiseNormal_iff_closedExhaustion :
    CollectionwiseNormalSpace X ↔ ∀ n, CollectionwiseNormalSpace (K n) := by
  constructor
  · intro h n
    exact (hK n).isClosedEmbedding_subtypeVal.collectionwiseNormalSpace
  · intro hstage
    apply collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mpr
    intro E _ _ _ F hF hne hv hcomp
    refine exists_selection_of_closedExhaustion hK hmono hcover hweak
      (P := fun S ↦ S.Nonempty ∧ Convex ℝ S ∧ (IsCompact S ∨ S = univ))
      (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩) ?_ hF
      (fun x ↦ ⟨hne x, hv x, hcomp x⟩)
    intro n G hG hGprops
    exact (collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mp (hstage n)) E G hG
      (fun x ↦ (hGprops x).1) (fun x ↦ (hGprops x).2.1) (fun x ↦ (hGprops x).2.2)

/-- The closed real interval test transfers normality and countable
paracompactness from the closed stages to the union. -/
theorem countablyParacompactNormal_iff_closedExhaustion :
    (NormalSpace X ∧ CountablyParacompactSpace X) ↔
      ∀ n, NormalSpace (K n) ∧ CountablyParacompactSpace (K n) := by
  constructor
  · rintro ⟨hN, hP⟩ n
    exact ⟨(hK n).isClosedEmbedding_subtypeVal.normalSpace,
      (hK n).isClosedEmbedding_subtypeVal.countablyParacompactSpace⟩
  · intro hstage
    apply countablyParacompactNormal_iff_hasClosedRealSelections.mpr
    intro F hF hne hc hv
    refine exists_selection_of_closedExhaustion hK hmono hcover hweak
      (P := fun S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
      (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩) ?_ hF
      (fun x ↦ ⟨hne x, hc x, hv x⟩)
    intro n G hG hGprops
    exact (countablyParacompactNormal_iff_hasClosedRealSelections.mp (hstage n)) G hG
      (fun x ↦ (hGprops x).1) (fun x ↦ (hGprops x).2.1) (fun x ↦ (hGprops x).2.2)

/-- For an increasing closed cover determining the topology, normality and
locally finite refinability of point-finite open covers pass to the union.
Apply the compact convex selection characterization of §3. -/
theorem normalSpace_and_pointFiniteCoverRefinements_of_closedExhaustion
    (hstage : ∀ n, NormalSpace (K n) ∧
      HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} (K n)) :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} X := by
  apply normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mpr
  intro E _ _ _ F hF hne hv hcomp
  refine exists_selection_of_closedExhaustion hK hmono hcover hweak
    (P := fun S ↦ S.Nonempty ∧ Convex ℝ S ∧ IsCompact S)
    (fun y ↦ ⟨singleton_nonempty y, convex_singleton y, isCompact_singleton⟩) ?_ hF
    (fun x ↦ ⟨hne x, hv x, hcomp x⟩)
  intro n G hG hGprops
  exact (normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mp
    (hstage n)) E G hG (fun x ↦ (hGprops x).1) (fun x ↦ (hGprops x).2.1)
    (fun x ↦ (hGprops x).2.2)

/-- The separable-fiber selection characterization gives preservation of
normality and locally finite refinability of point-countable open covers
under increasing closed covers determining the topology. -/
theorem normalSpace_and_pointCountableCoverRefinements_of_closedExhaustion
    (hstage : ∀ n, NormalSpace (K n) ∧
      HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} (K n)) :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X := by
  apply normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mpr
  intro E _ _ _ F hF hne hc hv hsep
  refine exists_selection_of_closedExhaustion hK hmono hcover hweak
    (P := fun S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ IsSeparable S)
    (fun y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y,
      (finite_singleton y).isSeparable⟩) ?_ hF (fun x ↦ ⟨hne x, hc x, hv x, hsep x⟩)
  intro n G hG hGprops
  exact (normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mp
    (hstage n)) E G hG (fun x ↦ (hGprops x).1) (fun x ↦ (hGprops x).2.1)
    (fun x ↦ (hGprops x).2.2.1) (fun x ↦ (hGprops x).2.2.2)

end Characterizations

end UWCommons.MichaelSelections
