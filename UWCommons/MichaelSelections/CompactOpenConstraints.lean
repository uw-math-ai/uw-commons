module

public import UWCommons.MichaelSelections.ContinuousSelectionsI

import Mathlib.Analysis.Convex.PartitionOfUnity
import UWCommons.MichaelSelections.SelectionApplications

/-!
# Open constraints on compact convex selections

Let $X$ be normal and countably paracompact, and let $E$ be a first-countable
Hausdorff real topological vector space. Suppose $X$ admits
continuous selections for lower semicontinuous correspondences into nonempty
compact convex subsets of $E$. If $F$ is such a correspondence and $G$ has
open graph and convex values with $F(x) ∩ G(x)$ nonempty for every $x$, then
$F ∩ G$ has a continuous selection. Every continuous selection of $F ∩ G$
on a closed subset of $X$ extends to a continuous selection on $X$.

Consequently normality and countable paracompactness characterize this
constrained selection property for separable Banach targets. The converse
only tests the constant compact fiber $[0,1]$ in the real line. For
arbitrary Banach targets, the characterization also requires locally
finite refinability of point-finite open covers.

For a nonconvex open constraint the same domain conditions give selections
in the ordinary convex hull of each intersection, with closed-set
prescriptions from the intersections. A further consequence is a prescribed
selection satisfying a compact family of strict, fiberwise convex
inequalities.

This combines the closed prescription in Example 1.3*, the closure and
open-graph intersection rules in Propositions 2.3 and 2.5, and the compact
convex selection results of §3 of Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>. To preserve the open constraint, take
closures only where the intersection has a margin in a neighborhood of
zero. A countable locally finite cover tracks the available margins.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Pointwise

namespace UWCommons.MichaelSelections

universe u v

section GraphMargins

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup E]

/-- Points whose translate of `V` stays in the open constraint, locally
in both the base and the target. -/
private def graphMargin (G : X → Set E) (V : Set E) (x : X) : Set E :=
  {y | (x, y) ∈ interior {p : X × E | ∀ t ∈ V, p.2 + t ∈ G p.1}}

private theorem hasOpenCGraph_graphMargin (G : X → Set E) (V : Set E) :
    HasOpenCGraph (graphMargin G V) := isOpen_interior

private theorem graphMargin_add_mem {G : X → Set E} {V : Set E}
    {x : X} {y t : E} (hy : y ∈ graphMargin G V x) (ht : t ∈ V) :
    y + t ∈ G x :=
  (interior_subset hy) t ht

variable [IsTopologicalAddGroup E]

/-- Every point of an open graph admits a margin from any prescribed
neighborhood basis at zero. -/
private theorem exists_mem_graphMargin {G : X → Set E} (hG : HasOpenCGraph G)
    {V : ℕ → Set E} (hV : (𝓝 (0 : E)).HasAntitoneBasis V) {x : X} {y : E}
    (hy : y ∈ G x) : ∃ n, y ∈ graphMargin G (V n) x := by
  obtain ⟨U, W, hU, hW, hx, hyW, hUW⟩ := isOpen_prod_iff.mp hG x y hy
  have hSum : IsOpen {p : E × E | p.1 + p.2 ∈ W} :=
    hW.preimage (continuous_fst.add continuous_snd)
  obtain ⟨S, T, hSo, hTo, hyS, h0T, hST⟩ := isOpen_prod_iff.mp hSum y 0
    (by simpa only [mem_ofPred_eq, add_zero] using hyW)
  obtain ⟨n, hn⟩ := hV.mem_iff.mp (hTo.mem_nhds h0T)
  refine ⟨n, interior_maximal ?_ (hU.prod hSo) ⟨hx, hyS⟩⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩ t ht
  exact hUW (mk_mem_prod hz (hST (mk_mem_prod hw (hn ht))))

variable [Module ℝ E]

/-- The closed convex hull of the intersection with a positive margin
remains in the original open constraint. -/
private theorem closure_convexHull_graphMargin_subset {G : X → Set E} {V S : Set E}
    {x : X} (hG : Convex ℝ (G x)) (hV : V ∈ 𝓝 (0 : E)) :
    closure (convexHull ℝ (S ∩ graphMargin G V x)) ⊆ G x := by
  let P : Set E := {y | ∀ t ∈ V, y + t ∈ G x}
  have hP : Convex ℝ P := by
    intro y hy z hz a b ha hb hab t ht
    have h := hG (hy t ht) (hz t ht) ha hb hab
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
  have hsub : convexHull ℝ (S ∩ graphMargin G V x) ⊆ P :=
    convexHull_min (fun _ hy t ht ↦ graphMargin_add_mem hy.2 ht) hP
  intro y hy
  have hn : {z | y - z ∈ V} ∈ 𝓝 y :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (by change V ∈ 𝓝 (y - y); simpa only [sub_self] using hV)
  obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.mp (closure_mono hsub hy) _ hn
  simpa only [add_comm z, sub_add_cancel] using hzP (y - z) hz

end GraphMargins

section Selection

variable {X : Type u} {E : Type v} [TopologicalSpace X]
  [NormalSpace X] [CountablyParacompactSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [CountablyParacompactSpace X] in
private theorem exists_selection_compact_of_refinable_openConstraints
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F D : X → Set E} (hF : LowerHemicontinuous F)
    (hFconv : ∀ x, Convex ℝ (F x)) (hDconv : ∀ x, Convex ℝ (D x))
    (hFcomp : ∀ x, IsCompact (F x)) {ι : Type*} (G : ι → X → Set E)
    (hG : ∀ i, HasOpenCGraph (G i)) (hne : ∀ x, (F x).Nonempty)
    (hD : ∀ i x, closure (convexHull ℝ (F x ∩ G i x)) ⊆ D x)
    {W : ι → Set X} (hWo : ∀ i, IsOpen (W i)) (hWc : ⋃ i, W i = univ)
    (hWf : LocallyFinite W) (hWU : ∀ i x, x ∈ W i → (F x ∩ G i x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ D x := by
  classical
  let H (i : ι) (x : X) := F x ∩ G i x
  have hH (i : ι) : LowerHemicontinuous (H i) := hF.inter_hasOpenCGraph (hG i)
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ W hWo hWf hWc.ge
  let K (n : ι) (x : X) := closure (convexHull ℝ (H n x))
  have hK (n : ι) : LowerHemicontinuous (K n) := (hH n).convexHull.closure
  have hKF (n : ι) (x : X) : K n x ⊆ F x :=
    closure_minimal (convexHull_min inter_subset_left (hFconv x)) (hFcomp x).isClosed
  have localSelection (n : ι) : ∃ f : C(X, E), ∀ x ∈ tsupport (p n), f x ∈ F x ∩ D x := by
    let L (x : X) := if x ∈ tsupport (p n) then K n x else F x
    have hL : LowerHemicontinuous L :=
      lowerHemicontinuous_replaceOn_closed hF (A := tsupport (p n)) (isClosed_tsupport _)
        ((hK n).comp continuous_subtype_val) (fun x ↦ hKF n x)
    have hLn (x : X) : (L x).Nonempty := by
      by_cases hx : x ∈ tsupport (p n)
      · rw [show L x = K n x from ite_eq_left hx]
        exact (show (H n x).Nonempty from hWU n x (hp n hx)).mono
          ((subset_convexHull ℝ _).trans subset_closure)
      · rw [show L x = F x from ite_eq_right hx]
        exact hne x
    have hLv (x : X) : Convex ℝ (L x) := by
      by_cases hx : x ∈ tsupport (p n)
      · rw [show L x = K n x from ite_eq_left hx]
        exact (convex_convexHull _ _).closure
      · simpa only [L, ite_eq_right hx] using hFconv x
    have hLk (x : X) : IsCompact (L x) := by
      by_cases hx : x ∈ tsupport (p n)
      · rw [show L x = K n x from ite_eq_left hx]
        exact (hFcomp x).of_isClosed_subset isClosed_closure (hKF n x)
      · simpa only [L, ite_eq_right hx] using hFcomp x
    obtain ⟨f, hf⟩ := select L hL hLn hLv hLk
    refine ⟨f, fun x hx ↦ ?_⟩
    have hxK : f x ∈ K n x := by simpa only [L, ite_eq_left hx] using hf x
    exact ⟨hKF n x hxK, hD n x hxK⟩
  choose f hf using localSelection
  refine ⟨⟨fun x ↦ ∑ᶠ n, p n x • f n x,
    hp.continuous_finsum_smul hWo (fun n ↦ (f n).continuous.continuousOn)⟩, fun x ↦ ?_⟩
  exact p.finsum_smul_mem_convex (mem_univ x)
    (fun n hn ↦ hf n x (subset_closure hn)) ((hFconv x).inter (hDconv x))

/-- Suppose a countable family of open-graph constraints meets every original
fiber somewhere in the family. If each constrained fiber has closed convex
hull in the desired convex set, then there is a continuous selection in both
the original fibers and the desired sets. -/
theorem exists_selection_compact_of_countable_openConstraints
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F D : X → Set E} (hF : LowerHemicontinuous F)
    (hFconv : ∀ x, Convex ℝ (F x)) (hDconv : ∀ x, Convex ℝ (D x))
    (hFcomp : ∀ x, IsCompact (F x)) (G : ℕ → X → Set E)
    (hG : ∀ n, HasOpenCGraph (G n)) (hne : ∀ x, ∃ n, (F x ∩ G n x).Nonempty)
    (hD : ∀ n x, closure (convexHull ℝ (F x ∩ G n x)) ⊆ D x) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ D x := by
  let U (n : ℕ) : Set X := {x | (F x ∩ G n x).Nonempty}
  have hUo (n : ℕ) : IsOpen (U n) := by
    simpa only [U, inter_univ] using lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
      (hF.inter_hasOpenCGraph (hG n)) univ isOpen_univ
  have hUc : ⋃ n, U n = univ := iUnion_eq_univ_iff.mpr hne
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := CountablyParacompactSpace.precise_refinement U hUo hUc
  refine exists_selection_compact_of_refinable_openConstraints select hF hFconv hDconv hFcomp
    G hG (fun x ↦ ?_) hD hWo hWc hWf (fun n _ hx ↦ hWU n hx)
  obtain ⟨_, hn⟩ := hne x
  exact hn.mono inter_subset_left

/-- A compatible prescription extends if each prescribed point also meets
one constraint in the countable family. -/
theorem exists_selection_extend_compact_of_countable_openConstraints
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F D : X → Set E} (hF : LowerHemicontinuous F)
    (hFconv : ∀ x, Convex ℝ (F x)) (hDconv : ∀ x, Convex ℝ (D x))
    (hFcomp : ∀ x, IsCompact (F x)) (G : ℕ → X → Set E)
    (hG : ∀ n, HasOpenCGraph (G n)) (hne : ∀ x, ∃ n, (F x ∩ G n x).Nonempty)
    (hD : ∀ n x, closure (convexHull ℝ (F x ∩ G n x)) ⊆ D x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ x : A, g x ∈ F x ∧ ∃ n, g x ∈ G n x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ D x) ∧ f.restrict A = g := by
  let H := prescribeOn F A g
  have hHG (x : X) : ∃ n, (H x ∩ G n x).Nonempty := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      obtain ⟨n, hn⟩ := (hg ⟨x, hx⟩).2
      exact ⟨n, g ⟨x, hx⟩, mem_singleton _, hn⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact hne x
  have hHv (x : X) : Convex ℝ (H x) ∧ IsCompact (H x) := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨convex_singleton _, isCompact_singleton⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact ⟨hFconv x, hFcomp x⟩
  have hHF := prescribeOn_subset (fun a ↦ (hg a).1)
  obtain ⟨f, hf⟩ := exists_selection_compact_of_countable_openConstraints select
    (lowerHemicontinuous_prescribeOn hF hA g.continuous (fun a ↦ (hg a).1))
    (fun x ↦ (hHv x).1) hDconv (fun x ↦ (hHv x).2) G hG hHG
    (fun n x ↦ (closure_mono (convexHull_mono (inter_subset_inter_left _ (hHF x)))).trans (hD n x))
  refine ⟨f, fun x ↦ ⟨hHF x (hf x).1, (hf x).2⟩, ContinuousMap.ext fun a ↦ ?_⟩
  have ha : f a.val ∈ H a.val := (hf a.val).1
  rw [show H a.val = {g a} from prescribeOn_of_mem a.property] at ha
  exact mem_singleton_iff.mp ha

variable [FirstCountableTopology E]

/-- Countably paracompact normal domains with compact convex selection in
`E` also have compact convex selection subject to an open convex constraint. -/
theorem exists_selection_compact_inter_of_hasOpenCGraph
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFconv : ∀ x, Convex ℝ (F x)) (hGconv : ∀ x, Convex ℝ (G x))
    (hFcomp : ∀ x, IsCompact (F x)) (hne : ∀ x, (F x ∩ G x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ G x := by
  obtain ⟨V, hV, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  refine exists_selection_compact_of_countable_openConstraints select hF hFconv hGconv hFcomp
    (fun n ↦ graphMargin G (V n)) (fun _ ↦ hasOpenCGraph_graphMargin _ _)
    (fun x ↦ ?_) (fun n x ↦ closure_convexHull_graphMargin_subset (hGconv x) (hV.mem n))
  obtain ⟨y, hyF, hyG⟩ := hne x
  obtain ⟨n, hn⟩ := exists_mem_graphMargin hG hV hyG
  exact ⟨n, y, hyF, hn⟩

/-- A compatible continuous prescription on a closed set extends under
the same compact convex selection hypothesis. -/
theorem exists_selection_extend_compact_inter_of_hasOpenCGraph
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFconv : ∀ x, Convex ℝ (F x)) (hGconv : ∀ x, Convex ℝ (G x))
    (hFcomp : ∀ x, IsCompact (F x)) (hne : ∀ x, (F x ∩ G x).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x ∩ G x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∩ G x) ∧ f.restrict A = g := by
  obtain ⟨V, hV, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  refine exists_selection_extend_compact_of_countable_openConstraints select hF hFconv hGconv
    hFcomp (fun n ↦ graphMargin G (V n)) (fun _ ↦ hasOpenCGraph_graphMargin _ _)
    (fun x ↦ ?_) (fun n x ↦ closure_convexHull_graphMargin_subset (hGconv x) (hV.mem n))
    hA (fun x ↦ ⟨(hg x).1, exists_mem_graphMargin hG hV (hg x).2⟩)
  obtain ⟨y, hyF, hyG⟩ := hne x
  obtain ⟨n, hn⟩ := exists_mem_graphMargin hG hV hyG
  exact ⟨n, y, hyF, hn⟩

end Selection

section RealTest

variable {X : Type u} [TopologicalSpace X]

/-- Continuous selection from convex open-graph constraints on the fixed
unit interval suffices to test normality and countable paracompactness. -/
theorem countablyParacompactNormal_iff_hasOpenGraphSelections_unitInterval :
    (NormalSpace X ∧ CountablyParacompactSpace X) ↔
      ∀ G : X → Set ℝ, HasOpenCGraph G → (∀ x, Convex ℝ (G x)) →
        (∀ x, (Icc (0 : ℝ) 1 ∩ G x).Nonempty) →
          ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (0 : ℝ) 1 ∩ G x := by
  constructor
  · rintro ⟨hN, hC⟩ G hGo hGv hne
    let : NormalSpace X := hN
    let : CountablyParacompactSpace X := hC
    exact exists_selection_compact_inter_of_hasOpenCGraph
      (fun _ hH hHn hHv hHk ↦
        exists_selection_of_separableSpace hH hHn hHv (fun x ↦ Or.inl (hHk x)))
      LowerHemicontinuous.const hGo (fun _ ↦ convex_Icc _ _) hGv (fun _ ↦ isCompact_Icc) hne
  · intro select
    classical
    constructor
    · constructor
      intro A B hA hB hAB
      let G (x : X) : Set ℝ :=
        {t | (x ∈ A → t < (1 : ℝ) / 3) ∧ (x ∈ B → (2 : ℝ) / 3 < t)}
      have hGo : HasOpenCGraph G := by
        have hGraph : {p : X × ℝ | p.2 ∈ G p.1} =
            ((Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Iio ((1 : ℝ) / 3))) ∩
            ((Prod.fst ⁻¹' Bᶜ) ∪ (Prod.snd ⁻¹' Ioi ((2 : ℝ) / 3))) := by
          ext p
          simp only [G, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage, mem_compl_iff,
            mem_Iio, mem_Ioi, imp_iff_not_or]
        change IsOpen {p : X × ℝ | p.2 ∈ G p.1}
        rw [hGraph]
        exact ((hA.isOpen_compl.preimage continuous_fst).union
          (isOpen_Iio.preimage continuous_snd)).inter
          ((hB.isOpen_compl.preimage continuous_fst).union (isOpen_Ioi.preimage continuous_snd))
      have hGv (x : X) : Convex ℝ (G x) := by
        refine (show G x = {t | x ∈ A → t < (1 : ℝ) / 3} ∩
          {t | x ∈ B → (2 : ℝ) / 3 < t} from rfl) ▸ Convex.inter ?_ ?_
        · by_cases hx : x ∈ A
          · rw [show {t : ℝ | x ∈ A → t < 1 / 3} = Iio (1 / 3) by
              ext t
              simp only [mem_ofPred_eq, hx, true_implies, mem_Iio]]
            exact convex_Iio _
          · simp [hx, convex_univ]
        · by_cases hx : x ∈ B
          · rw [show {t : ℝ | x ∈ B → (2 : ℝ) / 3 < t} = Ioi (2 / 3) by
              ext t
              simp only [mem_ofPred_eq, hx, true_implies, mem_Ioi]]
            exact convex_Ioi _
          · simp [hx, convex_univ]
      have hne (x : X) : (Icc (0 : ℝ) 1 ∩ G x).Nonempty := by
        by_cases hx : x ∈ B
        · have hxA : x ∉ A := fun hxA ↦ disjoint_left.mp hAB hxA hx
          exact ⟨1, right_mem_Icc.mpr zero_le_one, by norm_num [G, hxA]⟩
        · exact ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num [G, hx]⟩
      obtain ⟨f, hf⟩ := select G hGo hGv hne
      refine ⟨f ⁻¹' Iio (1 / 2), f ⁻¹' Ioi (1 / 2), isOpen_Iio.preimage f.continuous,
        isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
      · intro x hx
        exact ((hf x).2.1 hx).trans (by norm_num)
      · intro x hx
        exact (show (1 : ℝ) / 2 < 2 / 3 by norm_num).trans ((hf x).2.2 hx)
      · exact disjoint_left.mpr fun x hx hy ↦
          (lt_asymm (show f x < 1 / 2 from hx)) hy
    · rw [countablyParacompactSpace_iff_monotone_open_cover]
      intro W hWo hWm hWc
      let r (n : ℕ) : ℝ := 1 / (n + 1)
      have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
      have hrm : Antitone r := by
        intro n m hnm
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      let G (x : X) : Set ℝ := ⋃ n : ℕ, ⋃ _ : x ∈ W n, Ioo 0 (r n)
      have hGo : HasOpenCGraph G := by
        change IsOpen {p : X × ℝ | p.2 ∈ G p.1}
        rw [show {p : X × ℝ | p.2 ∈ G p.1} = ⋃ n, W n ×ˢ Ioo 0 (r n) by
          ext p
          simp only [G, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]]
        exact isOpen_iUnion fun n ↦ (hWo n).prod isOpen_Ioo
      have hGv (x : X) : Convex ℝ (G x) := by
        intro y hy z hz a b ha hb hab
        obtain ⟨n, hx, hny⟩ := mem_iUnion₂.mp hy
        obtain ⟨m, hx', hmz⟩ := mem_iUnion₂.mp hz
        rcases le_total n m with hnm | hmn
        · exact mem_iUnion₂.mpr ⟨n, hx, convex_Ioo _ _ hny
            ⟨hmz.1, hmz.2.trans_le (hrm hnm)⟩ ha hb hab⟩
        · exact mem_iUnion₂.mpr ⟨m, hx', convex_Ioo _ _
            ⟨hny.1, hny.2.trans_le (hrm hmn)⟩ hmz ha hb hab⟩
      have hne (x : X) : (Icc (0 : ℝ) 1 ∩ G x).Nonempty := by
        obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hWc x
        have hmid : r n / 2 ∈ Ioo 0 (r n) := ⟨half_pos (hr n), half_lt_self (hr n)⟩
        have hle : r n ≤ 1 := (hrm (Nat.zero_le n)).trans (by norm_num [r])
        exact ⟨r n / 2, ⟨hmid.1.le, hmid.2.le.trans hle⟩, mem_iUnion₂.mpr ⟨n, hn, hmid⟩⟩
      obtain ⟨f, hf⟩ := select G hGo hGv hne
      let K (n : ℕ) := f ⁻¹' Ici (r n)
      refine ⟨K, fun _ ↦ isClosed_Ici.preimage f.continuous, ?_, iUnion_eq_univ_iff.mpr ?_⟩
      · intro n x hx
        obtain ⟨m, hxm, hm⟩ := mem_iUnion₂.mp (hf x).2
        have hmn : m ≤ n := le_of_not_ge fun hnm ↦
          (not_lt_of_ge (hx.trans' (hrm hnm))) hm.2
        exact hWm hmn hxm
      · intro x
        obtain ⟨m, _, hm⟩ := mem_iUnion₂.mp (hf x).2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm.1
        refine ⟨n, interior_maximal ?_ (isOpen_Ioi.preimage f.continuous) hn⟩
        exact fun _ hy ↦ le_of_lt hy

end RealTest

section BanachTargets

variable {X : Type u} [TopologicalSpace X]

/-- Selection for compact convex fibers with convex open-graph constraints
in an arbitrary Banach target. -/
@[expose] def HasCompactConvexSelectionsWithOpenConstraints (X : Type u)
    [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F G : X → Set E), LowerHemicontinuous F → HasOpenCGraph G →
      (∀ x, Convex ℝ (F x)) → (∀ x, Convex ℝ (G x)) →
        (∀ x, IsCompact (F x)) → (∀ x, (F x ∩ G x).Nonempty) →
          ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ G x

/-- Selection for compact convex fibers with convex open-graph constraints
in a separable Banach target. -/
@[expose] def HasSeparableCompactConvexSelectionsWithOpenConstraints (X : Type u)
    [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (F G : X → Set E), LowerHemicontinuous F → HasOpenCGraph G →
      (∀ x, Convex ℝ (F x)) → (∀ x, Convex ℝ (G x)) →
        (∀ x, IsCompact (F x)) → (∀ x, (F x ∩ G x).Nonempty) →
          ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ G x

/-- For separable Banach targets the additional condition imposed by open
constraints is countable paracompactness. -/
theorem countablyParacompactNormal_iff_hasSeparableCompactConvexSelectionsWithOpenConstraints :
    (NormalSpace X ∧ CountablyParacompactSpace X) ↔
      HasSeparableCompactConvexSelectionsWithOpenConstraints.{u, v} X := by
  constructor
  · rintro ⟨hN, hC⟩ E _ _ _ _ F G hF hG hFv hGv hFk hne
    let : NormalSpace X := hN
    let : CountablyParacompactSpace X := hC
    exact exists_selection_compact_inter_of_hasOpenCGraph
      (fun _ hH hHn hHv hHk ↦
        exists_selection_of_separableSpace hH hHn hHv (fun x ↦ Or.inl (hHk x)))
      hF hG hFv hGv hFk hne
  · intro select
    apply countablyParacompactNormal_iff_hasOpenGraphSelections_unitInterval.mpr
    intro G hG hGv hne
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let D : Set (ULift.{v} ℝ) := e ⁻¹' Icc 0 1
    have hDk : IsCompact D := by
      have hD : e.symm '' Icc 0 1 = D := by
        ext t
        constructor
        · rintro ⟨z, hz, rfl⟩
          simpa [D] using hz
        · intro ht
          exact ⟨e t, ht, e.symm_apply_apply t⟩
      rw [← hD]
      exact isCompact_Icc.image e.symm.continuous
    have hopen : HasOpenCGraph (fun x ↦ e ⁻¹' G x) :=
      hG.preimage (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    obtain ⟨f, hf⟩ := select (ULift.{v} ℝ) (fun _ ↦ D) (fun x ↦ e ⁻¹' G x)
      LowerHemicontinuous.const hopen
      (fun _ ↦ (convex_Icc 0 1).linear_preimage e.toLinearMap)
      (fun x ↦ (hGv x).linear_preimage e.toLinearMap) (fun _ ↦ hDk)
      (fun x ↦ by
        obtain ⟨t, ht⟩ := hne x
        exact ⟨e.symm t, by simpa [D] using ht⟩)
    exact ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ hf x⟩

/-- Selection under open convex constraints in arbitrary Banach targets
characterizes normality, countable paracompactness, and locally finite
refinability of point-finite covers. -/
theorem countablyParacompactNormal_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelectionsWithOpenConstraints :
    (NormalSpace X ∧ CountablyParacompactSpace X ∧
      HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} X) ↔
        HasCompactConvexSelectionsWithOpenConstraints.{u, u} X := by
  constructor
  · rintro ⟨hN, hC, hR⟩ E _ _ _ F G hF hG hFv hGv hFk hne
    let : NormalSpace X := hN
    let : CountablyParacompactSpace X := hC
    exact exists_selection_compact_inter_of_hasOpenCGraph
      (fun _ hH hHn hHv hHk ↦ exists_selection_of_pointFiniteCoverRefinements hR hH hHn hHv hHk)
      hF hG hFv hGv hFk hne
  · intro select
    have hSep : HasSeparableCompactConvexSelectionsWithOpenConstraints.{u, u} X :=
      fun E _ _ _ _ F G ↦ select E F G
    obtain ⟨hN, hC⟩ :=
      countablyParacompactNormal_iff_hasSeparableCompactConvexSelectionsWithOpenConstraints.mpr hSep
    have hCompact : HasCompactConvexSelections.{u, u} X := by
      intro E _ _ _ F hF hne hFv hFk
      obtain ⟨f, hf⟩ := select E F (fun _ ↦ univ) hF (HasOpenCGraph.const isOpen_univ)
        hFv (fun _ ↦ convex_univ) hFk (fun x ↦ by simpa only [inter_univ] using hne x)
      exact ⟨f, fun x ↦ (hf x).1⟩
    exact ⟨hN, hC,
      (normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mpr hCompact).2⟩

end BanachTargets

section NonconvexConstraints

variable {X : Type u} {E : Type v} [TopologicalSpace X] [NormedAddCommGroup E]

/-- The base points with a neighborhood on which the fixed closed ball
lies in every constraint fiber. -/
private def closedBallConstraintDomain (G : X → Set E) (y : E) (r : ℝ) : Set X :=
  ⋃ U : {U : Set X // IsOpen U ∧ ∀ x ∈ U, Metric.closedBall y r ⊆ G x}, U.val

private theorem isOpen_closedBallConstraintDomain (G : X → Set E) (y : E) (r : ℝ) :
    IsOpen (closedBallConstraintDomain G y r) :=
  isOpen_iUnion fun U ↦ U.property.1

private theorem closedBall_subset_of_mem_closedBallConstraintDomain {G : X → Set E}
    {x : X} {y : E} {r : ℝ} (hx : x ∈ closedBallConstraintDomain G y r) :
    Metric.closedBall y r ⊆ G x := by
  obtain ⟨U, hxU⟩ := mem_iUnion.mp hx
  exact U.property.2 x hxU

variable [NormedSpace ℝ E] [NormalSpace X]

/-- A locally finite refinement of the hitting cover of small target
neighborhoods suffices for a selection in the ordinary convex hull of
the open-graph intersections. -/
private theorem exists_selection_compact_convexHull_inter_of_refinable_layers
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {ι : Type*} (b : ι → E) (hb : DenseRange b)
    (refineLayers : ∀ U : ℕ × ι → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      (∀ n x, {i | x ∈ U (n, i)}.Finite) → ∃ W : ℕ × ι → Set X,
        (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ ∧ LocallyFinite W ∧ ∀ i, W i ⊆ U i)
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ convexHull ℝ (F x ∩ G x) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have targetRefinement (n : ℕ) :
      ∃ V : ι → Set E, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧ LocallyFinite V ∧
        ∀ i, V i ⊆ Metric.ball (b i) (r n) := by
    apply precise_refinement _ (fun _ ↦ Metric.isOpen_ball)
    apply iUnion_eq_univ_iff.mpr
    intro y
    exact Metric.denseRange_iff.mp hb y (r n) (hr n)
  choose V hVo hVc hVf hVb using targetRefinement
  let P (i : ℕ × ι) := closedBallConstraintDomain G (b i.2) (r i.1)
  let H (i : ℕ × ι) (x : X) : Set E := {y | x ∈ P i ∧ y ∈ V i.1 i.2}
  have hH (i : ℕ × ι) : HasOpenCGraph (H i) :=
    (isOpen_closedBallConstraintDomain _ _ _).prod (hVo i.1 i.2)
  let U (i : ℕ × ι) : Set X := {x | (F x ∩ H i x).Nonempty}
  have hUo (i : ℕ × ι) : IsOpen (U i) := by
    simpa only [U, inter_univ] using lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
      (hF.inter_hasOpenCGraph (hH i)) univ isOpen_univ
  have hUc : ⋃ i, U i = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
    obtain ⟨y, hyF, hyG⟩ := hne x
    obtain ⟨O, B, hOo, hBo, hxO, hyB, hOB⟩ := isOpen_prod_iff.mp hG x y hyG
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.mp hBo y hyB
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp (hVc n) y
    have hball : ∀ z ∈ O, Metric.closedBall (b i) (r n) ⊆ G z := by
      intro z hz w hw
      refine hOB (a := (z, w)) (mk_mem_prod hz (hεB (Metric.mem_ball.mpr ?_)))
      have hw' := Metric.mem_closedBall.mp hw
      have hy' := Metric.mem_ball.mp (hVb n i hi)
      calc
        dist w y ≤ dist w (b i) + dist y (b i) := by rw [dist_comm y]; exact dist_triangle _ _ _
        _ < ε := by change r n < ε / 2 at hn; linarith
    exact ⟨(n, i), y, hyF, mem_iUnion_of_mem ⟨O, hOo, hball⟩ hxO, hi⟩
  have hUf (n : ℕ) (x : X) : {i | x ∈ U (n, i)}.Finite := by
    apply ((hVf n).finite_nonempty_inter_compact (hFk x)).subset
    rintro i ⟨y, hyF, _, hyV⟩
    exact ⟨y, hyV, hyF⟩
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := refineLayers U hUo hUc hUf
  have hD (i : ℕ × ι) (x : X) :
      closure (convexHull ℝ (F x ∩ H i x)) ⊆ convexHull ℝ (F x ∩ G x) := by
    by_cases hx : x ∈ P i
    · have hsub : F x ∩ H i x ⊆ F x ∩ Metric.closedBall (b i.2) (r i.1) :=
        fun y hy ↦ ⟨hy.1, Metric.ball_subset_closedBall (hVb i.1 i.2 hy.2.2)⟩
      have hK : closure (convexHull ℝ (F x ∩ H i x)) ⊆ F x ∩ Metric.closedBall (b i.2) (r i.1) :=
        closure_minimal (convexHull_min hsub ((hFv x).inter (convex_closedBall _ _)))
          ((hFk x).isClosed.inter Metric.isClosed_closedBall)
      exact hK.trans fun y hy ↦ subset_convexHull ℝ _
        ⟨hy.1, closedBall_subset_of_mem_closedBallConstraintDomain hx hy.2⟩
    · have h_empty : F x ∩ H i x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hx hy.2.1
      simp [h_empty]
  obtain ⟨f, hf⟩ := exists_selection_compact_of_refinable_openConstraints select hF hFv
    (fun x ↦ convex_convexHull ℝ (F x ∩ G x)) hFk H hH
    (fun x ↦ (hne x).mono inter_subset_left) hD hWo hWc hWf (fun i _ hx ↦ hWU i hx)
  exact ⟨f, fun x ↦ (hf x).2⟩

variable [CountablyParacompactSpace X] [CompleteSpace E]

omit [NormalSpace X] in
/-- A countable family of point-finite open layers can be refined by one
locally finite family when the base admits both kinds of refinements. -/
private theorem exists_locallyFinite_refinement_of_pointFinite_layers {ι : Type v}
    (hR : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (U : ℕ × ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ)
    (hUf : ∀ n x, {i | x ∈ U (n, i)}.Finite) :
    ∃ W : ℕ × ι → Set X, (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ ∧
      LocallyFinite W ∧ ∀ i, W i ⊆ U i := by
  let B (n : ℕ) := ⋃ i, U (n, i)
  have hBo (n : ℕ) : IsOpen (B n) := isOpen_iUnion fun i ↦ hUo (n, i)
  have hBc : ⋃ n, B n = univ := by simpa only [B, iUnion_prod'] using hUc
  obtain ⟨V, hVo, hVc, hVf, hVB⟩ := CountablyParacompactSpace.precise_refinement B hBo hBc
  let L (i : ℕ × ι) := V i.1 ∩ U i
  have hLo (i : ℕ × ι) : IsOpen (L i) := (hVo i.1).inter (hUo i)
  have hLc : ⋃ i, L i = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hVc x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVB n hn)
    exact ⟨(n, i), hn, hi⟩
  have hLf (x : X) : {i | x ∈ L i}.Finite := by
    have hfin : {n | x ∈ V n}.Finite := hVf.point_finite x
    have hsub : {i | x ∈ L i} ⊆ ⋃ n ∈ {n | x ∈ V n}, (fun i ↦ (n, i)) '' {i | x ∈ U (n, i)} := by
      rintro ⟨n, i⟩ ⟨hn, hi⟩
      exact mem_iUnion₂.mpr ⟨n, hn, i, hi, rfl⟩
    exact (hfin.biUnion fun n _ ↦ (hUf n x).image _).subset hsub
  obtain ⟨W, hWo, hWc, hWf, hWL⟩ := hR _ L hLo hLc hLf
  exact ⟨W, hWo, hWc, hWf, fun i ↦ (hWL i).trans inter_subset_right⟩

/-- A nonconvex open-graph constraint still gives continuous selections in
the ordinary convex hulls of the intersections on a normal countably
paracompact domain with locally finite refinements of point-finite covers. -/
theorem exists_selection_compact_convexHull_inter_of_hasOpenCGraph_of_pointFiniteCoverRefinements
    (hR : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ convexHull ℝ (F x ∩ G x) :=
  exists_selection_compact_convexHull_inter_of_refinable_layers
    (fun _ hH hHn hHv hHk ↦ exists_selection_of_pointFiniteCoverRefinements hR hH hHn hHv hHk)
    id denseRange_id (exists_locallyFinite_refinement_of_pointFinite_layers hR) hF hG hFv hFk hne

/-- For a separable Banach target the countable family of target
neighborhoods suffices on every normal countably paracompact domain. -/
theorem exists_selection_compact_convexHull_inter_of_hasOpenCGraph_of_separableSpace
    [SeparableSpace E] {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ convexHull ℝ (F x ∩ G x) := by
  obtain ⟨b, hb⟩ := exists_dense_seq E
  exact exists_selection_compact_convexHull_inter_of_refinable_layers
    (fun _ hH hHn hHv hHk ↦
      exists_selection_of_separableSpace hH hHn hHv (fun x ↦ Or.inl (hHk x)))
    b hb (fun U hUo hUc _ ↦ CountablyParacompactSpace.precise_refinement U hUo hUc)
    hF hG hFv hFk hne

omit [NormalSpace X] [CountablyParacompactSpace X] [CompleteSpace E] in
private theorem exists_selection_extend_compact_convexHull_inter
    {G : X → Set E}
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, Convex ℝ (H x)) →
      (∀ x, IsCompact (H x)) → (∀ x, (H x ∩ G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ convexHull ℝ (H x ∩ G x))
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∩ G a) :
    ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x ∩ G x)) ∧ f.restrict A = g := by
  let H := prescribeOn F A g
  have hHne (x : X) : (H x ∩ G x).Nonempty := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨g ⟨x, hx⟩, mem_singleton _, (hg ⟨x, hx⟩).2⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact hne x
  have hHvk (x : X) : Convex ℝ (H x) ∧ IsCompact (H x) := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨convex_singleton _, isCompact_singleton⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact ⟨hFv x, hFk x⟩
  obtain ⟨f, hf⟩ := select H
    (lowerHemicontinuous_prescribeOn hF hA g.continuous (fun a ↦ (hg a).1))
    (fun x ↦ (hHvk x).1) (fun x ↦ (hHvk x).2) hHne
  refine ⟨f, fun x ↦ convexHull_mono (inter_subset_inter_left _ (prescribeOn_subset
    (fun a ↦ (hg a).1) x)) (hf x), ContinuousMap.ext fun a ↦ ?_⟩
  apply mem_singleton_iff.mp
  apply convexHull_min _ (convex_singleton (g a)) (hf a.val)
  rw [show H a.val = {g a} from prescribeOn_of_mem a.property]
  exact inter_subset_left

/-- A continuous prescription in the intersections on a closed subset
extends to an ordinary convex hull selection in the arbitrary-target case. -/
theorem exists_selection_extend_compact_convexHull_inter_of_hasOpenCGraph_of_pointFiniteCoverRefinements
    (hR : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∩ G a) :
    ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x ∩ G x)) ∧ f.restrict A = g :=
  exists_selection_extend_compact_convexHull_inter
    (fun _ hH hHv hHk hHG ↦
      exists_selection_compact_convexHull_inter_of_hasOpenCGraph_of_pointFiniteCoverRefinements
        hR hH hG hHv hHk hHG) hF hFv hFk hne hA hg

/-- A continuous prescription in the intersections on a closed subset
extends to an ordinary convex hull selection for separable Banach targets. -/
theorem exists_selection_extend_compact_convexHull_inter_of_hasOpenCGraph_of_separableSpace
    [SeparableSpace E] {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : HasOpenCGraph G)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    (hne : ∀ x, (F x ∩ G x).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a ∩ G a) :
    ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x ∩ G x)) ∧ f.restrict A = g :=
  exists_selection_extend_compact_convexHull_inter
    (fun _ hH hHv hHk hHG ↦
      exists_selection_compact_convexHull_inter_of_hasOpenCGraph_of_separableSpace
        hH hG hHv hHk hHG) hF hFv hFk hne hA hg

end NonconvexConstraints

section StrictInequalities

variable {X E K : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace K] [CompactSpace K]

/-- On a compact index space, strict feasibility of continuous costs at
a fixed point gives a common positive slack. -/
private theorem exists_reciprocal_slack_of_forall_lt {c : K → ℝ} (hc : Continuous c)
    {b : ℝ} (hlt : ∀ i, c i < b) :
    ∃ n : ℕ, ∀ i, c i < b - 1 / (n + 1) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨0, fun i ↦ (hK.false i).elim⟩
  · obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hlt i))
    exact ⟨n, fun j ↦ (hi (mem_univ j)).trans_lt (by linarith)⟩

/-- In compact convex fibers a continuous selection can satisfy a compact
family of strict convex inequalities, with a strictly feasible prescription
on an arbitrary closed set. Convexity of each cost is required on each
original fiber. The common budget is lower semicontinuous. -/
theorem exists_selection_extend_compact_of_strict_convex_inequalities
    (select : ∀ H : X → Set E, LowerHemicontinuous H → (∀ x, (H x).Nonempty) →
      (∀ x, Convex ℝ (H x)) → (∀ x, IsCompact (H x)) → ∃ f : C(X, E), ∀ x, f x ∈ H x)
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hFv : ∀ x, Convex ℝ (F x)) (hFk : ∀ x, IsCompact (F x))
    {cost : K × (X × E) → ℝ} (hc : Continuous cost)
    (hcv : ∀ i x, ConvexOn ℝ (F x) (fun y ↦ cost (i, (x, y))))
    {b : X → ℝ} (hb : LowerSemicontinuous b)
    (hstrict : ∀ x, ∃ y ∈ F x, ∀ i, cost (i, (x, y)) < b x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ F a ∧ ∀ i, cost (i, (a.val, g a)) < b a) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x ∧ ∀ i, cost (i, (x, f x)) < b x) ∧ f.restrict A = g := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let G (n : ℕ) (x : X) : Set E := {y | ∀ i, cost (i, (x, y)) < b x - r n}
  let D (x : X) : Set E := {y ∈ F x | ∀ i, cost (i, (x, y)) < b x}
  have hGo (n : ℕ) : HasOpenCGraph (G n) :=
    hasOpenCGraph_forall_lt_of_compactSpace hc
      (show LowerSemicontinuous (fun x ↦ b x - r n) from hb.add continuous_const.lowerSemicontinuous)
  have hDv (x : X) : Convex ℝ (D x) := by
    intro y hy z hz a d ha hd had
    exact ⟨hFv x hy.1 hz.1 ha hd had, fun i ↦
      ((hcv i x).convex_lt _ ⟨hy.1, hy.2 i⟩ ⟨hz.1, hz.2 i⟩ ha hd had).2⟩
  have margin (x : X) (y : E) (hy : ∀ i, cost (i, (x, y)) < b x) : ∃ n, y ∈ G n x :=
    exists_reciprocal_slack_of_forall_lt (hc.comp (continuous_id.prodMk continuous_const)) hy
  have hne (x : X) : ∃ n, (F x ∩ G n x).Nonempty := by
    obtain ⟨y, hyF, hyb⟩ := hstrict x
    obtain ⟨n, hn⟩ := margin x y hyb
    exact ⟨n, y, hyF, hn⟩
  have hD (n : ℕ) (x : X) : closure (convexHull ℝ (F x ∩ G n x)) ⊆ D x := by
    let Q : Set E := {y ∈ F x | ∀ i, cost (i, (x, y)) ≤ b x - r n}
    have hQc : IsClosed Q := by
      rw [show Q = F x ∩ ⋂ i : K, {y | cost (i, (x, y)) ≤ b x - r n} by ext y; simp [Q]]
      exact (hFk x).isClosed.inter (isClosed_iInter fun i ↦ isClosed_le
        (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) continuous_const)
    have hQv : Convex ℝ Q := by
      intro y hy z hz a d ha hd had
      exact ⟨hFv x hy.1 hz.1 ha hd had, fun i ↦
        ((hcv i x).convex_le _ ⟨hy.1, hy.2 i⟩ ⟨hz.1, hz.2 i⟩ ha hd had).2⟩
    have hsub : F x ∩ G n x ⊆ Q := fun y hy ↦ ⟨hy.1, fun i ↦ (hy.2 i).le⟩
    exact (closure_minimal (convexHull_min hsub hQv) hQc).trans fun y hy ↦
      ⟨hy.1, fun i ↦ (hy.2 i).trans_lt (sub_lt_self _ (hr n))⟩
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_compact_of_countable_openConstraints
    select hF hFv hDv hFk G hGo hne hD hA (fun a ↦ ⟨(hg a).1, margin a (g a) (hg a).2⟩)
  exact ⟨f, fun x ↦ (hf x).2, hfg⟩

end StrictInequalities

end UWCommons.MichaelSelections
