module

public import UWCommons.MichaelSelections.OpenConvexSelections

import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import PaperLib.Analysis.LocallyConvex.Completion

/-!
# Selection in ordinary convex hulls

Footnote 7 of Ernest Michael, *Continuous Selections. I*, Annals of Mathematics
**63** (1956), 361–382, <https://doi.org/10.2307/1969615>, gives continuous
selection in the pointwise closed convex hulls of nonempty lower hemicontinuous
fibers. The full theorem for ordinary hulls is as follows.

For a T₁ space, every lower hemicontinuous correspondence with nonempty convex
values into any real Banach space has a continuous selection if and only if the
space is paracompact Hausdorff and is a countable union of closed discrete
subsets. Equivalently, one can select in each ordinary convex hull for every
nonempty lower hemicontinuous correspondence to a real Banach space. In the
forward construction the fibers can be in any first-countable Hausdorff locally
convex real space. A continuous selection specified on any closed subset can
be extended to the whole space.

At step `n`, choose actual values on the first `n` discrete layers, holding the
earlier values fixed. Extend this prescription in the closures of small convex
truncations of the fibers by Theorem 3.2″ and Example 1.3*. The resulting maps
converge uniformly, and the sequence at each point is eventually constant at
a member of the original fiber.

Michael restates the closed-hull result and its equivalence with the closed
convex selection theorem in *Paraconvex Sets*, Math. Scand. **7** (1959),
374, Theorem B′, <https://doi.org/10.7146/math.scand.a-10583>.
-/

public section

open Set Filter Topology TopologicalSpace Uniformity
open scoped lp

namespace UWCommons.MichaelSelections

universe u v

section Stabilization

variable {X : Type u} {E : Type v} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E]
  [UniformSpace E] [T2Space E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [FirstCountableTopology E]

private theorem exists_convex_selection_of_closedDiscrete_cover_aux
    {K : ℕ → Set X} (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n))
    (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (extend : ∀ (G : X → Set E), LowerHemicontinuous G →
      (∀ x, (G x).Nonempty) → (∀ x, IsClosed (G x)) → (∀ x, Convex ℝ (G x)) →
      (∀ x, G x ⊆ closure (F x)) →
      ∀ {D : Set X}, IsClosed D → ∀ g : C(D, E), (∀ x : D, g x ∈ G x) →
        ∃ f : C(X, E), (∀ x, f x ∈ G x) ∧ f.restrict D = g)
    : ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  classical
  obtain ⟨s, hs, _⟩ := extend (fun x ↦ closure (F x)) hF.closure
    (fun x ↦ (hne x).closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hconv x).closure)
    (fun _ ↦ Subset.rfl) isClosed_empty (ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
  let : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetricSpace E := UniformSpace.metricSpace E
  obtain ⟨V, hV, hVbasic⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  let D (n : ℕ) : Set X := ⋃ j < n, K j
  have hD (n : ℕ) : IsClosed (D n) ∧ IsDiscrete (D n) :=
    ⟨(finite_lt_nat n).isClosed_biUnion (fun j _ ↦ (hK j).1),
      IsDiscrete.biUnion (finite_lt_nat n) (fun j _ ↦ (hK j).2)
        (fun j _ ↦ (hK j).1)⟩
  have hDD (n : ℕ) : D n ⊆ D (n + 1) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
  let P (n : ℕ) (u : C(X, E)) :=
    (∀ x, u x ∈ closure (F x)) ∧ ∀ x ∈ D n, u x ∈ F x
  have step (n : ℕ) (u : C(X, E)) (hu : P n u) :
      ∃ v : C(X, E), P (n + 1) v ∧
        (∀ x ∈ D n, v x = u x) ∧ ∀ x, dist (u x) (v x) ≤ (1 / 2 : ℝ) ^ n := by
    let r := (1 / 2 : ℝ) ^ n
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨j, -, hj⟩ := hV.toHasBasis.uniformity_of_nhds_zero.mem_iff.mp
      (Metric.dist_mem_uniformity hr)
    let T (x : X) := F x ∩ {y | y - u x ∈ V j}
    have hT : LowerHemicontinuous T := hF.inter_hasOpenCGraph
      ((hVbasic j).1.preimage (continuous_snd.sub (u.continuous.comp continuous_fst)))
    have hwindow (x : X) : IsOpen {y | y - u x ∈ V j} :=
      (hVbasic j).1.preimage (continuous_id.sub continuous_const)
    have hzero : (0 : E) ∈ V j := mem_of_mem_nhds (hV.mem j)
    have hTne (x : X) : (T x).Nonempty := by
      change (F x ∩ {y | y - u x ∈ V j}).Nonempty
      rw [inter_comm]
      exact (mem_closure_iff.mp (hu.1 x)) _ (hwindow x) (by simpa using hzero)
    have hTc (x : X) : Convex ℝ (T x) := by
      let A : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E (u x)
      exact (hconv x).inter ((hVbasic j).2.1.2.affine_preimage A)
    have hTdist (x : X) : T x ⊆ Metric.closedBall (u x) r := by
      intro y hy
      have hd : dist (u x) y < r := hj (show (u x, y) ∈ {p | p.2 - p.1 ∈ V j} from hy.2)
      exact Metric.mem_closedBall.mpr (dist_comm (u x) y ▸ hd.le)
    let : DiscreteTopology (D (n + 1)) := (hD (n + 1)).2.to_subtype
    let g : C(D (n + 1), E) :=
      ⟨fun x ↦ if x.val ∈ D n then u x else (hTne x).choose, continuous_of_discreteTopology⟩
    have hg (x : D (n + 1)) : g x ∈ T x := by
      by_cases hx : x.val ∈ D n
      · simpa only [g, ContinuousMap.coe_mk, ite_eq_left hx] using
          (show u x ∈ T x from ⟨hu.2 x hx, by simpa using hzero⟩)
      · simpa only [g, ContinuousMap.coe_mk, ite_eq_right hx] using (hTne x).choose_spec
    obtain ⟨v, hv, hvg⟩ := extend (fun x ↦ closure (T x)) hT.closure
      (fun x ↦ (hTne x).closure) (fun _ ↦ isClosed_closure) (fun x ↦ (hTc x).closure)
      (fun _ ↦ closure_mono inter_subset_left) (hD (n + 1)).1 g (fun x ↦ subset_closure (hg x))
    have heq (x : X) (hx : x ∈ D (n + 1)) : v x = g ⟨x, hx⟩ :=
      DFunLike.congr_fun hvg ⟨x, hx⟩
    refine ⟨v, ⟨fun x ↦ closure_mono inter_subset_left (hv x), fun x hx ↦
      heq x hx ▸ (hg ⟨x, hx⟩).1⟩, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · simpa only [g, ContinuousMap.coe_mk, ite_eq_left hx] using heq x (hDD n hx)
    · rw [dist_comm]
      exact Metric.mem_closedBall.mp ((closure_minimal (hTdist x) Metric.isClosed_closedBall) (hv x))
  choose next hnext using step
  let u : (n : ℕ) → {u : C(X, E) // P n u} := fun n ↦
    Nat.rec ⟨s, hs, fun x hx ↦ by simp [D] at hx⟩
      (fun j u ↦ ⟨next j u.val u.property, (hnext j u.val u.property).1⟩) n
  have hfixed (x : X) {n : ℕ} (hx : x ∈ D n) :
      ∀ m ≥ n, x ∈ D m ∧ (u m).val x = (u n).val x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hx, rfl⟩
    | succ m _ ih =>
      exact ⟨hDD m ih.1, ((hnext m (u m).val (u m).property).2.1 x ih.1).trans ih.2⟩
  have htotal (x : X) : ∃ n, x ∈ D n := by
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover x
    exact ⟨j + 1, mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j, hj⟩⟩
  choose m hm using htotal
  let f (x : X) := (u (m x)).val x
  have hpoint (x : X) : Tendsto (fun n ↦ (u n).val x) atTop (𝓝 (f x)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (m x)).mono fun n hn ↦
      (hfixed x (hm x) n hn).2.symm)
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hdist (x : X) (n : ℕ) :
      dist ((u n).val x) ((u (n + 1)).val x) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    simpa only [one_mul] using (hnext n (u n).val (u n).property).2.2 x
  have hbound (n : ℕ) (x : X) :
      dist ((u n).val x) (f x) ≤ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) :=
    dist_le_of_le_geometric_of_tendsto _ _ hhalf (hdist x) (hpoint x) n
  have hlim : Tendsto (fun n : ℕ ↦ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa only [one_mul, zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf).div_const
        (1 - 1 / 2)
  have hunif : TendstoUniformly (fun n x ↦ (u n).val x) f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn x
    rw [dist_comm]
    exact (hbound n x).trans_lt hn
  exact ⟨⟨f, hunif.continuous (.of_forall fun n ↦ (u n).val.continuous)⟩,
    fun x ↦ (u (m x)).property.2 x (hm x)⟩

open UniformSpace

/-- Arbitrary nonempty convex values admit continuous selections on a
paracompact Hausdorff space covered by countably many closed discrete sets.
The ambient locally convex space may be incomplete. -/
theorem exists_convex_selection_of_closedDiscrete_cover
    [T2Space X] [ParacompactSpace X] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  let : UniformContinuousConstSMul ℝ E :=
    ⟨fun a ↦ uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom E a)
      (continuous_const_smul a).continuousAt⟩
  obtain ⟨p, _, hp⟩ := WithSeminorms.exists_monotone_nat ℝ E
  let hC := IsFrechetSpace.completion hp
  let : FirstCountableTopology (Completion E) := hC.firstCountableTopology
  let : LocallyConvexSpace ℝ (Completion E) := hC.locallyConvexSpace
  let : ContinuousSMul ℝ (Completion E) := hp.completion.continuousSMul
  let e : E →L[ℝ] Completion E := Completion.toComplL
  let G := fun x ↦ e '' F x
  have hG : LowerHemicontinuous G := lowerHemicontinuous_image_of_continuous e.continuous hF
  have hGc (x : X) : Convex ℝ (G x) := (hconv x).linear_image e.toLinearMap
  obtain ⟨fC, hfC⟩ := exists_convex_selection_of_closedDiscrete_cover_aux hK hcover hG
    (fun x ↦ (hne x).image e) hGc
    (fun _ hF hne hclosed hconv _ _ hD g hg ↦
      exists_continuous_selection_extend_frechet hF hne hclosed hconv hD hg)
  choose f hf heq using hfC
  have hcomp : e ∘ f = fC := funext heq
  have he : IsEmbedding e := (Completion.isUniformEmbedding_coe E).isEmbedding
  exact ⟨⟨f, he.continuous_iff.mpr (hcomp.symm ▸ fC.continuous)⟩, hf⟩

/-- The ordinary convex-valued selection on a countable closed discrete cover
can extend a continuous prescription on any closed subset. -/
theorem exists_convex_selection_extend_of_closedDiscrete_cover
    [T2Space X] [ParacompactSpace X] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.1) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S)
    (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y⟩)
    (fun _ hG hP ↦ exists_convex_selection_of_closedDiscrete_cover hK hcover hG
      (fun x ↦ (hP x).1) (fun x ↦ (hP x).2))
    hF (fun x ↦ ⟨hne x, hconv x⟩) hA hg

/-- On a paracompact Hausdorff space covered by countably many closed discrete
sets, the prescribed version of footnote 7 holds for ordinary convex hulls. -/
theorem exists_selection_in_convexHull_extend_of_closedDiscrete_cover
    [T2Space X] [ParacompactSpace X] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ x : A, g x ∈ convexHull ℝ (F x.1)) :
    ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x)) ∧ f.restrict A = g :=
  exists_convex_selection_extend_of_closedDiscrete_cover hK hcover hF.convexHull
    (fun x ↦ (hne x).mono (subset_convexHull ℝ _)) (fun _ ↦ convex_convexHull ℝ _) hA hg

/-- Every subset of a space covered by countably many closed discrete sets
is a Gδ, by intersecting the complements of its complement on each layer. -/
theorem isGDelta_of_closedDiscrete_cover {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    (S : Set X) : IsGδ S := by
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ (K n \ S)ᶜ, fun n ↦ ?_, ?_⟩
  · exact (isClosed_of_subset_discrete_closed sdiff_subset (hK n).2 (hK n).1).isOpen_compl
  · rw [← compl_iUnion, ← iUnion_sdiff, hcover, ← compl_eq_univ_sdiff, compl_compl]

/-- On a normal domain covered by countably many closed discrete sets,
separable real Fréchet targets admit prescribed selections in arbitrary
nonempty convex fibers. The decomposition gives perfect normality and hence
the countable paracompactness needed for the separable closed convex theorem. -/
theorem exists_convex_selection_extend_separable_of_closedDiscrete_cover
    [NormalSpace X] [CompleteSpace E] [SeparableSpace E] {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.1) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let : PerfectlyNormalSpace X := ⟨fun {_} _ ↦ isGDelta_of_closedDiscrete_cover hK hcover _⟩
  let : CountablyParacompactSpace X := countablyParacompactSpace_of_perfectlyNormal
  refine exists_selection_extend_of_value_property (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S)
    (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y⟩) (fun _ hG hP ↦ ?_)
    hF (fun x ↦ ⟨hne x, hconv x⟩) hA hg
  exact exists_convex_selection_of_closedDiscrete_cover_aux hK hcover hG
    (fun x ↦ (hP x).1) (fun x ↦ (hP x).2)
    (fun _ hF hne hclosed hconv _ _ hD g hg ↦
      exists_selection_extend_of_countablyParacompactSpace hF hne hconv hclosed hD hg)

/-- The point-countable cover condition in §3 suffices for prescribed
selection in nonempty separable convex fibers when a countable closed
discrete family covers the domain. -/
theorem exists_convex_selection_extend_separableFibers_of_closedDiscrete_cover
    [NormalSpace X] [CompleteSpace E]
    (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X) {K : ℕ → Set X}
    (hK : ∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) (hcover : ⋃ n, K n = univ)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hsep : ∀ x, IsSeparable (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.1) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  refine exists_selection_extend_of_value_property
    (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S ∧ IsSeparable S)
    (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y, (countable_singleton y).isSeparable⟩)
    (fun _ hG hP ↦ ?_) hF (fun x ↦ ⟨hne x, hconv x, hsep x⟩) hA hg
  refine exists_convex_selection_of_closedDiscrete_cover_aux hK hcover hG
    (fun x ↦ (hP x).1) (fun x ↦ (hP x).2.1) ?_
  intro G hG hGne hclosed hconv hsub D hD g hg
  exact exists_separableFiber_selection_extend_of_pointCountableCoverRefinements
    (F := G) hX hG hGne hclosed hconv (fun x ↦ (hP x).2.2.closure.mono (hsub x)) hD hg

end Stabilization

private theorem exists_closedDiscrete_cover_of_countable (X : Type*) [TopologicalSpace X]
    [T1Space X] [Countable X] :
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) ∧ ⋃ n, K n = univ := by
  let : Encodable X := Encodable.ofCountable X
  let K (n : ℕ) : Set X := {x | Encodable.encode x = n}
  have hK (n : ℕ) : (K n).Subsingleton := fun x hx y hy ↦
    Encodable.encode_injective (hx.trans hy.symm)
  exact ⟨K, fun n ↦ ⟨(hK n).finite.isClosed, (hK n).isDiscrete⟩,
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨Encodable.encode x, rfl⟩⟩

/-- On a countable paracompact Hausdorff space, a continuous selection in
convex fibers prescribed on a closed set extends, even when the fibers
are nonclosed and the locally convex target is incomplete. -/
theorem exists_convex_selection_extend_of_countable
    {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [Countable X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.1) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨K, hK, hcover⟩ := exists_closedDiscrete_cover_of_countable X
  exact exists_convex_selection_extend_of_closedDiscrete_cover hK hcover hF hne hconv hA hg

variable {X : Type u} [TopologicalSpace X] [T1Space X]

/-- The cover condition for exact convex selection already follows by testing
the single Banach space ℓ¹(X) with all values bounded by one. Closed convex tests
give paracompactness and Hausdorffness. The positive-coordinate test gives the
countable closed discrete cover. -/
theorem paracompactHausdorff_closedDiscrete_cover_iff_convexSelections_unitBall_lp :
    (T2Space X ∧ ParacompactSpace X ∧
      ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) ∧ ⋃ n, K n = univ) ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hT2, hpara, K, hK, hc⟩ F hF hne hconv _
    let : T2Space X := hT2
    let : ParacompactSpace X := hpara
    exact exists_convex_selection_of_closedDiscrete_cover hK hc hF hne hconv
  · intro select
    obtain ⟨hT2, hpara⟩ := paracompactHausdorff_iff_hasClosedConvexSelections_unitBall_lp.mpr
      (fun F hF hne _ hconv hunit ↦ select F hF hne hconv hunit)
    obtain ⟨f, hf⟩ := select positiveCoordinateBall lowerHemicontinuous_positiveCoordinateBall
      positiveCoordinateBall_nonempty positiveCoordinateBall_convex
      (fun _ ↦ inter_subset_right.trans Metric.ball_subset_closedBall)
    exact ⟨hT2, hpara, exists_closedDiscrete_cover_of_positive_diagonal f (fun x ↦ (hf x).1)⟩

/-- The ordinary convex hull version of footnote 7 with closed-set
prescription characterizes paracompact Hausdorff T₁ spaces that are countable
unions of closed discrete sets. -/
theorem paracompactHausdorff_closedDiscrete_cover_iff_convexHullSelectionExtensions :
    (T2Space X ∧ ParacompactSpace X ∧
      ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ IsDiscrete (K n)) ∧ ⋃ n, K n = univ) ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        ∀ (A : Set X), IsClosed A → ∀ g : C(A, E), (∀ a : A, g a ∈ convexHull ℝ (F a.1)) →
          ∃ f : C(X, E), (∀ x, f x ∈ convexHull ℝ (F x)) ∧ f.restrict A = g := by
  constructor
  · rintro ⟨hT2, hpara, K, hK, hc⟩ E _ _ _ F hF hne A hA g hg
    let : T2Space X := hT2
    let : ParacompactSpace X := hpara
    exact exists_selection_in_convexHull_extend_of_closedDiscrete_cover hK hc hF hne hA hg
  · intro extend
    apply paracompactHausdorff_closedDiscrete_cover_iff_convexSelections_unitBall_lp.mpr
    intro F hF hne hconv _
    obtain ⟨f, hf, _⟩ := extend (ℓ¹(X, ℝ)) F hF hne ∅ isClosed_empty
      (ContinuousMap.const _ 0) (fun x ↦ x.property.elim)
    exact ⟨f, fun x ↦ (hconv x).convexHull_eq ▸ hf x⟩

/-- For a compact Hausdorff space, the bounded convex selection test holds
exactly when the space is countable. Each closed discrete layer of a compact
space is finite, and a countable space is covered by singleton layers. -/
theorem countable_iff_convexSelections_unitBall_lp_of_compactSpace
    [CompactSpace X] [T2Space X] :
    Countable X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  rw [← paracompactHausdorff_closedDiscrete_cover_iff_convexSelections_unitBall_lp]
  constructor
  · intro hX
    let : Countable X := hX
    exact ⟨inferInstance, inferInstance, exists_closedDiscrete_cover_of_countable X⟩
  · rintro ⟨_, _, K, hK, hcover⟩
    have hcount : (⋃ n, K n).Countable := countable_iUnion fun n ↦
      ((hK n).1.isCompact.finite (hK n).2).countable
    exact countable_univ_iff.mp (hcover ▸ hcount)

end UWCommons.MichaelSelections
