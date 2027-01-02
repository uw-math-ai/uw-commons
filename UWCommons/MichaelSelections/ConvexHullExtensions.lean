module

public import UWCommons.MichaelSelections.UniformSelectionExtension

import PaperLib.Geometry.Convex.BoundedConvexSupport

/-!
# Continuous operators for closed-convex-hull extensions

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, <https://doi.org/10.2307/1969615>, footnote 3, extends a continuous map
from a closed subset of a paracompact Hausdorff space to a nonempty closed
convex subset of a real Banach space. In particular, an extension can have
range in the closed convex hull of the original range when the closed subset
is nonempty.

For bounded maps with the uniform topology, we choose that extension
continuously in the data. The continuous operator can be real-homogeneous
and norm preserving by the sphere construction of Proposition 7.2. The
construction works whenever ordinary continuous Banach-valued functions can
be extended from the closed subset in question. In particular it works on
collectionwise normal domains and on normal domains for separable targets,
by the compact-or-whole theorems of §3 and closed-set prescription in
Example 1.3*.
-/

public section

open Set Metric Topology
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed convex hull of the range of a bounded continuous map. -/
@[expose] def closedConvexRange {A : Set X} (g : A →ᵇ E) : Set E :=
  closure (convexHull ℝ (range g))

private theorem mem_closedConvexRange {A : Set X} (g : A →ᵇ E) (a : A) :
    g a ∈ closedConvexRange g :=
  subset_closure (subset_convexHull ℝ _ (mem_range_self a))

private theorem closedConvexRange_subset_closedBall {A : Set X} (g : A →ᵇ E) :
    closedConvexRange g ⊆ closedBall 0 ‖g‖ := by
  apply closure_minimal _ isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨a, rfl⟩
  exact mem_closedBall_zero_iff.mpr (g.norm_coe_le_norm a)

private theorem closedConvexRange_nonempty {A : Set X} (hA : A.Nonempty) (g : A →ᵇ E) :
    (closedConvexRange g).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨g ⟨a, ha⟩, mem_closedConvexRange g ⟨a, ha⟩⟩

/-- Uniformly close maps have closed convex ranges at most that far apart
in Hausdorff distance. -/
theorem hausdorffDist_closedConvexRange_le {A : Set X} (hA : A.Nonempty) (g q : A →ᵇ E) :
    hausdorffDist (closedConvexRange g) (closedConvexRange q) ≤ dist g q := by
  let : Nonempty A := hA.to_subtype
  have hgne : (range g).Nonempty := range_nonempty _
  have hqne : (range q).Nonempty := range_nonempty _
  have hb (f : A →ᵇ E) : Bornology.IsBounded (range f) :=
    isBounded_closedBall.subset (range_subset_iff.mpr fun a ↦
      mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm a))
  rw [closedConvexRange, closedConvexRange, hausdorffDist_closure]
  apply (hausdorffDist_convexHull_le hgne hqne (hb g) (hb q)).trans
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨a, rfl⟩
    exact ⟨q a, mem_range_self a, BoundedContinuousFunction.dist_coe_le_dist a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨g a, mem_range_self a,
      (dist_comm _ _).trans_le (BoundedContinuousFunction.dist_coe_le_dist a)⟩

private def hullExtensionFiber {A : Set X} (g : A →ᵇ E) : Set (X →ᵇ E) :=
  boundedSelections (fun _ ↦ closedConvexRange g) ∩ (fun f ↦ f.domRestrict A) ⁻¹' {g}

private theorem hullExtensionFiber_isClosed {A : Set X} (g : A →ᵇ E) :
    IsClosed (hullExtensionFiber g) :=
  (isClosed_boundedSelections fun _ ↦ isClosed_closure).inter
    (isClosed_singleton.preimage (BoundedContinuousFunction.continuous_compContinuous
      ((ContinuousMap.id X).restrict A)))

private theorem hullExtensionFiber_convex {A : Set X} (g : A →ᵇ E) :
    Convex ℝ (hullExtensionFiber g) :=
  (convex_boundedSelections fun _ ↦ (convex_convexHull ℝ _).closure).inter
    ((convex_singleton g).linear_preimage (BoundedContinuousFunction.compContinuousCLM E ℝ
      ((ContinuousMap.id X).restrict A)).toLinearMap)

variable [CompleteSpace E]

/-- The multiplicative approximate selection result supplies a continuous
retraction onto a fixed nonempty closed convex set. -/
private theorem exists_approxRetraction_closedConvex {D : Set E}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) :
    ∃ R : C(E, E), (∀ y, R y ∈ D ∧ dist (R y) y ≤ 2 * infDist y D) ∧ ∀ y ∈ D, R y = y := by
  obtain ⟨R, hR, _⟩ := exists_selection_extend_dist_le_mul_infDist (F := fun _ : E ↦ D)
    LowerHemicontinuous.const (fun _ ↦ hne) (fun _ ↦ hclosed) (fun _ ↦ hconv)
    (ContinuousMap.id E) (continuous_infDist_pt D) (k := 2) (by norm_num)
    (A := ∅) isClosed_empty (g := ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
  refine ⟨R, hR, fun y hy ↦ dist_le_zero.mp ?_⟩
  simpa only [ContinuousMap.id_apply, infDist_zero_of_mem hy, mul_zero] using (hR y).2

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem exists_hullExtension_of_retraction {A : Set X}
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g) {D : Set E}
    (R : C(E, E)) (hR : ∀ y, R y ∈ D) (hfix : ∀ y ∈ D, R y = y)
    (g : boundedSelections (fun _ : A ↦ D)) :
    ∃ f : C(X, E), (∀ x, f x ∈ D) ∧ f.restrict A = g.val.toContinuousMap := by
  obtain ⟨f, hf⟩ := extend g.val.toContinuousMap
  refine ⟨R.comp f, fun x ↦ hR (f x), ContinuousMap.ext fun a ↦ ?_⟩
  change R (f.restrict A a) = g.val a
  rw [hf]
  exact hfix _ (g.property a)

private theorem hullExtensionFiber_nonempty {A : Set X} (hA : A.Nonempty)
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g) (g : A →ᵇ E) :
    (hullExtensionFiber g).Nonempty := by
  let D := closedConvexRange g
  obtain ⟨R, hR, hfix⟩ := exists_approxRetraction_closedConvex (closedConvexRange_nonempty hA g)
    isClosed_closure (convex_convexHull ℝ _).closure
  obtain ⟨f, hf, hfg⟩ := exists_hullExtension_of_retraction extend R (fun y ↦ (hR y).1) hfix
    (⟨g, mem_closedConvexRange g⟩ : boundedSelections (fun _ : A ↦ D))
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous ‖g‖ fun x ↦
    mem_closedBall_zero_iff.mp (closedConvexRange_subset_closedBall g (hf x))
  exact ⟨b, hf, BoundedContinuousFunction.ext fun a ↦ DFunLike.congr_fun hfg a⟩

private theorem exists_hullExtension_dist_le {A : Set X} (hA : A.Nonempty)
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g) {g : A →ᵇ E} (q : A →ᵇ E)
    {f : X →ᵇ E} (hf : f ∈ hullExtensionFiber g) :
    ∃ v ∈ hullExtensionFiber q, dist v f ≤ 5 * dist q g := by
  let D := closedConvexRange q
  let δ := dist q g
  have hDne := closedConvexRange_nonempty hA q
  have hDconv : Convex ℝ D := (convex_convexHull ℝ _).closure
  obtain ⟨R, hR, hfix⟩ := exists_approxRetraction_closedConvex hDne isClosed_closure hDconv
  let c := BoundedContinuousFunction.ofNormedAddCommGroup (R ∘ f)
    (R.continuous.comp f.continuous) ‖q‖ fun x ↦
      mem_closedBall_zero_iff.mp (closedConvexRange_subset_closedBall q (hR (f x)).1)
  have hfin : hausdorffEDist (closedConvexRange g) D ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (closedConvexRange_nonempty hA g) hDne
      (isBounded_closedBall.subset (closedConvexRange_subset_closedBall g))
      (isBounded_closedBall.subset (closedConvexRange_subset_closedBall q))
  have hc : dist c f ≤ 2 * δ := by
    apply (BoundedContinuousFunction.dist_le (mul_nonneg two_pos.le dist_nonneg)).mpr
    intro x
    refine (hR (f x)).2.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    exact (infDist_le_hausdorffDist_of_mem (hf.1 x) hfin).trans
      ((hausdorffDist_closedConvexRange_le hA g q).trans_eq (dist_comm _ _))
  let cD : boundedSelections (fun _ : X ↦ D) := ⟨c, fun x ↦ (hR (f x)).1⟩
  let qD : boundedSelections (fun _ : A ↦ D) := ⟨q, mem_closedConvexRange q⟩
  have hqc : qD ∈ closedBall (restrictBoundedSelection A cD) (3 * δ) := by
    apply mem_closedBall.mpr
    rw [Subtype.dist_eq, restrictBoundedSelection_val]
    change dist q (c.domRestrict A) ≤ 3 * δ
    have hres : dist (f.domRestrict A) (c.domRestrict A) ≤ 2 * δ := by
      apply (BoundedContinuousFunction.dist_le (mul_nonneg two_pos.le dist_nonneg)).mpr
      intro a
      change dist (f a.val) (c a.val) ≤ 2 * δ
      rw [dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist a.val).trans hc
    have hfg : f.domRestrict A = g := hf.2
    linarith [dist_triangle q (f.domRestrict A) (c.domRestrict A),
      show dist q (f.domRestrict A) = δ by rw [hfg]]
  rw [← restrictBoundedSelection_image_closedBall_of_extension (fun _ ↦ hDconv)
    (exists_hullExtension_of_retraction extend R (fun y ↦ (hR y).1) hfix) cD] at hqc
  obtain ⟨v, hv, hvq⟩ := hqc
  have hvc : dist v.val c ≤ 3 * δ := mem_closedBall.mp hv
  have hvq' : v.val.domRestrict A = q := by
    simpa only [restrictBoundedSelection_val] using congrArg Subtype.val hvq
  exact ⟨v.val, ⟨v.property, hvq'⟩, by linarith [dist_triangle v.val c f]⟩

private theorem lowerHemicontinuous_hullExtensionFiber {A : Set X} (hA : A.Nonempty)
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g) :
    LowerHemicontinuous (hullExtensionFiber (E := E) (A := A)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [Metric.isOpen_iff]
  rintro g ⟨f, hf, hfU⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU f hfU
  refine ⟨ε / 5, by positivity, fun q hq ↦ ?_⟩
  have hqg : dist q g < ε / 5 := mem_ball.mp hq
  obtain ⟨v, hv, hvf⟩ := exists_hullExtension_dist_le hA extend q hf
  exact ⟨v, hv, hεU (mem_ball.mpr (by linarith))⟩

/-- Continuous families of bounded maps have continuous extensions whose
ranges stay in the closed convex hulls of the prescribed ranges. Compatible
extensions already given on a closed subset of parameters can be retained. -/
theorem exists_closedConvexRange_boundedExtension_family {A : Set X} (hA : A.Nonempty)
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g)
    {P : Type*} [TopologicalSpace P] [T2Space P] [ParacompactSpace P] (b : C(P, A →ᵇ E))
    {B : Set P} (hB : IsClosed B) {g : C(B, X →ᵇ E)}
    (hg₁ : ∀ p : B, (g p).domRestrict A = b p.val)
    (hg₂ : ∀ p : B, range (g p) ⊆ closedConvexRange (b p.val)) :
    ∃ f : C(P, X →ᵇ E), (∀ p, (f p).domRestrict A = b p) ∧
      (∀ p, range (f p) ⊆ closedConvexRange (b p)) ∧ f.restrict B = g := by
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend
    ((lowerHemicontinuous_hullExtensionFiber (E := E) hA extend).comp b.continuous)
    (fun p ↦ hullExtensionFiber_nonempty hA extend (b p))
    (fun p ↦ hullExtensionFiber_isClosed (b p)) (fun p ↦ hullExtensionFiber_convex (b p)) hB
    (fun p ↦ ⟨range_subset_iff.mp (hg₂ p), hg₁ p⟩)
  exact ⟨f, fun p ↦ (hf p).2, fun p ↦ range_subset_iff.mpr (hf p).1, hfg⟩

omit [CompleteSpace E] in
private theorem smul_mem_closedConvexRange {A : Set X} (r : ℝ) {g : A →ᵇ E} {z : E}
    (hz : z ∈ closedConvexRange g) : r • z ∈ closedConvexRange (r • g) := by
  let L := LinearMap.lsmul ℝ E r
  have hL : Continuous L := continuous_const.smul continuous_id
  have himage : L '' range g = range (r • g) := by
    rw [← range_comp]
    rfl
  have h : r • z ∈ closure (L '' convexHull ℝ (range g)) :=
    image_closure_subset_closure_image hL ⟨z, hz, rfl⟩
  rwa [L.image_convexHull, himage] at h

/-- A homogeneous bounded extension operator preserves both the norm and
the closed convex hull of each prescribed range. -/
theorem exists_homogeneous_closedConvexRange_boundedExtension {A : Set X} (hA : A.Nonempty)
    (extend : ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g) :
    ∃ S : C(A →ᵇ E, X →ᵇ E), (∀ g, (S g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, S (t • g) = t • S g) ∧
      (∀ g, ‖S g‖ = ‖g‖) ∧ ∀ g, range (S g) ⊆ closedConvexRange g := by
  let P := sphere (0 : A →ᵇ E) 1
  let b : C(P, A →ᵇ E) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨f, hf, hfRange, _⟩ := exists_closedConvexRange_boundedExtension_family hA extend b
    (B := ∅) isClosed_empty (g := ContinuousMap.const _ 0)
    (fun p ↦ p.property.elim) (fun p ↦ p.property.elim)
  let i := (ContinuousMap.id X).restrict A
  let T := BoundedContinuousFunction.compContinuousCLM E ℝ i
  have hfNorm (p : P) : T (f p) = p.val ∧ ‖f p‖ ≤ 1 := by
    refine ⟨hf p, ?_⟩
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro x
    have hx := mem_closedBall_zero_iff.mp
      (closedConvexRange_subset_closedBall (b p) (hfRange p (mem_range_self x)))
    have hp : ‖b p‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    exact hx.trans_eq hp
  let F (g : A →ᵇ E) := boundedSelections (fun _ : X ↦ closedConvexRange g)
  have hF₀ : 0 ∈ F 0 := by
    obtain ⟨a, ha⟩ := hA
    intro x
    exact mem_closedConvexRange 0 ⟨a, ha⟩
  have hFc (g : A →ᵇ E) : Convex ℝ (F g) :=
    convex_boundedSelections (fun _ ↦ (convex_convexHull ℝ _).closure)
  have hFs (r : ℝ) (g : A →ᵇ E) {q : X →ᵇ E} (hq : q ∈ F g) : r • q ∈ F (r • g) :=
    fun x ↦ smul_mem_closedConvexRange r (hq x)
  obtain ⟨S, hS, hHom, hNorm, hRange⟩ :=
    exists_continuous_homogeneous_rightInverse_of_sphere_section_mem T one_pos f hfNorm
      hF₀ hFc hFs (fun p ↦ range_subset_iff.mp (hfRange p))
  refine ⟨S, hS, hHom, fun g ↦ le_antisymm (by simpa only [one_mul] using hNorm g) ?_,
    fun g ↦ range_subset_iff.mpr (hRange g)⟩
  have h := BoundedContinuousFunction.norm_compContinuous_le (S g) i
  change ‖T (S g)‖ ≤ ‖S g‖ at h
  simpa only [hS g] using h

/-- On a collectionwise normal space the bounded extension operator can
preserve closed convex hulls for any real Banach target. -/
theorem exists_homogeneous_closedConvexRange_boundedExtension_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) :
    ∃ S : C(A →ᵇ E, X →ᵇ E), (∀ g, (S g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, S (t • g) = t • S g) ∧
      (∀ g, ‖S g‖ = ‖g‖) ∧ ∀ g, range (S g) ⊆ closedConvexRange g :=
  exists_homogeneous_closedConvexRange_boundedExtension hne
    (hasBanachExtensions_of_collectionwiseNormal hX E A hA)

/-- On a normal space the bounded extension operator can preserve closed
convex hulls when the real Banach target is separable. -/
theorem exists_homogeneous_closedConvexRange_boundedExtension_of_normalSpace
    [NormalSpace X] [TopologicalSpace.SeparableSpace E] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) :
    ∃ S : C(A →ᵇ E, X →ᵇ E), (∀ g, (S g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, S (t • g) = t • S g) ∧
      (∀ g, ‖S g‖ = ‖g‖) ∧ ∀ g, range (S g) ⊆ closedConvexRange g :=
  exists_homogeneous_closedConvexRange_boundedExtension hne fun g ↦ by
    obtain ⟨f, _, hf⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
      (F := fun _ : X ↦ (univ : Set E)) LowerHemicontinuous.const
      (fun _ ↦ univ_nonempty) (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl) hA (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩

end UWCommons.MichaelSelections
