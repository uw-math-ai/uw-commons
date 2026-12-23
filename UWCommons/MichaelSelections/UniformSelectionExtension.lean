module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Homotopy.Lifting.Basic

/-!
# Uniform extension of bounded selections

This is a function-space application of Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382, Theorem 3.2″, Example 1.3*, and
footnote 3, <https://doi.org/10.2307/1969615>.

Let $X$ be paracompact Hausdorff, $A$ a closed subset, and $F$ a lower
semicontinuous correspondence into a real Banach space, with nonempty closed
convex values. Suppose $F$ has a bounded continuous selection. Equip the
spaces of bounded selections over $X$ and over $A$ with the uniform metric.
Restriction maps every closed ball of bounded selections onto the closed
ball of the same radius about the restricted selection. Given a reference
bounded selection $c$, one can choose the extensions continuously in the
data $g$ on $A$, with uniform distance from $c$ equal to the uniform distance
from $g$ to $c|_A$. More generally, over any paracompact Hausdorff parameter
space, a continuous family of data has a continuous family of such
extensions, respecting any distance-optimal family already prescribed on
a closed subset of the parameter space.

The closed-ball lifting property also holds in the separable Banach case
with closed convex values and in the compact-or-whole cases in §3. Under
this property, the Hausdorff distance between sets of optimal extensions
has a Lipschitz bound in the inputs. A single extension operator takes both
the reference selection and the prescribed data as inputs. It returns the reference
when that reference already extends the data, and lifts homotopies with
the same uniform displacement as in the prescribed data.

For the constant correspondence with value equal to the whole Banach space,
restriction is linear, and its continuous right inverse can be taken real
homogeneous and norm preserving. This is the exact-norm case of the
construction in Proposition 7.2 for bounded function restriction.
-/

public section

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction lp

namespace UWCommons.MichaelSelections

universe u

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

/-- Bounded continuous functions selecting a correspondence pointwise. -/
@[expose] def boundedSelections (F : X → Set E) : Set (X →ᵇ E) :=
  {f | ∀ x, f x ∈ F x}

/-- Restriction in the uniform topology on bounded selections. -/
@[expose] def restrictBoundedSelection {F : X → Set E} (A : Set X) (f : boundedSelections F) :
    boundedSelections (fun a : A ↦ F a.val) :=
  ⟨f.val.domRestrict A, fun a ↦ f.property a⟩

@[simp]
theorem restrictBoundedSelection_val {F : X → Set E} (A : Set X) (f : boundedSelections F) :
    (restrictBoundedSelection A f).val = f.val.domRestrict A := rfl

theorem lipschitz_restrictBoundedSelection {F : X → Set E} (A : Set X) :
    LipschitzWith 1 (restrictBoundedSelection (F := F) A) :=
  LipschitzWith.mk_one fun f g ↦
    (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun a ↦
      BoundedContinuousFunction.dist_coe_le_dist (f := f.val) (g := g.val) a.val

/-- Pointwise closed constraints define a closed set in the uniform topology. -/
theorem isClosed_boundedSelections {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) :
    IsClosed (boundedSelections F) := by
  rw [show boundedSelections F = ⋂ x, (fun f : X →ᵇ E ↦ f x) ⁻¹' F x by
    ext f
    simp [boundedSelections]]
  exact isClosed_iInter fun x ↦ (hclosed x).preimage (continuous_eval_const x)

variable [NormedSpace ℝ E]

/-- Pointwise convex constraints define a convex set of bounded functions. -/
theorem convex_boundedSelections {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x)) :
    Convex ℝ (boundedSelections F) := by
  intro f hf g hg a b ha hb hab x
  change a • f x + b • g x ∈ F x
  exact (hconv x) (hf x) (hg x) ha hb hab

/-- Radially truncate a selection about a bounded reference selection. The
truncation stays in the convex fibers and fixes any point already within the
prescribed distance. Its displacement is bounded by the excess distance. -/
private theorem exists_truncated_selection {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x))
    (c : boundedSelections F) (f : C(X, E)) (hf : ∀ x, f x ∈ F x) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : boundedSelections F, dist q c ≤ r ∧
      ∀ x, dist (q.val x) (f x) ≤ max 0 (dist (f x) (c.val x) - r) := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨c, by simp, fun x ↦ by rw [dist_comm (c.val x), sub_zero, max_eq_right dist_nonneg]⟩
  let d (x : X) := dist (f x) (c.val x)
  let t (x : X) := r / max r (d x)
  let u (x : X) := c.val x + t x • (f x - c.val x)
  have hd : Continuous d := f.continuous.dist c.val.continuous
  have hden (x : X) : 0 < max r (d x) := hr.trans_le (le_max_left _ _)
  have ht : Continuous t := continuous_const.div (continuous_const.max hd) (fun x ↦ (hden x).ne')
  have hu : Continuous u := c.val.continuous.add (ht.smul (f.continuous.sub c.val.continuous))
  have ht₀ (x : X) : 0 ≤ t x := div_nonneg hr.le (hden x).le
  have ht₁ (x : X) : t x ≤ 1 := (div_le_one (hden x)).mpr (le_max_left _ _)
  have hdist (x : X) : dist (u x) (c.val x) = t x * d x := by
    rw [dist_eq_norm, show u x - c.val x = t x • (f x - c.val x) by dsimp [u]; abel,
      norm_smul, Real.norm_of_nonneg (ht₀ x), show d x = ‖f x - c.val x‖ from dist_eq_norm ..]
  have hmul (x : X) : t x * d x = min r (d x) := by
    rcases le_total (d x) r with h | h
    · rw [show t x = 1 by simp [t, max_eq_left h, hr.ne'], one_mul, min_eq_right h]
    · rw [show t x = r / d x by rw [show t x = r / max r (d x) by rfl, max_eq_right h],
        div_mul_cancel₀ _ (hr.trans_le h).ne', min_eq_left h]
  have hu_bound (x : X) : dist (u x) (c.val x) ≤ r := by
    rw [hdist, hmul]
    exact min_le_left _ _
  have hnorm (x : X) : ‖u x‖ ≤ r + ‖c.val‖ := by
    calc
      ‖u x‖ = ‖u x - c.val x + c.val x‖ := by rw [sub_add_cancel]
      _ ≤ ‖u x - c.val x‖ + ‖c.val x‖ := norm_add_le _ _
      _ ≤ r + ‖c.val‖ := add_le_add (by rw [← dist_eq_norm]; exact hu_bound x)
        (c.val.norm_coe_le_norm x)
  let q := BoundedContinuousFunction.ofNormedAddCommGroup u hu _ hnorm
  have hq (x : X) : q x ∈ F x :=
    (hconv x).add_smul_sub_mem (c.property x) (hf x) ⟨ht₀ x, ht₁ x⟩
  refine ⟨⟨q, hq⟩, (BoundedContinuousFunction.dist_le hr.le).mpr hu_bound, ?_⟩
  intro x
  change dist (u x) (f x) ≤ max 0 (d x - r)
  have heq : f x - u x = (1 - t x) • (f x - c.val x) := by
    dsimp only [u]
    rw [sub_smul, one_smul, ← sub_sub]
  rw [dist_comm, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht₁ x)),
    ← show d x = ‖f x - c.val x‖ from dist_eq_norm .., sub_mul, one_mul, hmul]
  rcases le_total (d x) r with h | h
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]

/-- The existence of extensions for bounded data implies exact closed-ball
lifting. It suffices that the extensions are continuous, since convexity
allows radial truncation about the reference selection. -/
theorem restrictBoundedSelection_image_closedBall_of_extension {F : X → Set E}
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hExtend : ∀ g : boundedSelections (fun a : A ↦ F a.val),
      ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g.val.toContinuousMap)
    (c : boundedSelections F) (r : ℝ) :
    restrictBoundedSelection A '' Metric.closedBall c r =
      Metric.closedBall (restrictBoundedSelection A c) r := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hLip := (lipschitz_restrictBoundedSelection (F := F) A).dist_le_mul f c
    simp only [NNReal.coe_one, one_mul] at hLip
    exact Metric.mem_closedBall.mpr (hLip.trans (Metric.mem_closedBall.mp hf))
  · intro hg
    have hgr := Metric.mem_closedBall.mp hg
    obtain ⟨f, hf, hfg⟩ := hExtend g
    obtain ⟨q, hqc, hqf⟩ := exists_truncated_selection hconv c f hf (dist_nonneg.trans hgr)
    refine ⟨q, Metric.mem_closedBall.mpr hqc, Subtype.ext (BoundedContinuousFunction.ext fun a ↦ ?_)⟩
    have heq : f a.val = g.val a := DFunLike.congr_fun hfg a
    have ha : dist (f a.val) (c.val a.val) ≤ r := by
      rw [heq]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := g.val)
        (g := (restrictBoundedSelection A c).val) a).trans hgr
    have hdist := hqf a.val
    rw [max_eq_left (sub_nonpos.mpr ha)] at hdist
    exact (dist_le_zero.mp hdist).trans heq

omit [NormedSpace ℝ E] in
/-- Exact lifting of closed balls gives openness in the uniform topology. -/
theorem isOpenMap_restrictBoundedSelection_of_image_closedBall {F : X → Set E} {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r) :
    IsOpenMap (restrictBoundedSelection (F := F) A) := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU f hf
  refine ⟨r / 2, half_pos hr, fun g hg ↦ ?_⟩
  have hg' := Metric.ball_subset_closedBall hg
  rw [← hBall f] at hg'
  obtain ⟨q, hq, rfl⟩ := hg'
  exact ⟨q, hrU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hr))), rfl⟩

/-- In the separable closed-convex case of §3, restriction from a normal
countably paracompact space lifts closed uniform balls exactly. -/
theorem restrictBoundedSelection_image_closedBall_of_countablyParacompact
    [NormalSpace X] [CountablyParacompactSpace X] [SeparableSpace E] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A)
    (c : boundedSelections F) (r : ℝ) :
    restrictBoundedSelection A '' Metric.closedBall c r =
      Metric.closedBall (restrictBoundedSelection A c) r :=
  restrictBoundedSelection_image_closedBall_of_extension hconv
    (fun g ↦ exists_selection_extend_of_countablyParacompactSpace hF
      (fun x ↦ ⟨c.val x, c.property x⟩) hconv hclosed hA g.property) c r

/-- In the compact-or-whole case of §3, a collectionwise normal domain
suffices for exact closed-ball lifting in every real Banach target. -/
theorem restrictBoundedSelection_image_closedBall_of_collectionwiseNormal
    [CompleteSpace E] (hX : CollectionwiseNormalSpace X) {F : X → Set E}
    (hF : LowerHemicontinuous F) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A)
    (c : boundedSelections F) (r : ℝ) :
    restrictBoundedSelection A '' Metric.closedBall c r =
      Metric.closedBall (restrictBoundedSelection A c) r :=
  restrictBoundedSelection_image_closedBall_of_extension hconv
    (fun g ↦ exists_selection_extend_compactOrWhole_of_collectionwiseNormal hX hF
      (fun x ↦ ⟨c.val x, c.property x⟩) hconv hcomp hA g.property) c r

/-- With compact-or-whole values in a separable Banach space, normality
alone suffices for exact closed-ball lifting. -/
theorem restrictBoundedSelection_image_closedBall_of_normalSpace
    [NormalSpace X] [SeparableSpace E] [CompleteSpace E] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A)
    (c : boundedSelections F) (r : ℝ) :
    restrictBoundedSelection A '' Metric.closedBall c r =
      Metric.closedBall (restrictBoundedSelection A c) r :=
  restrictBoundedSelection_image_closedBall_of_extension hconv
    (fun g ↦ exists_selection_extend_compactOrWhole_of_separableSpace hF
      (fun x ↦ ⟨c.val x, c.property x⟩) hconv hcomp hA g.property) c r

/-- Restriction sends a closed uniform ball of bounded selections of a
closed convex correspondence onto the closed ball of the same radius. -/
theorem restrictBoundedSelection_image_closedBall [T2Space X] [ParacompactSpace X] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A)
    (c : boundedSelections F) (r : ℝ) :
    restrictBoundedSelection A '' Metric.closedBall c r =
      Metric.closedBall (restrictBoundedSelection A c) r :=
  restrictBoundedSelection_image_closedBall_of_extension hconv
    (fun g ↦ exists_continuous_selection_extend hF (fun x ↦ ⟨c.val x, c.property x⟩)
      hclosed hconv hA g.property) c r

/-- Restriction of bounded selections is open under the hypotheses of
Theorem 3.2″ and Example 1.3*. -/
theorem isOpenMap_restrictBoundedSelection [T2Space X] [ParacompactSpace X] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (hA : IsClosed A) :
    IsOpenMap (restrictBoundedSelection (F := F) A) :=
  isOpenMap_restrictBoundedSelection_of_image_closedBall
    (restrictBoundedSelection_image_closedBall hF hclosed hconv hA)

/-- Extensions of `g` that minimize the uniform distance from `c`. -/
@[expose] def optimalExtensionFiber {F : X → Set E} {A : Set X} (c : boundedSelections F)
    (g : boundedSelections (fun a : A ↦ F a.val)) : Set (X →ᵇ E) :=
  {f ∈ boundedSelections F | f.domRestrict A = g.val ∧
    dist f c.val ≤ dist g (restrictBoundedSelection A c)}

omit [NormedSpace ℝ E] in
private theorem optimalExtensionFiber_nonempty {F : X → Set E}
    {A : Set X} (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r) (c : boundedSelections F)
    (g : boundedSelections (fun a : A ↦ F a.val)) :
    (optimalExtensionFiber c g).Nonempty := by
  let r := dist g (restrictBoundedSelection A c)
  have hg : g ∈ Metric.closedBall (restrictBoundedSelection A c) r := Metric.mem_closedBall.mpr le_rfl
  rw [← hBall c] at hg
  obtain ⟨f, hf, hfg⟩ := hg
  exact ⟨f.val, f.property, congrArg Subtype.val hfg, Metric.mem_closedBall.mp hf⟩

omit [NormedSpace ℝ E] in
private theorem optimalExtensionFiber_isClosed {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) {A : Set X} (c : boundedSelections F)
    (g : boundedSelections (fun a : A ↦ F a.val)) : IsClosed (optimalExtensionFiber c g) := by
  change IsClosed (boundedSelections F ∩
    ((fun f : X →ᵇ E ↦ f.domRestrict A) ⁻¹' {g.val} ∩
      Metric.closedBall c.val (dist g (restrictBoundedSelection A c))))
  exact (isClosed_boundedSelections hclosed).inter
    ((isClosed_singleton.preimage (BoundedContinuousFunction.continuous_compContinuous
      ((ContinuousMap.id X).restrict A))).inter Metric.isClosed_closedBall)

private theorem optimalExtensionFiber_convex {F : X → Set E}
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X} (c : boundedSelections F)
    (g : boundedSelections (fun a : A ↦ F a.val)) : Convex ℝ (optimalExtensionFiber c g) := by
  intro f hf q hq a b ha hb hab
  obtain ⟨hfF, hfg, hfc⟩ := hf
  obtain ⟨hqF, hqg, hqc⟩ := hq
  refine ⟨convex_boundedSelections hconv hfF hqF ha hb hab, ?_, ?_⟩
  · ext x
    have hf' := DFunLike.congr_fun hfg x
    have hq' := DFunLike.congr_fun hqg x
    change f x.val = g.val x at hf'
    change q x.val = g.val x at hq'
    change a • f x.val + b • q x.val = g.val x
    rw [hf', hq', ← add_smul, hab, one_smul]
  · exact convex_closedBall c.val (dist g (restrictBoundedSelection A c)) hfc hqc ha hb hab

/-- Lift the change in prescribed data, then truncate around the new
reference. The truncation removes at most twice the sum of the changes
in the data and in the reference. -/
theorem exists_optimalExtension_dist_le_of_image_closedBall {F : X → Set E}
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r)
    {c c' : boundedSelections F} {g g' : boundedSelections (fun a : A ↦ F a.val)}
    {f : X →ᵇ E} (hf : f ∈ optimalExtensionFiber c g) :
    ∃ v ∈ optimalExtensionFiber c' g', dist v f ≤ 3 * dist g' g + 2 * dist c' c := by
  obtain ⟨hfF, hfg, hfc⟩ := hf
  let s : boundedSelections F := ⟨f, hfF⟩
  have hsg : restrictBoundedSelection A s = g := Subtype.ext hfg
  let δ := dist g' g
  let η := dist c' c
  let r := dist g (restrictBoundedSelection A c)
  let r' := dist g' (restrictBoundedSelection A c')
  have hm : g' ∈ Metric.closedBall (restrictBoundedSelection A s) δ := by
    rw [hsg]
    exact Metric.mem_closedBall.mpr le_rfl
  rw [← hBall s] at hm
  obtain ⟨q, hq, hqg'⟩ := hm
  have hqf : dist q.val f ≤ δ := Metric.mem_closedBall.mp hq
  have hcc' : dist (restrictBoundedSelection A c') (restrictBoundedSelection A c) ≤ η := by
    simpa only [η, NNReal.coe_one, one_mul] using
      (lipschitz_restrictBoundedSelection (F := F) A).dist_le_mul c' c
  have hr : r ≤ δ + r' + η := by
    calc
      dist g (restrictBoundedSelection A c) ≤ dist g g' +
          dist g' (restrictBoundedSelection A c) := dist_triangle ..
      _ ≤ δ + (r' + η) := by
        rw [dist_comm g g']
        exact add_le_add_right ((dist_triangle _ (restrictBoundedSelection A c') _).trans
          (add_le_add_right hcc' _)) _
      _ = δ + r' + η := (add_assoc ..).symm
  obtain ⟨v, hvc, hvq⟩ := exists_truncated_selection hconv c' q.val.toContinuousMap q.property
    (r := r') dist_nonneg
  have hqg (a : A) : q.val a.val = g'.val a :=
    DFunLike.congr_fun (congrArg Subtype.val hqg') a
  have hvg : v.val.domRestrict A = g'.val := by
    ext a
    have hqa : dist (q.val a.val) (c'.val a.val) ≤ r' := by
      rw [hqg]
      exact BoundedContinuousFunction.dist_coe_le_dist
        (f := g'.val) (g := (restrictBoundedSelection A c').val) a
    have h := hvq a.val
    change dist (v.val a.val) (q.val a.val) ≤ max 0 (dist (q.val a.val) (c'.val a.val) - r') at h
    rw [max_eq_left (sub_nonpos.mpr hqa)] at h
    exact (dist_le_zero.mp h).trans (hqg a)
  have hnonneg : 0 ≤ 2 * (δ + η) := mul_nonneg two_pos.le (add_nonneg dist_nonneg dist_nonneg)
  have hvq' : dist v.val q.val ≤ 2 * (δ + η) := by
    apply (BoundedContinuousFunction.dist_le hnonneg).mpr
    intro x
    refine (hvq x).trans (max_le hnonneg ?_)
    change dist (q.val x) (c'.val x) - r' ≤ 2 * (δ + η)
    have hqfx := (BoundedContinuousFunction.dist_coe_le_dist (f := q.val) (g := f) x).trans hqf
    have hfcx : dist (f x) (c.val x) ≤ r :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := c.val) x).trans hfc
    have hcxc : dist (c'.val x) (c.val x) ≤ η := BoundedContinuousFunction.dist_coe_le_dist x
    linarith [dist_triangle (q.val x) (f x) (c.val x),
      dist_triangle_right (q.val x) (c'.val x) (c.val x)]
  exact ⟨v.val, ⟨v.property, hvg, hvc⟩, by linarith [dist_triangle v.val q.val f]⟩

/-- The entire set of optimal extensions satisfies a two-variable
Hausdorff bound in the uniform metric. -/
theorem hausdorffDist_optimalExtensionFiber_le_of_image_closedBall {F : X → Set E}
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r)
    (c c' : boundedSelections F) (g g' : boundedSelections (fun a : A ↦ F a.val)) :
    Metric.hausdorffDist (optimalExtensionFiber c g) (optimalExtensionFiber c' g') ≤
      3 * dist g' g + 2 * dist c' c := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro f hf
    obtain ⟨v, hv, hdist⟩ := exists_optimalExtension_dist_le_of_image_closedBall
      hconv hBall (c' := c') (g' := g') hf
    exact ⟨v, hv, (dist_comm f v).trans_le hdist⟩
  · intro f hf
    obtain ⟨v, hv, hdist⟩ := exists_optimalExtension_dist_le_of_image_closedBall
      hconv hBall (c' := c) (g' := g) hf
    exact ⟨v, hv, by simpa only [dist_comm v f, dist_comm g g', dist_comm c c'] using hdist⟩

private theorem lowerHemicontinuous_optimalExtensionFiber {F : X → Set E}
    (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r) :
    LowerHemicontinuous (fun p : boundedSelections F × boundedSelections (fun a : A ↦ F a.val) ↦
      optimalExtensionFiber p.1 p.2) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [Metric.isOpen_iff]
  rintro p ⟨f, hf, hfU⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU f hfU
  refine ⟨ε / 5, by positivity, fun q hq ↦ ?_⟩
  have hdist : dist q p < ε / 5 := Metric.mem_ball.mp hq
  obtain ⟨v, hv, hvf⟩ := exists_optimalExtension_dist_le_of_image_closedBall hconv hBall
    (c' := q.1) (g' := q.2) hf
  have h₁ : dist q.1 p.1 ≤ dist q p := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have h₂ : dist q.2 p.2 ≤ dist q p := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  exact ⟨v, hv, hεU (Metric.mem_ball.mpr (by linarith))⟩

/-- A continuous family of bounded selections on a closed subset has a
continuous family of extensions minimizing uniform distance from a variable
reference family. On a closed part of the parameter space, compatible optimal
extensions can be prescribed. -/
theorem exists_optimal_boundedSelection_family_extend_of_image_closedBall [CompleteSpace E]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r)
    {P : Type*} [TopologicalSpace P] [T2Space P] [ParacompactSpace P]
    (c : C(P, boundedSelections F)) (b : C(P, boundedSelections fun a : A ↦ F a.val))
    {B : Set P} (hB : IsClosed B) {g : C(B, boundedSelections F)}
    (hrestrict : ∀ p : B, restrictBoundedSelection A (g p) = b p.val)
    (hdist : ∀ p : B, dist (g p) (c p.val) = dist (b p.val) (restrictBoundedSelection A (c p.val))) :
    ∃ f : C(P, boundedSelections F), (∀ p, restrictBoundedSelection A (f p) = b p) ∧
      (∀ p, dist (f p) (c p) = dist (b p) (restrictBoundedSelection A (c p))) ∧ f.restrict B = g := by
  let G (p : P) := optimalExtensionFiber (c p) (b p)
  have hG : LowerHemicontinuous G :=
    (lowerHemicontinuous_optimalExtensionFiber hconv hBall).comp
      (c.continuous.prodMk b.continuous)
  let gE : C(B, X →ᵇ E) := ⟨fun p ↦ (g p).val, continuous_subtype_val.comp g.continuous⟩
  have hg (p : B) : gE p ∈ G p.val :=
    ⟨(g p).property, congrArg Subtype.val (hrestrict p), (hdist p).le⟩
  obtain ⟨fE, hfE, heq⟩ := exists_continuous_selection_extend hG
    (fun p ↦ optimalExtensionFiber_nonempty hBall (c p) (b p))
    (fun p ↦ optimalExtensionFiber_isClosed hclosed (c p) (b p))
    (fun p ↦ optimalExtensionFiber_convex hconv (c p) (b p)) hB hg
  let f : C(P, boundedSelections F) :=
    ⟨fun p ↦ ⟨fE p, (hfE p).1⟩, fE.continuous.subtype_mk _⟩
  have hfb (p : P) : restrictBoundedSelection A (f p) = b p := Subtype.ext (hfE p).2.1
  refine ⟨f, hfb, fun p ↦ le_antisymm (hfE p).2.2 ?_, ContinuousMap.ext fun p ↦
    Subtype.ext (DFunLike.congr_fun heq p)⟩
  have h := (lipschitz_restrictBoundedSelection (F := F) A).dist_le_mul (f p) (c p)
  simpa only [hfb p, NNReal.coe_one, one_mul] using h

/-- A single jointly continuous choice of optimal extension takes a bounded
global selection and bounded prescribed data as inputs. -/
theorem exists_optimal_boundedSelection_extensionOperator [CompleteSpace E]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r) :
    ∃ S : C(boundedSelections F × boundedSelections (fun a : A ↦ F a.val), boundedSelections F),
      (∀ c g, restrictBoundedSelection A (S (c, g)) = g) ∧
      ∀ c g, dist (S (c, g)) c = dist g (restrictBoundedSelection A c) := by
  let P := boundedSelections F × boundedSelections (fun a : A ↦ F a.val)
  let g : C((∅ : Set P), boundedSelections F) :=
    ⟨fun p ↦ p.property.elim, continuous_of_discreteTopology⟩
  obtain ⟨S, hS, hdist, _⟩ := exists_optimal_boundedSelection_family_extend_of_image_closedBall
    hclosed hconv hBall (P := P) ContinuousMap.fst ContinuousMap.snd isClosed_empty
    (g := g) (fun p ↦ p.property.elim) (fun p ↦ p.property.elim)
  exact ⟨S, fun c g ↦ hS (c, g), fun c g ↦ hdist (c, g)⟩

/-- Restriction lifts a homotopy from an arbitrary parameter space with
exactly the uniform displacement of its prescribed data from the initial
data. If the data return to their initial value, the lift does as well. -/
theorem exists_optimal_boundedSelection_homotopyLift [CompleteSpace E]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r)
    {Y : Type*} [TopologicalSpace Y] (f : C(Y, boundedSelections F))
    (H : C(unitInterval × Y, boundedSelections (fun a : A ↦ F a.val)))
    (hH : ∀ y, H (0, y) = restrictBoundedSelection A (f y)) :
    ∃ G : C(unitInterval × Y, boundedSelections F), restrictBoundedSelection A ∘ G = H ∧
      (∀ y, G (0, y) = f y) ∧ ∀ t y, dist (G (t, y)) (f y) = dist (H (t, y)) (H (0, y)) := by
  obtain ⟨S, hS, hdist⟩ := exists_optimal_boundedSelection_extensionOperator hclosed hconv hBall
  let G := S.comp ((f.comp ContinuousMap.snd).prodMk H)
  have hG (t : unitInterval) (y : Y) :
      dist (G (t, y)) (f y) = dist (H (t, y)) (H (0, y)) := by
    rw [hH y]
    exact hdist (f y) (H (t, y))
  refine ⟨G, funext fun p ↦ hS (f p.2) (H p), fun y ↦ dist_eq_zero.mp ?_, hG⟩
  rw [hG 0 y, dist_self]

/-- An exact closed-ball restriction map for bounded selections has the
homotopy lifting property with respect to every space. -/
theorem hasHomotopyLiftingProperty_restrictBoundedSelection_of_image_closedBall [CompleteSpace E]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) {A : Set X}
    (hBall : ∀ (c : boundedSelections F) (r : ℝ),
      restrictBoundedSelection A '' Metric.closedBall c r =
        Metric.closedBall (restrictBoundedSelection A c) r)
    (Y : Type*) [TopologicalSpace Y] :
    TauCeti.HasHomotopyLiftingProperty (restrictBoundedSelection (F := F) A) Y := by
  intro f H hH
  obtain ⟨G, hG, hG₀, _⟩ := exists_optimal_boundedSelection_homotopyLift hclosed hconv hBall f H hH
  exact ⟨G, hG, hG₀⟩

section Paracompact

variable [T2Space X] [ParacompactSpace X] [CompleteSpace E]

/-- With a fixed bounded reference selection, continuous families have
optimal extensions that retain compatible prescriptions. -/
theorem exists_optimal_boundedSelection_family_extend {F : X → Set E}
    (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) (c : boundedSelections F)
    {P : Type*} [TopologicalSpace P] [T2Space P] [ParacompactSpace P]
    (b : C(P, boundedSelections fun a : A ↦ F a.val))
    {B : Set P} (hB : IsClosed B) {g : C(B, boundedSelections F)}
    (hrestrict : ∀ p : B, restrictBoundedSelection A (g p) = b p.val)
    (hdist : ∀ p : B, dist (g p) c = dist (b p.val) (restrictBoundedSelection A c)) :
    ∃ f : C(P, boundedSelections F), (∀ p, restrictBoundedSelection A (f p) = b p) ∧
      (∀ p, dist (f p) c = dist (b p) (restrictBoundedSelection A c)) ∧ f.restrict B = g :=
  exists_optimal_boundedSelection_family_extend_of_image_closedBall hclosed hconv
    (restrictBoundedSelection_image_closedBall hF hclosed hconv hA) (ContinuousMap.const _ c)
    b hB hrestrict hdist

/-- The restriction map on bounded selections admits a continuous right
inverse preserving the distance from a prescribed reference selection. -/
theorem exists_optimal_boundedSelection_section {F : X → Set E}
    (hF : LowerHemicontinuous F) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) (c : boundedSelections F) :
    ∃ s : C(boundedSelections (fun a : A ↦ F a.val), boundedSelections F),
      Function.RightInverse s (restrictBoundedSelection A) ∧
      ∀ g, dist (s g) c = dist g (restrictBoundedSelection A c) := by
  obtain ⟨s, hs, hd, _⟩ := exists_optimal_boundedSelection_family_extend hF hclosed hconv hA c
    (ContinuousMap.id _) (B := ∅) isClosed_empty (g := ContinuousMap.const _ c)
    (fun p ↦ p.property.elim) (fun p ↦ p.property.elim)
  exact ⟨s, hs, hd⟩

end Paracompact

variable [CompleteSpace E]

/-- If bounded data extend continuously, one extension operator preserves
the norm and commutes with multiplication by real scalars. -/
theorem exists_normPreserving_homogeneous_bounded_extension_of_extension {A : Set X}
    (hExtend : ∀ g : A →ᵇ E, ∃ f : C(X, E), f.restrict A = g.toContinuousMap) :
    ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ := by
  let F (_ : X) : Set E := univ
  let c : boundedSelections F := ⟨0, fun _ ↦ mem_univ _⟩
  have hconv (x : X) : Convex ℝ (F x) := convex_univ
  obtain ⟨s, hs, hd⟩ := exists_optimal_boundedSelection_extensionOperator (F := F)
    (fun _ ↦ isClosed_univ) hconv (A := A)
    (restrictBoundedSelection_image_closedBall_of_extension hconv fun g ↦ by
      obtain ⟨f, hf⟩ := hExtend g.val
      exact ⟨f, fun _ ↦ mem_univ _, hf⟩)
  let datum (g : A →ᵇ E) : boundedSelections (fun a : A ↦ F a.val) :=
    ⟨g, fun _ ↦ mem_univ _⟩
  let S : C(A →ᵇ E, X →ᵇ E) :=
    ⟨fun g ↦ (s (c, datum g)).val, continuous_subtype_val.comp
      (s.continuous.comp (continuous_const.prodMk (continuous_id.subtype_mk _)))⟩
  let i := (ContinuousMap.id X).restrict A
  let T := BoundedContinuousFunction.compContinuousCLM E ℝ i
  have hTS (g : A →ᵇ E) : T (S g) = g := congrArg Subtype.val (hs c (datum g))
  have hSnorm (g : A →ᵇ E) : ‖S g‖ = ‖g‖ := by
    have h := hd c (datum g)
    change dist (S g) 0 = dist g ((0 : X →ᵇ E).domRestrict A) at h
    have hz : (0 : X →ᵇ E).domRestrict A = 0 := BoundedContinuousFunction.ext fun _ ↦ rfl
    simpa only [hz, dist_zero_right] using h
  let sphereSection : C(Metric.sphere (0 : A →ᵇ E) 1, X →ᵇ E) :=
    ⟨fun g ↦ S g.val, S.continuous.comp continuous_subtype_val⟩
  have hsphere (g : Metric.sphere (0 : A →ᵇ E) 1) :
      T (sphereSection g) = g.val ∧ ‖sphereSection g‖ ≤ 1 := by
    refine ⟨hTS g, ?_⟩
    change ‖S g.val‖ ≤ 1
    rw [hSnorm]
    exact (by simpa only [Metric.mem_sphere, dist_zero_right] using g.property : ‖g.val‖ = 1).le
  obtain ⟨R, hR, hhom, hnorm⟩ := exists_continuous_homogeneous_rightInverse_of_sphere_section
    T one_pos sphereSection hsphere
  refine ⟨R, hR, hhom, fun g ↦ le_antisymm (by simpa only [one_mul] using hnorm g) ?_⟩
  have h := BoundedContinuousFunction.norm_compContinuous_le (R g) i
  change ‖T (R g)‖ ≤ ‖R g‖ at h
  simpa only [hR g] using h

/-- Bounded Banach-valued functions on a closed subset of a paracompact
Hausdorff space admit a norm-preserving continuous homogeneous extension operator. -/
theorem exists_normPreserving_homogeneous_bounded_extension [T2Space X] [ParacompactSpace X]
    {A : Set X} (hA : IsClosed A) :
    ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ :=
  exists_normPreserving_homogeneous_bounded_extension_of_extension fun g ↦ by
    obtain ⟨f, _, hf⟩ := exists_continuous_selection_extend (F := fun _ : X ↦ (univ : Set E))
      LowerHemicontinuous.const (fun _ ↦ univ_nonempty) (fun _ ↦ isClosed_univ)
      (fun _ ↦ convex_univ) hA (g := g.toContinuousMap) (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩

/-- Collectionwise normality suffices for a norm-preserving continuous
homogeneous extension operator for any real Banach target. -/
theorem exists_normPreserving_homogeneous_bounded_extension_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) {A : Set X} (hA : IsClosed A) :
    ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ :=
  exists_normPreserving_homogeneous_bounded_extension_of_extension fun g ↦ by
    obtain ⟨f, _, hf⟩ := exists_selection_extend_compactOrWhole_of_collectionwiseNormal hX
      (F := fun _ : X ↦ (univ : Set E)) LowerHemicontinuous.const
      (fun _ ↦ univ_nonempty) (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl)
      hA (g := g.toContinuousMap) (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩

/-- In separable real Banach targets, normality suffices for a norm-preserving
continuous homogeneous extension operator. -/
theorem exists_normPreserving_homogeneous_bounded_extension_of_normalSpace
    [NormalSpace X] [SeparableSpace E] {A : Set X} (hA : IsClosed A) :
    ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
      (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ :=
  exists_normPreserving_homogeneous_bounded_extension_of_extension fun g ↦ by
    obtain ⟨f, _, hf⟩ := exists_selection_extend_compactOrWhole_of_separableSpace
      (F := fun _ : X ↦ (univ : Set E)) LowerHemicontinuous.const
      (fun _ ↦ univ_nonempty) (fun _ ↦ convex_univ) (fun _ ↦ Or.inr rfl)
      hA (g := g.toContinuousMap) (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩

/-- The collectionwise normal extension property of §3 can be stated using
one continuous homogeneous norm-preserving operator for each closed subset. -/
theorem collectionwiseNormal_iff_normPreserving_homogeneous_bounded_extensions
    {X : Type u} [TopologicalSpace X] : CollectionwiseNormalSpace X ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (A : Set X), IsClosed A →
        ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
          (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ := by
  refine ⟨fun hX E _ _ _ A hA ↦
    exists_normPreserving_homogeneous_bounded_extension_of_collectionwiseNormal hX hA, ?_⟩
  intro h
  apply collectionwiseNormal_of_boundedExtensions_lp
  intro ι A hA g
  obtain ⟨s, hs, _, _⟩ := h (ℓ¹(ι, ℝ)) A hA
  exact ⟨s g, hs g⟩

/-- Normality is equivalent to the same operator extension property with
the targets restricted to separable real Banach spaces. -/
theorem normalSpace_iff_normPreserving_homogeneous_bounded_extensions
    {X : Type u} [TopologicalSpace X] : NormalSpace X ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (A : Set X), IsClosed A →
        ∃ s : C(A →ᵇ E, X →ᵇ E), (∀ g, (s g).domRestrict A = g) ∧
          (∀ (t : ℝ) g, s (t • g) = t • s g) ∧ ∀ g, ‖s g‖ = ‖g‖ := by
  refine ⟨fun hX E _ _ _ _ A hA ↦ ?_, fun h ↦ ?_⟩
  · let : NormalSpace X := hX
    exact exists_normPreserving_homogeneous_bounded_extension_of_normalSpace hA
  · obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ℕ)
    let : SeparableSpace (ℓ¹(ℕ, ℝ)) := ⟨range b, countable_range b, hb⟩
    apply normalSpace_of_boundedExtensions_lpNat
    intro A hA g
    obtain ⟨s, hs, _, _⟩ := h (ℓ¹(ℕ, ℝ)) A hA
    exact ⟨s g, hs g⟩

end UWCommons.MichaelSelections
