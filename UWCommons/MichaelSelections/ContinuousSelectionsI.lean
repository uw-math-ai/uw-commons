module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Semicontinuity.Michael
public import PaperLib.Topology.FixedPoint.WuFixedPoint
public import UWCommons.MichaelSelections.PrescribedSelection

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Compactness.Paracompact

/-!
# Ernest Michael, *Continuous Selections. I*

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, <https://doi.org/10.2307/1969615>.

## Source scope

Before the prerequisites are developed, the principal source statement is the
following. For a (T_1) space (X), the following three conditions are equivalent.

* (X) is paracompact Hausdorff.
* For every real Banach space (E) and every lower semicontinuous
  correspondence (F : X → 2^E), if every F(x) is nonempty, closed and
  convex, there is a continuous (f : X → E) with f(x) ∈ F(x) for every x.
* For every open cover (U_i) of X, the correspondence
  x ↦ closure (convexHull ℝ {e_i | x ∈ U_i}) in ℓ¹(X, ℝ) has a continuous
  selection. The nonzero coordinates of that selection determine a locally
  finite open refinement of (U_i).

In the notation used below, the first two conditions are
`T2Space X ∧ ParacompactSpace X` and `HasClosedConvexSelections X`. The
cover test is implemented by `coverSimplex`, whose values are exactly those
closed convex hulls. Thus the declaration
`paracompactHausdorff_iff_hasClosedConvexSelections` records both directions
of the source theorem, while the unit-ball ℓ¹ specialization records the
bounded test used in its proof.

The retained part of Theorem 3.2″ is formalized with all quantifiers. It
contains the normal-space/paracompactness equivalence, its T₁
paracompact-Hausdorff specialization, the closed-unit-ball ℓ¹(X, ℝ) exact
selection test, the strict approximation test for every `0 < ε ≤ 1`, and the
open-lower-section convex selection test. The target-space parameter in the
selection predicates is independent of the domain universe through
`Type (max u v)`.

The declarations below state each implication with all hypotheses instead of
using an informal abbreviation for a correspondence. The compact-or-whole,
separable-fiber, cardinal-refinement, and ordinal variants are outside this
contribution.

The closed-subset extension in footnote 3 and Example 1.3* are part of the
formalized scope. If (A) is closed and (g : A → D) is continuous into a
nonempty closed convex subset (D) of a real Banach space, then (g) extends
to (X) with values in (D). More generally, replacing the fibers over (A)
by the prescribed singletons preserves lower hemicontinuity whenever the
original correspondence contains those values. Proposition 2.1 identifies
lower hemicontinuity with upper semicontinuity of the extended point-to-fiber
distance. Proposition 2.3 identifies the open hitting sets of a correspondence
and its pointwise closure. The closed-convex-hull reformulation in Proposition
2.6 is reused from the pinned library theorem and recorded only as derived
coverage.

The implementation reuses Mathlib's lower-hemicontinuous selection theorem,
PaperLib's lower-hemicontinuity stability results, and the prescribed-selection
theorem in the baseline module. New declarations supply the closed-set
replacement, the Banach extension, the metric characterization, the closed
convex-hull consequence, and the source equivalences. Generic operation
corollaries remain private implementation checks. The collectionwise,
separable-fiber, and ordinal variants are outside this retained scope.
-/

public section

open Set Filter Topology
open scoped ENNReal Pointwise BigOperators

namespace UWCommons.MichaelSelections

universe u v w

section ClosedConvexExtension

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Footnote 3 of *Continuous Selections. I*. A continuous map from a closed subset of a
paracompact Hausdorff space into a nonempty closed convex subset of a real Banach space
extends with the same codomain. -/
theorem exists_extension_to_closedConvex {D : Set E} (hD : IsClosed D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g := by
  let gE : C(A, E) := ⟨fun a ↦ (g a).val,
    continuous_subtype_val.comp g.continuous⟩
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend
    (F := fun _ : X ↦ D) LowerHemicontinuous.const (fun _ ↦ hne) (fun _ ↦ hD)
    (fun _ ↦ hconv) hA (g := gE) (fun a ↦ (g a).property)
  refine ⟨⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩, ContinuousMap.ext fun a ↦ ?_⟩
  exact Subtype.ext
    (DFunLike.congr_fun hfg a)

/-- The extension in footnote 3 can be taken in the closed convex hull of the original range
when the prescribed map has nonempty domain. -/
theorem exists_extension_range_subset_closedConvexHull {A : Set X} (hA : IsClosed A)
    (hne : A.Nonempty) (g : C(A, E)) :
    ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ closure (convexHull ℝ (range g)) := by
  let D := closure (convexHull ℝ (range g))
  have hD (a : A) : g a ∈ D := subset_closure (subset_convexHull ℝ _ (mem_range_self a))
  let gD : C(A, D) := ⟨fun a ↦ ⟨g a, hD a⟩, g.continuous.subtype_mk _⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf⟩ := exists_extension_to_closedConvex isClosed_closure ⟨g ⟨a, ha⟩, hD ⟨a, ha⟩⟩
    (convex_convexHull ℝ _).closure hA gD
  exact ⟨⟨fun x ↦ (f x).val, continuous_subtype_val.comp f.continuous⟩,
    ContinuousMap.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hf x),
    range_subset_iff.mpr fun x ↦ (f x).property⟩

end ClosedConvexExtension

/-- The closed convex selection property for Banach targets in universe `max u v`. -/
@[expose] def HasClosedConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The closed-subset extension property in Michael's Theorem 3.2″ and Example 1.3*.
The predicate is separated from the selection property so that the relative theorem can be
used directly by later applications. -/
@[expose] def HasClosedConvexSelectionExtensions (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
      ∀ {A : Set X}, IsClosed A → ∀ {g : C(A, E)}, (∀ a : A, g a ∈ F a.val) →
        ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g

/-- The closed-convex-hull form used in footnote 7 of *Continuous Selections. I*.
The closed convex selection property is equivalent to selection in the pointwise
closed convex hulls of arbitrary nonempty lower hemicontinuous fibers. -/
theorem hasClosedConvexSelections_iff_hasClosedConvexHullSelections
    {X : Type u} [TopologicalSpace X] :
    HasClosedConvexSelections.{u, v} X ↔
      ∀ (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          ∃ f : C(X, E), ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  constructor
  · intro select E _ _ _ F hF hne
    exact select E (fun x ↦ closure (convexHull ℝ (F x))) hF.convexHull.closure
      (fun x ↦ (hne x).convexHull.closure) (fun _ ↦ isClosed_closure)
      (fun x ↦ (convex_convexHull ℝ (F x)).closure)
  · intro select E _ _ _ F hF hne hclosed hconv
    obtain ⟨f, hf⟩ := select E F hF hne
    refine ⟨f, fun x ↦ ?_⟩
    simpa only [(hconv x).convexHull_eq, (hclosed x).closure_eq] using hf x

/-- Passing to the pointwise closures leaves all open hitting sets unchanged.
In particular the closure assertion of Proposition 2.3 has a converse. -/
theorem lowerHemicontinuous_closure_iff {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {F : X → Set E} : LowerHemicontinuous (fun x ↦ closure (F x)) ↔ LowerHemicontinuous F := by
  refine ⟨fun h ↦ lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr fun U hU ↦ ?_,
    LowerHemicontinuous.closure⟩
  simpa only [closure_inter_open_nonempty_iff hU] using
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp h U hU

private theorem infEDist_lt_iff_inter_eball_nonempty {E : Type*} [PseudoEMetricSpace E]
    {S : Set E} {y : E} {r : ℝ≥0∞} :
    Metric.infEDist y S < r ↔ (S ∩ Metric.eball y r).Nonempty := by
  simp only [Metric.infEDist_lt_iff, Set.Nonempty, mem_inter_iff, Metric.mem_eball, edist_comm y]

/-- Metric form of lower hemicontinuity (§2). A correspondence is lower
hemicontinuous exactly when the distance from each fixed target point to the
fiber is upper semicontinuous. Extended distance also handles empty fibers. -/
theorem lowerHemicontinuous_iff_upperSemicontinuous_infEDist {X E : Type*}
    [TopologicalSpace X] [PseudoEMetricSpace E] {F : X → Set E} :
    LowerHemicontinuous F ↔ ∀ y : E, UpperSemicontinuous (fun x ↦ Metric.infEDist y (F x)) := by
  have hball (y : E) (r : ℝ≥0∞) :
      (fun x ↦ Metric.infEDist y (F x)) ⁻¹' Iio r = {x | (F x ∩ Metric.eball y r).Nonempty} := by
    ext x
    exact infEDist_lt_iff_inter_eball_nonempty
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  refine ⟨fun h y ↦ upperSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [hball]
    exact h _ Metric.isOpen_eball
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨y, hyF, hyU⟩
    obtain ⟨r, hr, hrU⟩ := EMetric.isOpen_iff.mp hU y hyU
    have hopen : IsOpen {z | (F z ∩ Metric.eball y r).Nonempty} := by
      rw [← hball]
      exact (h y).isOpen_preimage r
    exact mem_of_superset (hopen.mem_nhds ⟨y, hyF, Metric.mem_eball_self hr⟩)
      fun _ hz ↦ hz.mono (inter_subset_inter_right _ hrU)

/-- For nonempty fibers, continuity of all fixed-point distances implies
lower hemicontinuity. Each open ball hits a fiber exactly where the
corresponding distance is less than the radius. -/
theorem lowerHemicontinuous_of_continuous_infDist {X E : Type*}
    [TopologicalSpace X] [PseudoMetricSpace E] {F : X → Set E}
    (hne : ∀ x, (F x).Nonempty) (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x))) :
    LowerHemicontinuous F := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hyF, hyU⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hyU
  have hx : Metric.infDist y (F x) < r := (Metric.infDist_zero_of_mem hyF).symm ▸ hr
  filter_upwards [(isOpen_lt (hd y) continuous_const).mem_nhds hx] with z hz
  obtain ⟨w, hw, hwy⟩ := (Metric.infDist_lt_iff (hne z)).mp hz
  exact ⟨w, hw, hrU (Metric.mem_ball.mpr (by rwa [dist_comm]))⟩

/-- Distance to a varying set is jointly continuous exactly when it is
continuous for every fixed center. The distance is 1-Lipschitz in the
center with the same bound for every fiber. -/
private theorem continuous_infDist_prod_iff {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {F : X → Set E} :
    Continuous (fun q : X × E ↦ Metric.infDist q.2 (F q.1)) ↔
      ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x)) := by
  constructor
  · intro h y
    exact h.comp (continuous_id.prodMk continuous_const)
  · intro hd
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hd' := (hd p.2).comp (continuous_fst : Continuous (Prod.fst : X × E → X))
    have hdist := Metric.tendsto_nhds.mp (hd'.continuousAt (x := p)).tendsto _ (half_pos hε)
    have hcenter := Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := p)).tendsto _
      (half_pos hε)
    filter_upwards [hdist, hcenter] with q hq hc
    change dist (Metric.infDist p.2 (F q.1)) (Metric.infDist p.2 (F p.1)) < ε / 2 at hq
    have hpoint : dist (Metric.infDist q.2 (F q.1)) (Metric.infDist p.2 (F q.1)) ≤ dist q.2 p.2 := by
      simpa only [NNReal.coe_one, one_mul] using (Metric.lipschitz_infDist_pt (F q.1)).dist_le_mul q.2 p.2
    exact (dist_triangle _ (Metric.infDist p.2 (F q.1)) _).trans_lt (by linarith)

section DistanceChoices

variable {Z X E : Type*} [TopologicalSpace Z] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable collection of continuous scores that are somewhere positive
at each point gives a locally finite partition subordinate to those tests.
The scores map the domain into a metrizable countable real power. -/
private theorem exists_partitionOfUnity_of_positive_scores
    {a : ℕ → Z → ℝ} (ha : ∀ n, Continuous (a n))
    (hpos : ∀ z, ∃ n, 0 < a n z) :
    ∃ ρ : PartitionOfUnity ℕ Z univ, ∀ n z, ρ n z ≠ 0 → 0 < a n z := by
  let A (z : Z) (n : ℕ) := a n z
  have hA : Continuous A := continuous_pi ha
  let U (n : ℕ) : Set (range A) := {v | 0 < v.val n}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const ((continuous_apply n).comp continuous_subtype_val)
  have hcover : (univ : Set (range A)) ⊆ ⋃ n, U n := by
    rintro ⟨_, z, rfl⟩ _
    obtain ⟨n, hn⟩ := hpos z
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  let q : Z → range A := fun z ↦ ⟨A z, mem_range_self z⟩
  have hq : Continuous q := hA.subtype_mk _
  let σ : PartitionOfUnity ℕ Z univ :=
    { toFun := fun n ↦ (ρ n).comp ⟨q, hq⟩
      locallyFinite' := ρ.locallyFinite.preimage_continuous hq
      nonneg' := fun n z ↦ ρ.nonneg n (q z)
      sum_eq_one' := fun z _ ↦ ρ.sum_eq_one (mem_univ (q z))
      sum_le_one' := fun z ↦ ρ.sum_le_one (q z) }
  refine ⟨σ, fun n z hz ↦ ?_⟩
  exact hρ n (subset_closure (show q z ∈ Function.support (ρ n) from hz))

/-- Let closed convex fibers in a real normed space be the pointwise
closures of a sequence of continuous selections. If the distance of a
continuous center to its fiber is continuous, one can select within any
continuous factor greater than one of the optimal distance. At positive
distance the bound is strict. At distance zero the selection equals the
center. The domain can be an arbitrary topological space. -/
private theorem exists_selection_dist_le_mul_infDist_of_dense_selections
    {F : Z → Set E} {s : ℕ → C(Z, E)}
    (hdense : ∀ z, closure (range fun n ↦ s n z) = F z)
    (hconv : ∀ z, Convex ℝ (F z)) (c : C(Z, E)) (k : C(Z, ℝ))
    (hk : ∀ z, 1 < k z) (hd : Continuous (fun z ↦ Metric.infDist (c z) (F z))) :
    ∃ f : C(Z, E), (∀ z, f z ∈ F z) ∧
      (∀ z, dist (f z) (c z) ≤ k z * Metric.infDist (c z) (F z)) ∧
      ∀ z, c z ∉ F z → dist (f z) (c z) < k z * Metric.infDist (c z) (F z) := by
  classical
  let r (z : Z) := k z * Metric.infDist (c z) (F z)
  have hr : Continuous r := k.continuous.mul hd
  have hclosed (z : Z) : IsClosed (F z) := hdense z ▸ isClosed_closure
  have hs (n : ℕ) (z : Z) : s n z ∈ F z := hdense z ▸ subset_closure (mem_range_self n)
  let W : Set Z := {z | 0 < r z}
  have hW : IsOpen W := isOpen_lt continuous_const hr
  have hWiff (z : Z) : z ∈ W ↔ c z ∉ F z := by
    have hpos : 0 < k z := zero_lt_one.trans (hk z)
    change 0 < k z * Metric.infDist (c z) (F z) ↔ c z ∉ F z
    rw [mul_pos_iff_of_pos_left hpos]
    exact ((hclosed z).notMem_iff_infDist_pos ⟨s 0 z, hs 0 z⟩).symm
  let score (n : ℕ) (z : W) := r z.val - dist (s n z.val) (c z.val)
  have hscont (n : ℕ) : Continuous (score n) :=
    (hr.sub ((s n).continuous.dist c.continuous)).comp continuous_subtype_val
  have hpositive (z : W) : ∃ n, 0 < score n z := by
    have hnot := (hWiff z.val).mp z.property
    have hpos := ((hclosed z.val).notMem_iff_infDist_pos ⟨s 0 z.val, hs 0 z.val⟩).mp hnot
    have hlt : Metric.infDist (c z.val) (F z.val) < r z.val := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (hk z.val) hpos
    obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff ⟨s 0 z.val, hs 0 z.val⟩).mp hlt
    rw [← hdense z.val, mem_closure_iff] at hy
    obtain ⟨_, hn, ⟨n, rfl⟩⟩ := hy (Metric.ball (c z.val) (r z.val)) Metric.isOpen_ball
      (Metric.mem_ball.mpr (by simpa only [dist_comm] using hdy))
    exact ⟨n, sub_pos.mpr (Metric.mem_ball.mp hn)⟩
  obtain ⟨ρ, hρ⟩ := exists_partitionOfUnity_of_positive_scores hscont hpositive
  let g (z : W) := ∑ᶠ n, ρ n z • s n z.val
  have hgcont : Continuous g :=
    ρ.continuous_finsum_smul fun n _ _ ↦ ((s n).continuous.comp continuous_subtype_val).continuousAt
  have hg (z : W) : g z ∈ F z.val ∩ Metric.ball (c z.val) (r z.val) :=
    ρ.finsum_smul_mem_convex (g := fun n (w : W) ↦ s n w.val) (mem_univ z)
      (fun n hn ↦ ⟨hs n z.val, Metric.mem_ball.mpr (sub_pos.mp (hρ n z hn))⟩)
      ((hconv z.val).inter (convex_ball _ _))
  let f (z : Z) := if hz : z ∈ W then g ⟨z, hz⟩ else c z
  have hf (z : Z) : f z ∈ F z ∧ dist (f z) (c z) ≤ r z := by
    by_cases hz : z ∈ W
    · rw [show f z = g ⟨z, hz⟩ from dite_eq_left hz]
      exact ⟨(hg ⟨z, hz⟩).1, (Metric.mem_ball.mp (hg ⟨z, hz⟩).2).le⟩
    · have hmem : c z ∈ F z := not_not.mp ((hWiff z).not.mp hz)
      rw [show f z = c z from dite_eq_right hz]
      exact ⟨hmem, by simp [r, Metric.infDist_zero_of_mem hmem]⟩
  have hfcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ W
    · have hh : ContinuousOn f W := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hgcont.congr fun w ↦ by
          change g w = f w.val
          exact (show f w.val = g w from dite_eq_left w.property).symm
      exact hh.continuousAt (hW.mem_nhds hz)
    · have hmem : c z ∈ F z := not_not.mp ((hWiff z).not.mp hz)
      have hrz : r z = 0 := by simp [r, Metric.infDist_zero_of_mem hmem]
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hnear := Metric.tendsto_nhds.mp (c.continuous.continuousAt (x := z)).tendsto
        (ε / 2) (half_pos hε)
      have hsmall : ∀ᶠ w in 𝓝 z, r w < ε / 2 :=
        hr.continuousAt.eventually (isOpen_Iio.mem_nhds (hrz.symm ▸ half_pos hε))
      filter_upwards [hnear, hsmall] with w hw hwr
      rw [show f z = c z from dite_eq_right hz]
      exact (dist_triangle (f w) (c w) (c z)).trans_lt
        (by linarith [(hf w).2])
  refine ⟨⟨f, hfcont⟩, fun z ↦ (hf z).1, fun z ↦ (hf z).2, fun z hz ↦ ?_⟩
  have hzW : z ∈ W := (hWiff z).mpr hz
  change dist (f z) (c z) < r z
  rw [show f z = g ⟨z, hzW⟩ from dite_eq_left hzW]
  exact Metric.mem_ball.mp (hg ⟨z, hzW⟩).2

omit [NormedSpace ℝ E] in
/-- Approximate nearest-point rules with factors arbitrarily close to one
force joint continuity of the distance. This direction does not require
convexity, closedness, or any countability hypothesis on the fibers. -/
private theorem continuous_infDist_prod_of_approxNearest {F : X → Set E}
    (h : ∀ k : ℝ, 1 < k → ∃ r : C(X × E, E),
      ∀ p, r p ∈ F p.1 ∧ dist (r p) p.2 ≤ k * Metric.infDist p.2 (F p.1)) :
    Continuous (fun p : X × E ↦ Metric.infDist p.2 (F p.1)) := by
  let factor (n : ℕ) : ℝ := 1 + 1 / (↑n + 1)
  have hfactor (n : ℕ) : 1 < factor n :=
    lt_add_of_pos_right _ (div_pos one_pos (by positivity))
  choose r hr using fun n ↦ h (factor n) (hfactor n)
  have hlim (b : ℝ) : Tendsto (fun n ↦ factor n * b) atTop (𝓝 b) := by
    simpa only [factor, add_zero, one_mul] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) |>.mul_const b
  let d (p : X × E) := Metric.infDist p.2 (F p.1)
  let displacement (n : ℕ) (p : X × E) := dist (r n p) p.2
  have hcont (n : ℕ) : Continuous (displacement n) := (r n).continuous.dist continuous_snd
  have hlower (n : ℕ) (p : X × E) : d p ≤ displacement n p := by
    simpa only [displacement, dist_comm] using
      (Metric.infDist_le_dist_of_mem (hr n p).1 : d p ≤ dist p.2 (r n p))
  change Continuous d
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := ((tendsto_order.mp (hlim a)).2 (d p) ha).exists
    have hopen := isOpen_lt (continuous_const (y := factor n * a)) (hcont n)
    have hp : factor n * a < displacement n p := hn.trans_le (hlower n p)
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact lt_of_mul_lt_mul_left (hq.trans_le (hr n q).2) (zero_le_one.trans (hfactor n).le)
  · intro b hb
    obtain ⟨n, hn⟩ := ((tendsto_order.mp (hlim (d p))).2 b hb).exists
    have hopen := isOpen_lt (hcont n) (continuous_const (y := b))
    have hp : displacement n p < b := ((hr n p).2).trans_lt hn
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (hlower n q).trans_lt hq

/-- Joint continuity of distance to closed convex fibers is characterized
by continuous approximate nearest-point selections for every factor
strictly greater than one, provided a countable sequence of continuous
selections is dense in every fiber. Every such rule fixes points of the
graph. -/
private theorem continuous_infDist_prod_iff_exists_approxNearest_of_dense_selections
    {F : X → Set E} {s : ℕ → C(X, E)}
    (hdense : ∀ x, closure (range fun n ↦ s n x) = F x)
    (hconv : ∀ x, Convex ℝ (F x)) :
    Continuous (fun p : X × E ↦ Metric.infDist p.2 (F p.1)) ↔
      ∀ k : ℝ, 1 < k → ∃ r : C(X × E, E),
        ∀ p, r p ∈ F p.1 ∧ dist (r p) p.2 ≤ k * Metric.infDist p.2 (F p.1) := by
  constructor
  · intro hd k hk
    let s' (n : ℕ) : C(X × E, E) := (s n).comp ⟨Prod.fst, continuous_fst⟩
    obtain ⟨r, hr, hdist, _⟩ := exists_selection_dist_le_mul_infDist_of_dense_selections
      (s := s') (fun p ↦ hdense p.1) (fun p ↦ hconv p.1)
      ⟨Prod.snd, continuous_snd⟩ (ContinuousMap.const _ k) (fun _ ↦ hk) hd
    exact ⟨r, fun p ↦ ⟨hr p, hdist p⟩⟩
  · exact continuous_infDist_prod_of_approxNearest

end DistanceChoices

section ConvexHull

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {U : ι → Set X} (a : ι → E)

/-- The convex hull of the vertices active at a point has open lower sections:
a finite convex combination remains available wherever its vertices do. -/
private theorem hasOpenLowerSections_convexHull (hU : ∀ i, IsOpen (U i)) :
    HasOpenLowerSections (fun x : X ↦ convexHull ℝ (a '' {i | x ∈ U i})) := by
  classical
  rw [hasOpenLowerSections_iff_isOpen]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change y ∈ convexHull ℝ (a '' {i | x ∈ U i}) at hx
  obtain ⟨κ, _, w, p, hw, hs, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose i hix hi using hp
  have h := Filter.eventually_all.mpr
    (fun j : κ ↦ (hU (i j)).mem_nhds (hix j))
  filter_upwards [h] with z hz
  change (∑ j, w j • p j) ∈ convexHull ℝ (a '' {i | z ∈ U i})
  exact mem_convexHull_of_exists_fintype w p hw hs (fun j ↦ ⟨i j, hz j, hi j⟩) rfl

end ConvexHull

section IndexedDenseFamilies

open scoped lp
open Cardinal

/-- For an infinite index type, the ℓ¹ space has a dense family indexed
by that type. Finite rational combinations of coordinate vectors suffice. -/
private theorem exists_denseRange_lpOne {ι : Type v} [Infinite ι] :
    ∃ b : ι → ℓ¹(ι, ℝ), DenseRange b := by
  classical
  let vector (p : ι × ℚ) : ℓ¹(ι, ℝ) := lp.single 1 p.1 (p.2 : ℝ)
  let assemble (s : List (ι × ℚ)) : ℓ¹(ι, ℝ) := (s.map vector).sum
  let A : AddSubmonoid (ℓ¹(ι, ℝ)) := {
    carrier := range assemble
    zero_mem' := ⟨[], rfl⟩
    add_mem' := by
      rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s ++ t, by simp [assemble]⟩ }
  have hsingle (i : ι) (r : ℝ) : lp.single 1 i r ∈ A.topologicalClosure := by
    have hs : Continuous (lp.single (E := fun _ : ι ↦ ℝ) 1 i) :=
      (lp.isometry_single i).continuous
    apply closure_mono _ (image_closure_subset_closure_image hs
      ⟨r, Rat.denseRange_cast r, rfl⟩)
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨[(i, q)], by simp [assemble, vector]⟩
  have hd : DenseRange assemble := fun z ↦
    isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) z)
      (.of_forall fun s ↦ A.topologicalClosure.sum_mem fun i _ ↦ hsingle i (z i))
  have hcard : #(List (ι × ℚ)) = #ι := by
    rw [mk_list_eq_mk, mk_prod, lift_uzero, mk_eq_aleph0 ℚ, lift_aleph0,
      mul_aleph0_eq (aleph0_le_mk ι)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨assemble ∘ e.symm, by rwa [denseRange_iff_closure_range, range_comp, e.symm.range_eq_univ,
    image_univ, ← denseRange_iff_closure_range]⟩

end IndexedDenseFamilies

/-- Footnote 7 of *Continuous Selections. I*. A lower hemicontinuous
correspondence into a Banach space has a continuous map taking values in
the closed convex hulls of its nonempty fibers on a paracompact Hausdorff
domain. The original fibers can be arbitrary nonempty subsets. -/
theorem exists_selection_in_closedConvexHull {X E : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) :
    ∃ f : C(X, E), ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  obtain ⟨f, hfc, hf⟩ := hF.convexHull.closure.exists_continuous_selection
    (fun x ↦ (hne x).convexHull.mono subset_closure)
    (fun x ↦ (convex_convexHull ℝ (F x)).closure) (fun _ ↦ isClosed_closure)
  exact ⟨⟨f, hfc⟩, hf⟩

section Paracompact

variable {X : Type u} [TopologicalSpace X]

open scoped lp

private noncomputable def vertex {ι : Type*} (i : ι) : ℓ¹(ι, ℝ) := by
  classical
  exact lp.single 1 i 1

private noncomputable def coverSimplex {ι : Type*} (U : ι → Set X) (x : X) : Set (ℓ¹(ι, ℝ)) :=
  closure (convexHull ℝ (vertex '' {i | x ∈ U i}))

private theorem coverSimplex_lowerHemicontinuous {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) : LowerHemicontinuous (coverSimplex U) :=
  (hasOpenLowerSections_convexHull vertex hU).lowerHemicontinuous.closure

omit [TopologicalSpace X] in
private theorem coverSimplex_nonempty {ι : Type*} {U : ι → Set X}
    (hU : ⋃ i, U i = univ) (x : X) : (coverSimplex U x).Nonempty := by
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hU x
  exact ⟨vertex i, subset_closure (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)⟩

omit [TopologicalSpace X] in
private theorem coverSimplex_subset_closedBall {ι : Type*} (U : ι → Set X) (x : X) :
    coverSimplex U x ⊆ Metric.closedBall 0 1 := by
  classical
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall 0 1)
  rintro _ ⟨i, _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ)‖ ≤ 1
  rw [lp.norm_single (by norm_num)]
  exact le_of_eq (norm_one)

omit [TopologicalSpace X] in
private theorem coverSimplex_isCompact {ι : Type*} {U : ι → Set X} {x : X}
    (h : {i | x ∈ U i}.Finite) : IsCompact (coverSimplex U x) :=
  ((h.image vertex).isCompact_convexHull ℝ).closure

omit [TopologicalSpace X] in
private theorem coverSimplex_total {ι : Type*} {U : ι → Set X} {x : X} {z : ℓ¹(ι, ℝ)}
    (hz : z ∈ coverSimplex U x) : lp.tsumCLM ℝ ι ℝ z = 1 := by
  classical
  let L := lp.tsumCLM ℝ ι ℝ
  change z ∈ L ⁻¹' {1}
  apply closure_minimal _ (isClosed_singleton.preimage L.continuous) hz
  apply convexHull_min _ ((convex_singleton (1 : ℝ)).linear_preimage L.toLinearMap)
  rintro _ ⟨i, -, rfl⟩
  change (∑' j, vertex i j) = 1
  rw [tsum_eq_single i]
  · exact lp.single_apply_self 1 i 1
  · intro j hj
    exact lp.single_apply_ne 1 i 1 hj

omit [TopologicalSpace X] in
private theorem coverSimplex_apply_eq_zero {ι : Type*} {U : ι → Set X} {x : X}
    {z : ℓ¹(ι, ℝ)} (hz : z ∈ coverSimplex U x) {i : ι} (hi : x ∉ U i) :
    z i = 0 := by
  classical
  let L := lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i
  change z ∈ L ⁻¹' {0}
  apply closure_minimal _ (isClosed_singleton.preimage L.continuous) hz
  apply convexHull_min _ ((convex_singleton (0 : ℝ)).linear_preimage L.toLinearMap)
  rintro _ ⟨j, hj, rfl⟩
  change vertex j i = 0
  exact lp.single_apply_ne 1 j 1 (fun hij ↦ hi (hij ▸ hj))

/-- A selection in the simplex of an open cover gives a locally finite refinement. -/
private theorem locallyFinite_refinement_of_coverSimplex_selection {ι : Type*}
    {U : ι → Set X} {f : C(X, ℓ¹(ι, ℝ))} (hf : ∀ x, f x ∈ coverSimplex U x) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  let S : Set (ℓ¹(ι, ℝ)) := {z | lp.tsumCLM ℝ ι ℝ z = 1}
  let g : X → S := fun x ↦ ⟨f x, coverSimplex_total (hf x)⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  let W : ι → Set S := fun i ↦ {z | (z : ℓ¹(ι, ℝ)) i ≠ 0}
  have hWo (i : ι) : IsOpen (W i) := by
    let L := lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i
    exact isOpen_ne.preimage (L.continuous.comp continuous_subtype_val)
  have hWc : ⋃ i, W i = univ := by
    rw [iUnion_eq_univ_iff]
    intro z
    by_contra! hz
    have hz0 : (z : ℓ¹(ι, ℝ)) = 0 := by
      ext i
      simpa [W] using hz i
    have hz1 := z.property
    change lp.tsumCLM ℝ ι ℝ z.val = 1 at hz1
    rw [hz0, map_zero] at hz1
    exact zero_ne_one hz1
  obtain ⟨V, hVo, hVc, hVf, hVW⟩ := precise_refinement W hWo hWc
  refine ⟨fun i ↦ g ⁻¹' V i, fun i ↦ (hVo i).preimage hg, ?_, hVf.preimage_continuous hg, ?_⟩
  · rw [← preimage_iUnion, hVc, preimage_univ]
  · intro i x hx
    by_contra h
    exact hVW i hx (coverSimplex_apply_eq_zero (hf x) h)

/-- Only finitely many coordinates of an ℓ¹ vector can have norm at least a
given positive threshold. -/
private theorem finite_large_lpOne_coordinates {ι : Type*} (z : ℓ¹(ι, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ ‖z i‖}.Finite := by
  have hs := (lp.memℓp z).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  have ht : Tendsto (fun i ↦ ‖z i‖) cofinite (𝓝 0) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hs.tendsto_cofinite_zero
  simpa [not_lt] using ht.eventually_lt_const hε

omit [TopologicalSpace X] in
/-- A finite set carrying at least half of the approximate selection's
norm must meet the active labels. A disjoint support on these coordinates
would put the approximate selection at distance at least one. -/
private theorem exists_active_of_half_mass {ι : Type*} {U : ι → Set X} {x : X}
    {w z : ℓ¹(ι, ℝ)} (hz : z ∈ coverSimplex U x) (hd : dist w z < 1)
    {s : Finset ι} (hs : ‖w‖ ≤ 2 * ∑ i ∈ s, ‖w i‖) :
    ∃ i ∈ s, x ∈ U i := by
  classical
  by_contra! h
  have norm_eq_sum (f : ℓ¹(ι, ℝ)) : ‖f‖ = ∑' i, ‖f i‖ :=
    (lp.hasSum_norm_one f).tsum_eq.symm
  have summable_norm (f : ℓ¹(ι, ℝ)) : Summable (fun i ↦ ‖f i‖) :=
    (lp.hasSum_norm_one f).summable
  let t : Set ι := (↑s : Set ι)ᶜ
  have htotal : ∑' i, z i = 1 := coverSimplex_total hz
  have hzsum := (lp.memℓp z).summable_of_one
  have hzfin : ∑ i ∈ s, z i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ coverSimplex_apply_eq_zero hz (h i hi)
  have hzt : ∑' i : t, z i = 1 := by
    rw [← hzsum.sum_add_tsum_subtype_compl s, hzfin, zero_add] at htotal
    exact htotal
  have hw := (summable_norm w).sum_add_tsum_subtype_compl s
  rw [← norm_eq_sum w] at hw
  have hwd := (summable_norm (w - z)).sum_add_tsum_subtype_compl s
  have hfin : (∑ i ∈ s, ‖(w - z) i‖) = ∑ i ∈ s, ‖w i‖ :=
    Finset.sum_congr rfl fun i hi ↦ by
      change ‖w i - z i‖ = ‖w i‖
      rw [coverSimplex_apply_eq_zero hz (h i hi), sub_zero]
  rw [← norm_eq_sum (w - z), ← dist_eq_norm, hfin] at hwd
  have hwsub : Summable (fun i : t ↦ ‖w i‖) := (summable_norm w).subtype _
  have hzsub : Summable (fun i : t ↦ z i) := hzsum.subtype _
  have htail : (∑' i : t, (z i - ‖w i‖)) ≤ (∑' i : t, ‖(w - z) i‖) := by
    refine (hzsub.sub hwsub).tsum_le_tsum (fun i ↦ ?_) ((summable_norm (w - z)).subtype _)
    calc
      z i - ‖w i‖ ≤ ‖z i‖ - ‖w i‖ := sub_le_sub_right (le_abs_self _) _
      _ ≤ ‖(w - z) i‖ := by
        change _ ≤ ‖w i - z i‖
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
  rw [hzsub.tsum_sub hwsub, hzt] at htail
  change (∑ i ∈ s, ‖w i‖) + (∑' i : t, ‖w i‖) = ‖w‖ at hw
  change (∑ i ∈ s, ‖w i‖) + (∑' i : t, ‖(w - z) i‖) = dist w z at hwd
  linarith

/-- A simplex approximation of error strictly less than one recovers a
locally finite refinement with the same index set as the original cover.
The pullback from the metric space of nonzero vectors gives a finite list
of candidate labels locally, and the half-mass estimate finds an active one. -/
private theorem locallyFinite_refinement_of_coverSimplex_approximation
    {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {f : C(X, ℓ¹(ι, ℝ))}
    (hf : ∀ x, ∃ z ∈ coverSimplex U x, dist (f x) z < 1) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  classical
  have hne (x : X) : f x ≠ 0 := by
    intro heq
    obtain ⟨z, hz, hd⟩ := hf x
    rw [heq, dist_zero_left] at hd
    have hmass : ‖lp.tsumCLM ℝ ι ℝ z‖ ≤ ‖z‖ := lp.norm_tsum_le z
    rw [coverSimplex_total hz, norm_one] at hmass
    exact hd.not_ge hmass
  let S : Set (ℓ¹(ι, ℝ)) := {w | w ≠ 0}
  let g : X → S := fun x ↦ ⟨f x, hne x⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  let W (s : Finset ι) : Set S := {w | ‖(w : ℓ¹(ι, ℝ))‖ < 2 * ∑ i ∈ s, ‖w.val i‖}
  have hWo (s : Finset ι) : IsOpen (W s) := isOpen_lt continuous_subtype_val.norm
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i).continuous.comp continuous_subtype_val).norm))
  have hWc : ⋃ s, W s = univ := by
    rw [iUnion_eq_univ_iff]
    intro w
    have hpos : 0 < ‖w.val‖ := norm_pos_iff.mpr w.property
    have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖w.val i‖) atTop (𝓝 ‖w.val‖) :=
      lp.hasSum_norm_one w.val
    exact ((tendsto_order.mp (hsum.const_mul 2)).1 _ (by linarith)).exists
  obtain ⟨R, hRo, hRc, hRf, hRW⟩ := precise_refinement W hWo hWc
  let A (s : Finset ι) : Set X := g ⁻¹' R s
  have hAf : LocallyFinite A := hRf.preimage_continuous hg
  let V (i : ι) : Set X := U i ∩ ⋃ s : {s : Finset ι // i ∈ s}, A s
  refine ⟨V, fun i ↦ (hU i).inter (isOpen_iUnion fun s ↦ (hRo s).preimage hg),
    iUnion_eq_univ_iff.mpr fun x ↦ ?_, ?_, fun _ ↦ inter_subset_left⟩
  · obtain ⟨s, hs⟩ := iUnion_eq_univ_iff.mp hRc (g x)
    have hhalf : ‖f x‖ < 2 * ∑ i ∈ s, ‖f x i‖ := hRW s hs
    obtain ⟨z, hz, hd⟩ := hf x
    obtain ⟨i, hi, hxi⟩ := exists_active_of_half_mass hz hd hhalf.le
    exact ⟨i, hxi, mem_iUnion_of_mem ⟨s, hi⟩ hs⟩
  · intro x
    obtain ⟨N, hN, hfin⟩ := hAf x
    refine ⟨N, hN, (hfin.biUnion (t := fun s ↦ (↑s : Set ι)) fun s _ ↦
      s.finite_toSet).subset ?_⟩
    rintro i ⟨y, ⟨_, hy⟩, hyN⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨s.val, ⟨y, hs, hyN⟩, s.property⟩

private theorem paracompactSpace_of_coverSimplex_selections
    (select : ∀ U : X → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x) : ParacompactSpace X where
  locallyFinite_refinement ι U hU hUc := by
    choose i hi using iUnion_eq_univ_iff.mp hUc
    let W : X → Set X := U ∘ i
    have hWc : ⋃ x, W x = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hi x⟩
    obtain ⟨f, hf⟩ := select W (fun x ↦ hU (i x)) hWc
    obtain ⟨V, hVo, hVc, hVf, hVU⟩ := locallyFinite_refinement_of_coverSimplex_selection hf
    exact ⟨X, V, hVo, hVc, hVf, fun x ↦ ⟨i x, hVU x⟩⟩

private theorem normalSpace_of_coverSimplex_approximations {ι : Type*} {ε : ℝ} (hε : ε ≤ 1)
    (hι : Nontrivial X → Nontrivial ι)
    (select : ∀ U : ι → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      (∀ x, {i | x ∈ U i}.Finite) →
      ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ coverSimplex U x, dist (f x) z < ε) :
    NormalSpace X where
  normal A B hA hB hAB := by
    classical
    rcases A.eq_empty_or_nonempty with rfl | ⟨xA, hxA⟩
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨xB, hxB⟩
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
    have hne : xA ≠ xB := fun h ↦ disjoint_left.mp hAB hxA (h.symm ▸ hxB)
    have hnontriv := hι ⟨xA, xB, hne⟩
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    let U (i : ι) : Set X := if i = a then Bᶜ else if i = b then Aᶜ else ∅
    have hU (i : ι) : IsOpen (U i) := by
      by_cases hi : i = a
      · simpa only [U, ite_eq_left hi] using hB.isOpen_compl
      · by_cases hi' : i = b
        · simpa only [U, ite_eq_right hi, ite_eq_left hi'] using hA.isOpen_compl
        · simp [U, hi, hi']
    have hUc : ⋃ i, U i = univ := by
      rw [iUnion_eq_univ_iff]
      intro x
      by_cases hx : x ∈ A
      · exact ⟨a, by simpa [U] using (disjoint_left.mp hAB hx : x ∉ B)⟩
      · exact ⟨b, by simpa [U, hab.symm] using hx⟩
    have hUf (x : X) : {i | x ∈ U i}.Finite := by
      refine (finite_singleton a |>.union (finite_singleton b)).subset fun i hi ↦ ?_
      by_cases ha : i = a
      · exact Or.inl ha
      · have hb : i = b ∧ x ∉ A := by simpa [U, ha] using show x ∈ U i from hi
        exact Or.inr hb.1
    obtain ⟨f, hf⟩ := select U hU hUc hUf
    let e := lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 a - lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 b
    let g : X → ℝ := e ∘ f
    have hg : Continuous g := e.continuous.comp f.continuous
    have hvalue {x : X} {i : ι} {z : ℓ¹(ι, ℝ)} (hz : z ∈ coverSimplex U x)
        (hi : ∀ j ≠ i, x ∉ U j) : z i = 1 := by
      have htotal := coverSimplex_total hz
      change (∑' j, z j) = 1 at htotal
      rw [tsum_eq_single i] at htotal
      · exact htotal
      · exact fun j hj ↦ coverSimplex_apply_eq_zero hz (hi j hj)
    have hgNear (x : X) : ∃ z ∈ coverSimplex U x, |g x - (z a - z b)| < 1 := by
      obtain ⟨z, hz, hd⟩ := hf x
      have hsum : |(f x - z) a| + |(f x - z) b| ≤ ‖f x - z‖ := by
        simpa [hab] using lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) (f x - z) {a, b}
      refine ⟨z, hz, lt_of_le_of_lt ?_ ((dist_eq_norm (f x) z ▸ hd).trans_le hε)⟩
      change |(f x a - f x b) - (z a - z b)| ≤ ‖f x - z‖
      rw [show f x a - f x b - (z a - z b) = (f x a - z a) - (f x b - z b) by ring]
      exact (abs_sub _ _).trans hsum
    refine ⟨g ⁻¹' Ioi 0, g ⁻¹' Iio 0, isOpen_Ioi.preimage hg,
      isOpen_Iio.preimage hg, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hd⟩ := hgNear x
      have haValue : z a = 1 := hvalue hz fun j hj ↦ by
        by_cases h : j = b
        · simp [U, h, hab.symm, hx]
        · simp [U, hj, h]
      have hbValue : z b = 0 := coverSimplex_apply_eq_zero hz (by simp [U, hab.symm, hx])
      rw [haValue, hbValue, sub_zero, abs_sub_comm] at hd
      change 0 < g x
      linarith [lt_of_abs_lt hd]
    · intro x hx
      obtain ⟨z, hz, hd⟩ := hgNear x
      have hbValue : z b = 1 := hvalue hz fun j hj ↦ by
        by_cases h : j = a
        · simp [U, h, hx]
        · simp [U, hj, h]
      have haValue : z a = 0 := coverSimplex_apply_eq_zero hz (by simp [U, hx])
      rw [haValue, hbValue] at hd
      change g x < 0
      linarith [lt_of_abs_lt hd]
    · exact disjoint_left.mpr fun _ hx hy ↦ (not_lt_of_gt hx) hy

private theorem normalSpace_of_coverSimplex_selections
    (select : ∀ U : X → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x) : NormalSpace X :=
  normalSpace_of_coverSimplex_approximations le_rfl id fun U hU hUc _ ↦ by
    obtain ⟨f, hf⟩ := select U hU hUc
    exact ⟨f, fun x ↦ ⟨f x, hf x, by simp⟩⟩

/-- The bounded approximate selection test for covers of a fixed infinite
cardinality. A dense family of that cardinality suffices in the forward
implication. The converse uses the simplex of each open cover. -/
private theorem coverSimplex_selections_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u, v} X) (U : X → Set X) (hU : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x := by
  let e : ULift.{v} (ℓ¹(X, ℝ)) ≃L[ℝ] ℓ¹(X, ℝ) := ContinuousLinearEquiv.ulift
  let G : X → Set (ULift.{v} (ℓ¹(X, ℝ))) := fun x ↦ e.symm '' coverSimplex U x
  have hG : LowerHemicontinuous G := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro V hV
    have hV' : IsOpen (e '' V) := e.toHomeomorph.isOpen_image.mpr hV
    have hC := coverSimplex_lowerHemicontinuous (U := U) hU
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hC
    have heq : {x | (G x ∩ V).Nonempty} =
        {x | (coverSimplex U x ∩ e '' V).Nonempty} := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, hzy⟩, hy⟩
        exact ⟨z, hz, y, hy, by simpa using congrArg e hzy.symm⟩
      · rintro ⟨z, hz, y, hy, hzy⟩
        exact ⟨y, ⟨z, hz, by simpa using congrArg e.symm hzy.symm⟩, hy⟩
    rw [heq]
    exact hC (e '' V) hV'
  have hGne (x : X) : (G x).Nonempty := (coverSimplex_nonempty hUc x).image e.symm
  have hGclosed (x : X) : IsClosed (G x) := by
    change IsClosed (e.symm '' coverSimplex U x)
    exact e.symm.toHomeomorph.isClosed_image.mpr isClosed_closure
  have hGconv (x : X) : Convex ℝ (G x) := by
    change Convex ℝ (e.symm '' coverSimplex U x)
    exact (convex_convexHull ℝ _).closure.linear_image e.symm.toLinearMap
  obtain ⟨f, hf⟩ := h (ULift (ℓ¹(X, ℝ))) G hG hGne hGclosed hGconv
  refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, ?_⟩
  intro x
  obtain ⟨z, hz, hzf⟩ := hf x
  have hEq : e (f x) = z := by
    simpa [G] using (congrArg e hzf).symm
  simpa [hEq] using hz

/-- The converse in Michael's Theorem 3.2″. The tests needed for this direction
are the closed convex hulls of the active unit vectors of open covers. -/
private theorem paracompactSpace_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u, v} X) : ParacompactSpace X :=
  paracompactSpace_of_coverSimplex_selections (coverSimplex_selections_of_hasClosedConvexSelections h)

/-- The closed convex selection property separates arbitrary disjoint closed pairs. -/
private theorem normalSpace_of_hasClosedConvexSelections (h : HasClosedConvexSelections.{u, v} X) :
    NormalSpace X :=
  normalSpace_of_coverSimplex_selections (coverSimplex_selections_of_hasClosedConvexSelections h)

/-- The closed convex selection property characterizes the simultaneous
covering and separation properties on an arbitrary topological space. -/
theorem paracompactNormal_iff_hasClosedConvexSelections :
    NormalSpace X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u, v} X := by
  constructor
  · rintro ⟨hX, hpc⟩ E _ _ _ F hF hne hclosed hconv
    let : NormalSpace X := hX
    let : ParacompactSpace X := hpc
    obtain ⟨g, hg, hmem⟩ := hF.exists_continuous_selection hne hconv hclosed
    exact ⟨⟨g, hg⟩, hmem⟩
  · intro h
    exact ⟨normalSpace_of_hasClosedConvexSelections h, paracompactSpace_of_hasClosedConvexSelections h⟩

/-- Michael's Theorem 3.2″ for a $T_1$ space. The separation condition is explicit
because Mathlib's `ParacompactSpace` only asserts the covering property. -/
theorem paracompactHausdorff_iff_hasClosedConvexSelections [T1Space X] :
    T2Space X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u, v} X := by
  rw [← paracompactNormal_iff_hasClosedConvexSelections]
  exact ⟨fun ⟨_, hpc⟩ ↦ ⟨inferInstance, hpc⟩, fun ⟨_, hpc⟩ ↦ ⟨inferInstance, hpc⟩⟩

/-- The equivalence in Theorem 3.2″ already holds when the target is only
ℓ¹ indexed by the domain and the fibers lie in the closed unit ball. -/
theorem paracompactHausdorff_iff_hasClosedConvexSelections_unitBall_lp [T1Space X] :
    T2Space X ∧ ParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro h F hF hne hclosed hconv _
    exact paracompactHausdorff_iff_hasClosedConvexSelections.mp h _ F hF hne hclosed hconv
  · intro h
    have select (U : X → Set X) (hU : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :=
      h (coverSimplex U) (coverSimplex_lowerHemicontinuous hU) (coverSimplex_nonempty hUc)
        (fun _ ↦ isClosed_closure) (fun _ ↦ (convex_convexHull _ _).closure)
        (coverSimplex_subset_closedBall U)
    let : NormalSpace X := normalSpace_of_coverSimplex_selections select
    exact ⟨inferInstance, paracompactSpace_of_coverSimplex_selections select⟩

/-- A single positive tolerance of at most `1` suffices in the bounded
simplex test for Michael's Theorem 3.2″. -/
theorem paracompactNormal_iff_hasClosedConvexApproxSelections_unitBall_lp
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1) :
    NormalSpace X ∧ ParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
        ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  constructor
  · intro h F hF hne hclosed hconv _
    obtain ⟨f, hf⟩ := (paracompactNormal_iff_hasClosedConvexSelections.mp h)
      _ F hF hne hclosed hconv
    exact ⟨f, fun x ↦ ⟨f x, hf x, by simpa using hε₀⟩⟩
  · intro h
    have select (U : X → Set X) (hU : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :=
      h (coverSimplex U) (coverSimplex_lowerHemicontinuous hU) (coverSimplex_nonempty hUc)
        (fun _ ↦ isClosed_closure) (fun _ ↦ (convex_convexHull _ _).closure)
        (coverSimplex_subset_closedBall U)
    refine ⟨normalSpace_of_coverSimplex_approximations hε id (fun U hU hUc _ ↦ select U hU hUc),
      ⟨?_⟩⟩
    intro ι U hU hUc
    choose i hi using iUnion_eq_univ_iff.mp hUc
    let W : X → Set X := U ∘ i
    have hWo (x : X) : IsOpen (W x) := hU (i x)
    have hWc : ⋃ x, W x = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hi x⟩
    obtain ⟨f, hf⟩ := select W hWo hWc
    have hf' (x : X) : ∃ z ∈ coverSimplex W x, dist (f x) z < 1 := by
      obtain ⟨z, hz, hd⟩ := hf x
      exact ⟨z, hz, hd.trans_le hε⟩
    obtain ⟨V, hVo, hVc, hVf, hVU⟩ := locallyFinite_refinement_of_coverSimplex_approximation hWo hf'
    exact ⟨X, V, hVo, hVc, hVf, fun j ↦ ⟨i j, hVU j⟩⟩

/-- On a T₁ domain the bounded approximate selection test characterizes
paracompact Hausdorff spaces. -/
theorem paracompactHausdorff_iff_hasClosedConvexApproxSelections_unitBall_lp [T1Space X]
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1) :
    T2Space X ∧ ParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
        ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  rw [← paracompactNormal_iff_hasClosedConvexApproxSelections_unitBall_lp hε₀ hε]
  exact ⟨fun ⟨_, hP⟩ ↦ ⟨inferInstance, hP⟩, fun ⟨_, hP⟩ ↦ ⟨inferInstance, hP⟩⟩

/-- A tolerance larger than the unit radius imposes no restriction on the
domain, so the approximation bound in the characterization is sharp. -/
private theorem exists_approxSelection_of_subset_unitBall_lp {ι : Type*} {F : X → Set (ℓ¹(ι, ℝ))}
    (hne : ∀ x, (F x).Nonempty) (hball : ∀ x, F x ⊆ Metric.closedBall 0 1)
    {ε : ℝ} (hε : 1 < ε) : ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  refine ⟨ContinuousMap.const X 0, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := hne x
  exact ⟨z, hz, (dist_comm 0 z ▸ Metric.mem_closedBall.mp (hball x hz)).trans_lt hε⟩

/-- The active finite convex combinations of a cover give a converse to the
open-lower-section selection theorem. The target `ℓ¹(X)` suffices. -/
theorem paracompactHausdorff_iff_hasOpenLowerSectionConvexSelections_lp [T1Space X] :
    T2Space X ∧ ParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), HasOpenLowerSections F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hT2, hpc⟩ F hF hne hconv
    let : T2Space X := hT2
    let : ParacompactSpace X := hpc
    obtain ⟨f, hf, hmem⟩ := hF.exists_continuous_selection hne hconv
    exact ⟨⟨f, hf⟩, hmem⟩
  · intro h
    have select (U : X → Set X) (hU : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :
        ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x := by
      obtain ⟨f, hf⟩ := h (fun x ↦ convexHull ℝ (vertex '' {i | x ∈ U i}))
        (hasOpenLowerSections_convexHull vertex hU)
        (fun x ↦ by
          obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hUc x
          exact ⟨vertex i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩)
        (fun _ ↦ convex_convexHull _ _)
      exact ⟨f, fun x ↦ subset_closure (hf x)⟩
    let : NormalSpace X := normalSpace_of_coverSimplex_selections select
    exact ⟨inferInstance, paracompactSpace_of_coverSimplex_selections select⟩

end Paracompact


section Prescribe

variable {X E : Type*}

/-- Prescribe a singleton on a subset, keeping the old correspondence elsewhere. -/
noncomputable def prescribeOn (F : X → Set E) (A : Set X) (g : A → E) : X → Set E := by
  classical
  exact fun x ↦ if hx : x ∈ A then {g ⟨x, hx⟩} else F x

@[simp]
theorem prescribeOn_of_mem {F : X → Set E} {A : Set X} {g : A → E} {x : X}
    (hx : x ∈ A) : prescribeOn F A g x = {g ⟨x, hx⟩} := by
  classical
  exact dite_eq_left hx

@[simp]
theorem prescribeOn_of_notMem {F : X → Set E} {A : Set X} {g : A → E} {x : X}
    (hx : x ∉ A) : prescribeOn F A g x = F x := by
  classical
  exact dite_eq_right hx

theorem prescribeOn_subset {F : X → Set E} {A : Set X} {g : A → E}
    (hgF : ∀ x : A, g x ∈ F x) (x : X) : prescribeOn F A g x ⊆ F x := by
  by_cases hx : x ∈ A
  · rw [prescribeOn_of_mem hx, singleton_subset_iff]
    exact hgF ⟨x, hx⟩
  · rw [prescribeOn_of_notMem hx]

variable [TopologicalSpace X] [TopologicalSpace E]
open Classical

/-- A sharp version of the closed-set construction in Example 1.3*. Let `A` be closed.
The correspondence given by `G` on `A` and `F` on its complement is lower
hemicontinuous exactly when both restrictions are lower hemicontinuous and every open
set hit by `G a` is eventually hit by `F` as the parameter approaches `a` from outside `A`. -/
private theorem lowerHemicontinuous_replaceOn_closed_iff {F : X → Set E}
    {A : Set X} (hA : IsClosed A) {G : A → Set E} :
    LowerHemicontinuous (fun x ↦ if hx : x ∈ A then G ⟨x, hx⟩ else F x) ↔
      LowerHemicontinuousOn F Aᶜ ∧ LowerHemicontinuous G ∧
        ∀ (a : A) (U : Set E), IsOpen U → (G a ∩ U).Nonempty →
          ∀ᶠ x in 𝓝[Aᶜ] a.val, (F x ∩ U).Nonempty := by
  let H (x : X) := if hx : x ∈ A then G ⟨x, hx⟩ else F x
  change LowerHemicontinuous H ↔ _
  have hOn : LowerHemicontinuousOn H A ↔ LowerHemicontinuous G := by
    rw [← lowerHemicontinuous_restrict_iff]
    have heq : A.domRestrict H = G := by
      funext a
      simp [H, domRestrict, a.property]
    rw [heq]
  have hOff (x : X) : H =ᶠ[𝓝[Aᶜ] x] F := by
    filter_upwards [self_mem_nhdsWithin (s := Aᶜ) (a := x)] with y hy
    exact dite_eq_right hy
  constructor
  · intro hH
    refine ⟨fun x hx ↦ (hH.lowerHemicontinuousWithinAt Aᶜ x).congr_of_eventuallyEq hx (hOff x),
      hOn.mp (hH.lowerHemicontinuousOn A), ?_⟩
    intro a U hU ha
    have ha' : (H a.val ∩ U).Nonempty := by simpa [H, a.property] using ha
    filter_upwards [lowerHemicontinuousWithinAt_iff.mp
      (hH.lowerHemicontinuousWithinAt Aᶜ a.val) U hU ha', hOff a.val] with x hx heq
    rwa [← heq]
  · rintro ⟨hF, hG, hboundary⟩ x
    change LowerHemicontinuousAt H x
    by_cases hx : x ∈ A
    · have hin := hOn.mpr hG x hx
      rw [lowerHemicontinuousAt_iff]
      intro U hU hxU
      have hout := hboundary ⟨x, hx⟩ U hU (by simpa [H, hx] using hxU)
      have hcompl : ∀ᶠ y in 𝓝[Aᶜ] x, (H y ∩ U).Nonempty := by
        filter_upwards [hout, hOff x] with y hy heq
        rwa [heq]
      rw [← nhdsWithin_univ x, ← union_compl_self A, nhdsWithin_union, eventually_sup]
      exact ⟨lowerHemicontinuousWithinAt_iff.mp hin U hU hxU, hcompl⟩
    · have hwithin := (hF.lowerHemicontinuousWithinAt hx).congr_of_eventuallyEq hx (hOff x).symm
      rw [lowerHemicontinuousWithinAt_iff, hA.isOpen_compl.nhdsWithin_eq hx]
        at hwithin
      exact lowerHemicontinuousAt_iff.mpr hwithin

/-- Closed-set refinement of the singleton prescription in Example 1.3*.
A lower hemicontinuous subcorrespondence on a closed subset can replace the
original fibers there, preserving lower hemicontinuity on the whole space. -/
theorem lowerHemicontinuous_replaceOn_closed {F : X → Set E} (hF : LowerHemicontinuous F)
    {A : Set X} (hA : IsClosed A) {G : A → Set E}
    (hG : LowerHemicontinuous G) (hsub : ∀ a : A, G a ⊆ F a.val) :
    LowerHemicontinuous (fun x ↦ if hx : x ∈ A then G ⟨x, hx⟩ else F x) := by
  refine (lowerHemicontinuous_replaceOn_closed_iff hA).mpr
    ⟨hF.lowerHemicontinuousOn _, hG, fun a U hU ha ↦ ?_⟩
  exact lowerHemicontinuousWithinAt_iff.mp (hF.lowerHemicontinuousWithinAt Aᶜ a.val) U hU
    (ha.mono (inter_subset_inter_left _ (hsub a)))

/-- Inserting a continuous prescribed selection into the fibers over a closed
set preserves lower hemicontinuity. -/
theorem lowerHemicontinuous_prescribeOn {F : X → Set E} (hF : LowerHemicontinuous F)
    {A : Set X} (hA : IsClosed A) {g : A → E} (hg : Continuous g)
    (hgF : ∀ x : A, g x ∈ F x) : LowerHemicontinuous (prescribeOn F A g) := by
  classical
  exact lowerHemicontinuous_replaceOn_closed hF hA hg.lowerHemicontinuous
    (fun a ↦ singleton_subset_iff.mpr (hgF a))

/-- The singleton prescription on a closed set is lower hemicontinuous if and only if
the outside fibers and the prescription are lower hemicontinuous on their respective
domains and the outside fibers eventually hit every neighborhood of each prescribed value. -/
theorem lowerHemicontinuous_prescribeOn_iff {F : X → Set E} {A : Set X}
    (hA : IsClosed A) (g : A → E) :
    LowerHemicontinuous (prescribeOn F A g) ↔ LowerHemicontinuousOn F Aᶜ ∧ Continuous g ∧
      ∀ (a : A) (U : Set E), IsOpen U → g a ∈ U →
        ∀ᶠ x in 𝓝[Aᶜ] a.val, (F x ∩ U).Nonempty := by
  classical
  have heq : prescribeOn F A g = fun x ↦ if hx : x ∈ A then {g ⟨x, hx⟩} else F x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [heq]
  simpa only [lowerHemicontinuous_singleton_iff, singleton_inter_nonempty] using
    (lowerHemicontinuous_replaceOn_closed_iff (F := F) (G := fun a ↦ {g a}) hA)

/-- Example 1.3* turns a selection theorem into a closed-set extension theorem
whenever the admissible fibers include singletons at every parameter. -/
theorem exists_selection_extend_of_value_property {P : X → Set E → Prop}
    (hP : ∀ x y, P x {y})
    (select : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, P x (G x)) →
      ∃ f : C(X, E), ∀ x, f x ∈ G x)
    {F : X → Set E} (hF : LowerHemicontinuous F) (hPF : ∀ x, P x (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let G := prescribeOn F A g
  have hPG (x : X) : P x (G x) := by
    by_cases hx : x ∈ A
    · rw [show G x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact hP _ _
    · rw [show G x = F x from prescribeOn_of_notMem hx]
      exact hPF x
  obtain ⟨f, hf⟩ := select G (lowerHemicontinuous_prescribeOn hF hA g.continuous hg) hPG
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun a ↦ ?_⟩
  have ha := hf a.val
  rw [show G a.val = {g a} from prescribeOn_of_mem a.property] at ha
  exact mem_singleton_iff.mp ha

end Prescribe

/-- The prescribed and unprescribed selection predicates are equivalent. The forward
implication specializes the closed set to `∅`, while the reverse implication is
the singleton replacement from Example 1.3*. No separation or covering instance
is needed because the selection predicate itself supplies the global selection. -/
theorem hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections
    {X : Type u} [TopologicalSpace X] :
    HasClosedConvexSelectionExtensions.{u, v} X ↔ HasClosedConvexSelections.{u, v} X := by
  constructor
  · intro h E _ _ _ F hF hne hclosed hconv
    obtain ⟨f, hf, _⟩ := h E F hF hne hclosed hconv (A := ∅) isClosed_empty
      (g := ContinuousMap.const (∅ : Set X) 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩
  · intro h E _ _ _ F hF hne hclosed hconv A hA g hg
    exact exists_selection_extend_of_value_property
      (P := fun _ S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S)
      (fun _ y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩)
      (fun G hG hP ↦ h E G hG (fun x ↦ (hP x).1) (fun x ↦ (hP x).2.1)
        (fun x ↦ (hP x).2.2)) hF (fun x ↦ ⟨hne x, hclosed x, hconv x⟩) hA hg


section DerivedApplications

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Footnote 3 is stable under finite products of Banach targets. -/
private theorem exists_extension_to_product_closedConvex
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D : Set E} {K : Set Y} (hD : IsClosed D) (hneD : D.Nonempty) (hconvD : Convex ℝ D)
    (hK : IsClosed K) (hneK : K.Nonempty) (hconvK : Convex ℝ K)
    {A : Set X} (hA : IsClosed A) (g : C(A, E × Y))
    (hg : ∀ a : A, g a ∈ D ×ˢ K) :
    ∃ f : C(X, E × Y), (∀ x, f x ∈ D ×ˢ K) ∧ f.restrict A = g := by
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend
    (F := fun _ : X ↦ D ×ˢ K) LowerHemicontinuous.const
    (fun _ ↦ hneD.prod hneK) (fun _ ↦ hD.prod hK) (fun _ ↦ hconvD.prod hconvK) hA hg
  exact ⟨f, hf, hfg⟩

/-- The extension theorem specializes to a closed real interval. -/
private theorem exists_extension_to_closedInterval
    {a b : ℝ} (hab : a ≤ b) {A : Set X} (hA : IsClosed A) (g : C(A, Set.Icc a b)) :
    ∃ f : C(X, Set.Icc a b), f.restrict A = g := by
  exact exists_extension_to_closedConvex isClosed_Icc
    ⟨a, left_mem_Icc.mpr hab⟩ (convex_Icc a b) hA g

/-- The extension theorem specializes to a closed metric ball. -/
private theorem exists_extension_to_closedBall
    {c : E} {r : ℝ} (hr : 0 ≤ r) {A : Set X} (hA : IsClosed A)
    (g : C(A, Metric.closedBall c r)) :
    ∃ f : C(X, Metric.closedBall c r), f.restrict A = g := by
  exact exists_extension_to_closedConvex Metric.isClosed_closedBall
    ⟨c, Metric.mem_closedBall_self hr⟩ (convex_closedBall c r) hA g

/-- A constant closed convex target has a prescribed extension through every closed set. -/
private theorem exists_extension_to_closedSingleton
    (c : E) {A : Set X} (hA : IsClosed A) (g : C(A, ({c} : Set E))) :
    ∃ f : C(X, ({c} : Set E)), f.restrict A = g := by
  exact exists_extension_to_closedConvex isClosed_singleton (singleton_nonempty c)
    (convex_singleton c) hA g

/-- Two closed convex correspondences can be selected simultaneously in a product target. -/
private theorem exists_selection_of_closedConvex_product
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X → Set E} {G : X → Set Y} (hF : LowerHemicontinuous F)
    (hG : LowerHemicontinuous G) (hneF : ∀ x, (F x).Nonempty)
    (hneG : ∀ x, (G x).Nonempty) (hclosedF : ∀ x, IsClosed (F x))
    (hclosedG : ∀ x, IsClosed (G x)) (hconvF : ∀ x, Convex ℝ (F x))
    (hconvG : ∀ x, Convex ℝ (G x)) :
    ∃ h : C(X, E × Y), ∀ x, h x ∈ F x ×ˢ G x := by
  obtain ⟨f, hf, hmf⟩ := hF.exists_continuous_selection hneF hconvF hclosedF
  obtain ⟨g, hg, hmg⟩ := hG.exists_continuous_selection hneG hconvG hclosedG
  refine ⟨⟨fun x ↦ (f x, g x), hf.prodMk hg⟩, ?_⟩
  exact fun x ↦ ⟨hmf x, hmg x⟩

/-- Pointwise addition transports two closed convex selections to their Minkowski sum. -/
private theorem exists_selection_of_closedConvex_add
    {F G : X → Set E} (hF : LowerHemicontinuous F) (hG : LowerHemicontinuous G)
    (hneF : ∀ x, (F x).Nonempty) (hneG : ∀ x, (G x).Nonempty)
    (hclosedF : ∀ x, IsClosed (F x)) (hclosedG : ∀ x, IsClosed (G x))
    (hconvF : ∀ x, Convex ℝ (F x)) (hconvG : ∀ x, Convex ℝ (G x)) :
    ∃ h : C(X, E), ∀ x, h x ∈ F x + G x := by
  obtain ⟨f, hf, hmf⟩ := hF.exists_continuous_selection hneF hconvF hclosedF
  obtain ⟨g, hg, hmg⟩ := hG.exists_continuous_selection hneG hconvG hclosedG
  refine ⟨⟨fun x ↦ f x + g x, hf.add hg⟩, ?_⟩
  exact fun x ↦ ⟨f x, hmf x, g x, hmg x, rfl⟩

/-- A fixed scalar image of closed convex fibers has a continuous selection. -/
private theorem exists_selection_of_closedConvex_smul
    (c : ℝ) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ h : C(X, E), ∀ x, h x ∈ c • F x := by
  obtain ⟨f, hf, hmf⟩ := hF.exists_continuous_selection hne hconv hclosed
  refine ⟨⟨fun x ↦ c • f x, continuous_const.smul hf⟩, ?_⟩
  exact fun x ↦ ⟨f x, hmf x, rfl⟩

/-- A fixed translation of closed convex fibers has a continuous selection. -/
private theorem exists_selection_of_closedConvex_vadd
    (c : E) {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ h : C(X, E), ∀ x, h x ∈ c +ᵥ F x := by
  obtain ⟨f, hf, hmf⟩ := hF.exists_continuous_selection hne hconv hclosed
  refine ⟨⟨fun x ↦ c + f x, continuous_const.add hf⟩, ?_⟩
  exact fun x ↦ ⟨f x, hmf x, rfl⟩


/-- A lower hemicontinuous closed convex intersection can be selected directly. -/
private theorem exists_selection_of_closedConvex_intersection
    {F G : X → Set E} (hFG : LowerHemicontinuous (fun x ↦ F x ∩ G x))
    (hne : ∀ x, (F x ∩ G x).Nonempty) (hclosedF : ∀ x, IsClosed (F x))
    (hclosedG : ∀ x, IsClosed (G x)) (hconvF : ∀ x, Convex ℝ (F x))
    (hconvG : ∀ x, Convex ℝ (G x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∩ G x := by
  obtain ⟨f, hf, hmf⟩ := hFG.exists_continuous_selection hne
    (fun x ↦ (hconvF x).inter (hconvG x))
    (fun x ↦ (hclosedF x).inter (hclosedG x))
  exact ⟨⟨f, hf⟩, hmf⟩

/-- A lower hemicontinuous closed convex union can be selected when its union fibers
are known to remain convex. -/
private theorem exists_selection_of_closedConvex_union
    {F G : X → Set E} (hFG : LowerHemicontinuous (fun x ↦ F x ∪ G x))
    (hne : ∀ x, (F x ∪ G x).Nonempty) (hclosedF : ∀ x, IsClosed (F x))
    (hclosedG : ∀ x, IsClosed (G x)) (hconv : ∀ x, Convex ℝ (F x ∪ G x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∪ G x := by
  obtain ⟨f, hf, hmf⟩ := hFG.exists_continuous_selection hne hconv
    (fun x ↦ (hclosedF x).union (hclosedG x))
  exact ⟨⟨f, hf⟩, hmf⟩


end DerivedApplications

section DerivedSelectionOperations

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous map on the target carries a continuous selection to its image. -/
private theorem exists_selection_of_continuous_image
    {Y : Type*} [TopologicalSpace Y] {F : X → Set E} {q : E → Y}
    (hq : Continuous q) (hsel : ∃ f : C(X, E), ∀ x, f x ∈ F x) :
    ∃ f : C(X, Y), ∀ x, f x ∈ q '' F x := by
  obtain ⟨f, hf⟩ := hsel
  refine ⟨⟨fun x ↦ q (f x), hq.comp f.continuous⟩, ?_⟩
  exact fun x ↦ ⟨f x, hf x, rfl⟩

omit [NormedSpace ℝ E] in
/-- Product fibers have a selection exactly when both coordinate families do. -/
private theorem exists_selection_of_product_iff
    {Y : Type*} [TopologicalSpace Y] {F : X → Set E} {G : X → Set Y} :
    (∃ h : C(X, E × Y), ∀ x, h x ∈ F x ×ˢ G x) ↔
      (∃ f : C(X, E), ∀ x, f x ∈ F x) ∧
        (∃ g : C(X, Y), ∀ x, g x ∈ G x) := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨⟨⟨fun x ↦ (h x).1, continuous_fst.comp h.continuous⟩,
        fun x ↦ (hh x).1⟩, ?_⟩
    exact ⟨⟨fun x ↦ (h x).2, continuous_snd.comp h.continuous⟩,
      fun x ↦ (hh x).2⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨⟨fun x ↦ (f x, g x), f.continuous.prodMk g.continuous⟩, ?_⟩
    exact fun x ↦ ⟨hf x, hg x⟩

omit [NormedSpace ℝ E] in
/-- A simultaneous intersection constraint is equivalent to two pointwise constraints. -/
private theorem exists_selection_of_intersection_iff
    {F G : X → Set E} :
    (∃ f : C(X, E), ∀ x, f x ∈ F x ∩ G x) ↔
      ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, f x ∈ G x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x ↦ (hf x).1, fun x ↦ (hf x).2⟩
  · rintro ⟨f, hf, hg⟩
    exact ⟨f, fun x ↦ ⟨hf x, hg x⟩⟩

/-- Convexity combines any two continuous selections with fixed convex coefficients. -/
private theorem exists_selection_of_convex_combination
    {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x))
    (h₁ : ∃ f : C(X, E), ∀ x, f x ∈ F x)
    (h₂ : ∃ g : C(X, E), ∀ x, g x ∈ F x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ h : C(X, E), ∀ x, h x ∈ F x := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨⟨fun x ↦ a • f x + b • g x,
    (continuous_const.smul f.continuous).add (continuous_const.smul g.continuous)⟩, ?_⟩
  exact fun x ↦ hconv x (hf x) (hg x) ha hb hab


omit [NormedSpace ℝ E] in
/-- A continuous selection restricts to every subspace of the domain. -/
private theorem exists_selection_restrict
    {F : X → Set E} {S : Set X} (hsel : ∃ f : C(X, E), ∀ x, f x ∈ F x) :
    ∃ f : C(S, E), ∀ x, f x ∈ F x.val := by
  obtain ⟨f, hf⟩ := hsel
  exact ⟨f.restrict S, fun x ↦ hf x.val⟩

omit [NormedSpace ℝ E] in
/-- Lower hemicontinuity also restricts to every subspace of the domain. -/
private theorem lowerHemicontinuous_restrict
    {F : X → Set E} {S : Set X} (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (S.domRestrict F) := by
  rw [lowerHemicontinuous_restrict_iff]
  exact hF.lowerHemicontinuousOn S

end DerivedSelectionOperations

end UWCommons.MichaelSelections
