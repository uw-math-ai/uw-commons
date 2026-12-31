module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Defs.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Compactness.Paracompact
import PaperLib.Topology.Separation.BingHanner
import PaperLib.Topology.Compactness.CountablyParacompact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Bases
public import Mathlib.Topology.Semicontinuity.Michael
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.FixedPoint.WuFixedPoint
public import PaperLib.Topology.Separation.PSpace
public import UWCommons.MichaelSelections.BingExample
public import UWCommons.MichaelSelections.BingPerfectExample
public import UWCommons.MichaelSelections.CompactConvexSelection
public import UWCommons.MichaelSelections.NonmetrizableConvexCube
public import UWCommons.MichaelSelections.PrescribedSelection
public import UWCommons.MichaelSelections.SelectionGraph

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.FixedPoints
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import PaperLib.Topology.Compactness.Pseudocompact
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Compactness.Paracompact

/-!
# Ernest Michael, *Continuous Selections. I*

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, <https://doi.org/10.2307/1969615>.

## Source scope

Michael's Theorem 3.2″ states that for a (T_1) space (X), the following are
equivalent. The space is paracompact Hausdorff. For every real Banach space
(E) and every lower semicontinuous correspondence (F : X → 2^E) with
nonempty closed convex values, there is a continuous (f : X → E) satisfying
(f(x) ∈ F(x)) for every (x). The converse tests the closed convex hull of
the active unit vectors of each open cover in (ℓ^1(X)), and a selection gives
a locally finite refinement. The theorem also gives the normality and
paracompactness version without a (T_1) hypothesis, the closed-unit-ball and
strict approximate tests, and the cardinal refinements for compact or whole
fibers.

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
PaperLib's predicate bridge and approximation lemma, and PaperLib's prescribed
selection theorem on compact domains. New declarations supply the closed-set
replacement, the Banach extension, the source equivalences, and the examples
and cardinal refinements needed for the approved theorem bundle. The larger value
class in the paper is outside the declarations claimed here.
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
  let gE : C(A, E) := ⟨fun a ↦ (g a).val, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend
    (F := fun _ : X ↦ D) LowerHemicontinuous.const (fun _ ↦ hne) (fun _ ↦ hD)
    (fun _ ↦ hconv) hA (g := gE) (fun a ↦ (g a).property)
  refine ⟨⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩, ContinuousMap.ext fun a ↦ ?_⟩
  exact Subtype.ext (DFunLike.congr_fun hfg a)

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

/-- The closed convex selection property for Banach targets in universe `v`. -/
@[expose] def HasClosedConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The closed-subset extension property in Michael's Theorem 3.2″ and Example 1.3*.
The predicate is separated from the selection property so that the relative theorem can be
used directly by later applications. -/
@[expose] def HasClosedConvexSelectionExtensions (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
      ∀ {A : Set X}, IsClosed A → ∀ {g : C(A, E)}, (∀ a : A, g a ∈ F a.val) →
        ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g

/-- The equivalence underlying footnote 7 of *Continuous Selections. I*,
restated in Michael's *Paraconvex Sets*, p. 374, Theorem B′. The closed
convex selection property is equivalent to selection in the pointwise
closed convex hulls of arbitrary nonempty lower hemicontinuous fibers. -/
theorem hasClosedConvexSelections_iff_hasClosedConvexHullSelections
    {X : Type u} [TopologicalSpace X] :
    HasClosedConvexSelections.{u, v} X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
theorem continuous_infDist_prod_iff {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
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
theorem exists_selection_dist_le_mul_infDist_of_dense_selections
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
theorem continuous_infDist_prod_of_approxNearest {F : X → Set E}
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
theorem continuous_infDist_prod_iff_exists_approxNearest_of_dense_selections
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
theorem exists_denseRange_lpOne {ι : Type v} [Infinite ι] :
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
theorem finite_large_lpOne_coordinates {ι : Type*} (z : ℓ¹(ι, ℝ)) {ε : ℝ} (hε : 0 < ε) :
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
theorem normalSpace_and_openRefinements_iff_closedConvexApproxSelections_lp
    (ι : Type v) [Infinite ι] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    NormalSpace X ∧ HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True) ↔
      ∀ F : X → Set (ℓ¹(ι, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  constructor
  · rintro ⟨hN, hR⟩ F hF hne hclosed hconv _
    let : NormalSpace X := hN
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    obtain ⟨f, hf⟩ := exists_selection_of_openRefinements hb hR hF hne hconv hclosed
    exact ⟨f, fun x ↦ ⟨f x, hf x, dist_self (f x) ▸ hε₀⟩⟩
  · intro select
    have htest (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) :=
      select (coverSimplex U) (coverSimplex_lowerHemicontinuous hU)
        (coverSimplex_nonempty hcover) (fun _ ↦ isClosed_closure)
        (fun _ ↦ (convex_convexHull ℝ _).closure) (coverSimplex_subset_closedBall U)
    refine ⟨normalSpace_of_coverSimplex_approximations hε₁ (fun _ ↦ inferInstance)
      (fun U hU hcover _ ↦ htest U hU hcover), ?_⟩
    intro U hU hcover _
    obtain ⟨f, hf⟩ := htest U hU hcover
    exact locallyFinite_refinement_of_coverSimplex_approximation hU
      fun x ↦ (hf x).imp fun _ ⟨hz, hd⟩ ↦ ⟨hz, hd.trans_le hε₁⟩

/-- The compact analogue of the bounded approximate selection test.
Point-finite covers give compact simplices in the converse implication. -/
theorem normalSpace_and_pointFiniteOpenRefinements_iff_compactConvexApproxSelections_lp
    (ι : Type v) [Infinite ι] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    NormalSpace X ∧ HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦
      ∀ x, {i | x ∈ U i}.Finite) ↔
      ∀ F : X → Set (ℓ¹(ι, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsCompact (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  constructor
  · rintro ⟨hN, hR⟩ F hF hne hcomp hconv _
    let : NormalSpace X := hN
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    obtain ⟨f, hf⟩ := exists_selection_of_pointFiniteOpenRefinements hb hR hF hne hconv hcomp
    exact ⟨f, fun x ↦ ⟨f x, hf x, dist_self (f x) ▸ hε₀⟩⟩
  · intro select
    have htest (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
        (hfin : ∀ x, {i | x ∈ U i}.Finite) :=
      select (coverSimplex U) (coverSimplex_lowerHemicontinuous hU)
        (coverSimplex_nonempty hcover) (fun x ↦ coverSimplex_isCompact (hfin x))
        (fun _ ↦ (convex_convexHull ℝ _).closure) (coverSimplex_subset_closedBall U)
    refine ⟨normalSpace_of_coverSimplex_approximations hε₁ (fun _ ↦ inferInstance) htest, ?_⟩
    intro U hU hcover hfin
    obtain ⟨f, hf⟩ := htest U hU hcover hfin
    exact locallyFinite_refinement_of_coverSimplex_approximation hU
      fun x ↦ (hf x).imp fun _ ⟨hz, hd⟩ ↦ ⟨hz, hd.trans_le hε₁⟩

/-- The closed convex characterization at a fixed infinite cardinality.
The target may be any real Banach space with a dense family of that size. -/
theorem normalSpace_and_openRefinements_iff_closedConvexSelections
    (ι : Type v) [Infinite ι] :
    NormalSpace X ∧ HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True) ↔
      ∀ (E : Type (max v w)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (b : ι → E), DenseRange b →
          ∀ F : X → Set E, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
            (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
              ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hR⟩ E _ _ _ b hb F hF hne hclosed hconv
    let : NormalSpace X := hN
    exact exists_selection_of_openRefinements hb hR hF hne hconv hclosed
  · intro select
    apply (normalSpace_and_openRefinements_iff_closedConvexApproxSelections_lp ι
      (ε := 1) zero_lt_one le_rfl).mpr
    intro F hF hne hclosed hconv _
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    let e : ULift.{w} (ℓ¹(ι, ℝ)) ≃L[ℝ] ℓ¹(ι, ℝ) := ContinuousLinearEquiv.ulift
    let b' : ι → ULift.{w} (ℓ¹(ι, ℝ)) := fun i ↦ e.symm (b i)
    have hb' : DenseRange b' := e.symm.surjective.denseRange.comp hb e.symm.continuous
    let G : X → Set (ULift.{w} (ℓ¹(ι, ℝ))) := fun x ↦ e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hGc (x : X) : IsClosed (G x) :=
      e.symm.toHomeomorph.isClosed_image.mpr (hclosed x)
    have hGconv (x : X) : Convex ℝ (G x) :=
      (hconv x).linear_image e.symm.toLinearMap
    obtain ⟨f, hf⟩ := select _ b' hb' G hG (fun x ↦ (hne x).image _)
      hGc hGconv
    refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf x
    refine ⟨y, hy, ?_⟩
    have hEq : e (f x) = y := by rw [← hfy, e.apply_symm_apply]
    change dist (e (f x)) y < 1
    rw [hEq, dist_self]
    exact zero_lt_one

/-- The compact convex characterization at a fixed infinite cardinality,
using locally finite refinements of point-finite open covers of that size. -/
theorem normalSpace_and_pointFiniteOpenRefinements_iff_compactConvexSelections
    (ι : Type v) [Infinite ι] :
    NormalSpace X ∧ HasLocallyFiniteOpenRefinements (fun U : ι → Set X ↦
      ∀ x, {i | x ∈ U i}.Finite) ↔
      ∀ (E : Type (max v w)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (b : ι → E), DenseRange b →
          ∀ F : X → Set E, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
            (∀ x, IsCompact (F x)) → (∀ x, Convex ℝ (F x)) →
              ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hR⟩ E _ _ _ b hb F hF hne hcomp hconv
    let : NormalSpace X := hN
    exact exists_selection_of_pointFiniteOpenRefinements hb hR hF hne hconv hcomp
  · intro select
    apply (normalSpace_and_pointFiniteOpenRefinements_iff_compactConvexApproxSelections_lp ι
      (ε := 1) zero_lt_one le_rfl).mpr
    intro F hF hne hcomp hconv _
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    let e : ULift.{w} (ℓ¹(ι, ℝ)) ≃L[ℝ] ℓ¹(ι, ℝ) := ContinuousLinearEquiv.ulift
    let b' : ι → ULift.{w} (ℓ¹(ι, ℝ)) := fun i ↦ e.symm (b i)
    have hb' : DenseRange b' := e.symm.surjective.denseRange.comp hb e.symm.continuous
    let G : X → Set (ULift.{w} (ℓ¹(ι, ℝ))) := fun x ↦ e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hGcomp (x : X) : IsCompact (G x) :=
      (hcomp x).image e.symm.continuous
    have hGconv (x : X) : Convex ℝ (G x) :=
      (hconv x).linear_image e.symm.toLinearMap
    obtain ⟨f, hf⟩ := select _ b' hb' G hG (fun x ↦ (hne x).image _)
      hGcomp hGconv
    refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf x
    refine ⟨y, hy, ?_⟩
    have hEq : e (f x) = y := by rw [← hfy, e.apply_symm_apply]
    change dist (e (f x)) y < 1
    rw [hEq, dist_self]
    exact zero_lt_one

/-- Local continuous choices on an open cover give a global convex selection
when that cover admits a locally finite open refinement on a normal space.
Each candidate need only be continuous on its assigned open set. -/
theorem exists_selection_of_openCover_refinement [NormalSpace X]
    {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x))
    {U V : ι → Set X} (hVo : ∀ i, IsOpen (V i)) (hVc : ⋃ i, V i = univ)
    (hVf : LocallyFinite V) (hVU : ∀ i, V i ⊆ U i) (a : ι → X → E)
    (hac : ∀ i, ContinuousOn (a i) (U i)) (ha : ∀ i x, x ∈ U i → a i x ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ V hVo hVf (ge_of_eq hVc)
  refine ⟨⟨fun x ↦ ∑ᶠ i, φ i x • a i x,
    hφ.continuous_finsum_smul hVo (fun i ↦ (hac i).mono (hVU i))⟩, fun x ↦ ?_⟩
  exact φ.finsum_smul_mem_convex (mem_univ x)
    (fun i hi ↦ ha i x (hVU i (hφ i (subset_closure hi)))) (hconv x)

/-- At every index size with at least two labels, an open lower section
selection test characterizes normality and refinability of open covers of
that size. A common family of constants indexed by `ι` must meet each fiber. -/
theorem normalSpace_and_openRefinements_iff_openLowerSectionConvexSelections
    (ι : Type v) [Nontrivial ι] :
    NormalSpace X ∧ HasLocallyFiniteOpenRefinements (fun _ : ι → Set X ↦ True) ↔
      ∀ (E : Type v) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
        [ContinuousSMul ℝ E] (F : X → Set E), HasOpenLowerSections F →
          (∀ x, Convex ℝ (F x)) → ∀ a : ι → E, (∀ x, ∃ i, a i ∈ F x) →
            ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hR⟩ E _ _ _ _ _ F hF hconv a ha
    let : NormalSpace X := hN
    let U (i : ι) : Set X := {x | a i ∈ F x}
    obtain ⟨V, hVo, hVc, hVf, hVU⟩ := hR U (fun i ↦ hF.isOpen (a i))
      (iUnion_eq_univ_iff.mpr ha) trivial
    exact exists_selection_of_openCover_refinement hconv hVo hVc hVf hVU (fun i _ ↦ a i)
      (fun _ ↦ continuousOn_const) (fun _ _ hx ↦ hx)
  · intro select
    have htest (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) :
        ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, f x ∈ coverSimplex U x := by
      obtain ⟨f, hf⟩ := select _ (fun x ↦ convexHull ℝ (vertex '' {i | x ∈ U i}))
        (hasOpenLowerSections_convexHull vertex hU) (fun _ ↦ convex_convexHull ℝ _)
        vertex (fun x ↦ by
          obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover x
          exact ⟨i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩)
      exact ⟨f, fun x ↦ subset_closure (hf x)⟩
    refine ⟨normalSpace_of_coverSimplex_approximations (ι := ι) (ε := 1)
      le_rfl (fun _ ↦ inferInstance) (fun U hU hcover _ ↦ ?_), fun U hU hcover _ ↦ ?_⟩
    · obtain ⟨f, hf⟩ := htest U hU hcover
      exact ⟨f, fun x ↦ ⟨f x, hf x, by simp⟩⟩
    · obtain ⟨f, hf⟩ := htest U hU hcover
      exact locallyFinite_refinement_of_coverSimplex_selection hf

private theorem coverSimplex_selections_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u, u} X) (U : X → Set X) (hU : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x :=
  h _ (coverSimplex U) (coverSimplex_lowerHemicontinuous hU) (coverSimplex_nonempty hUc)
    (fun _ ↦ isClosed_closure) (fun _ ↦ (convex_convexHull _ _).closure)

/-- The converse in Michael's Theorem 3.2″. The tests needed for this direction
are the closed convex hulls of the active unit vectors of open covers. -/
theorem paracompactSpace_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u, u} X) : ParacompactSpace X :=
  paracompactSpace_of_coverSimplex_selections (coverSimplex_selections_of_hasClosedConvexSelections h)

/-- The closed convex selection property separates arbitrary disjoint closed pairs. -/
theorem normalSpace_of_hasClosedConvexSelections (h : HasClosedConvexSelections.{u, u} X) :
    NormalSpace X :=
  normalSpace_of_coverSimplex_selections (coverSimplex_selections_of_hasClosedConvexSelections h)

/-- The closed convex selection property characterizes the simultaneous
covering and separation properties on an arbitrary topological space. -/
theorem paracompactNormal_iff_hasClosedConvexSelections :
    NormalSpace X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u, u} X := by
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
    T2Space X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u, u} X := by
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
theorem exists_approxSelection_of_subset_unitBall_lp {ι : Type*} {F : X → Set (ℓ¹(ι, ℝ))}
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
theorem lowerHemicontinuous_replaceOn_closed_iff {F : X → Set E}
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

section SelectionOffClosed

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]

/-- Let `A` be a closed subset of a normal paracompact space. Suppose the fibers off `A`
are lower hemicontinuous, nonempty, closed and convex in a real Fréchet space.
A continuous prescription `g` on `A` extends to a continuous selection off `A`
if and only if every neighborhood of each `g a` is hit by all sufficiently nearby
fibers off `A`. This is the closed-set construction of Example 1.3* applied to
the selection implication of Theorem 3.2″. -/
theorem exists_selection_off_closed_iff
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    {A : Set X} (hA : IsClosed A) {F : X → Set E}
    (hF : LowerHemicontinuousOn F Aᶜ) (hne : ∀ x ∉ A, (F x).Nonempty)
    (hclosed : ∀ x ∉ A, IsClosed (F x)) (hconv : ∀ x ∉ A, Convex ℝ (F x)) (g : C(A, E)) :
    (∃ f : C(X, E), (∀ x ∉ A, f x ∈ F x) ∧ f.restrict A = g) ↔
      ∀ (a : A) (U : Set E), IsOpen U → g a ∈ U →
        ∀ᶠ x in 𝓝[Aᶜ] a.val, (F x ∩ U).Nonempty := by
  constructor
  · rintro ⟨f, hf, rfl⟩ a U hU ha
    have hnear : ∀ᶠ x in 𝓝[Aᶜ] a.val, f x ∈ U :=
      f.continuous.continuousWithinAt (hU.mem_nhds ha)
    filter_upwards [hnear, self_mem_nhdsWithin (s := Aᶜ) (a := a.val)] with x hx hxA
    exact ⟨f x, hf x hxA, hx⟩
  · intro hboundary
    let H := prescribeOn F A g
    have hH : LowerHemicontinuous H :=
      (lowerHemicontinuous_prescribeOn_iff hA g).mpr ⟨hF, g.continuous, hboundary⟩
    classical
    have hvalues (x : X) : (H x).Nonempty ∧ IsClosed (H x) ∧ Convex ℝ (H x) := by
      by_cases hx : x ∈ A
      · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
        exact ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
      · rw [show H x = F x from prescribeOn_of_notMem hx]
        exact ⟨hne x hx, hclosed x hx, hconv x hx⟩
    obtain ⟨f, hf, hmem⟩ := hH.exists_continuous_selection (fun x ↦ (hvalues x).1)
      (fun x ↦ (hvalues x).2.2) (fun x ↦ (hvalues x).2.1)
    refine ⟨⟨f, hf⟩, fun x hx ↦ ?_, ContinuousMap.ext fun a ↦ ?_⟩
    · change f x ∈ F x
      simpa only [H, prescribeOn_of_notMem hx] using hmem x
    · change f a.val = g a
      simpa only [H, prescribeOn_of_mem a.property, mem_singleton_iff] using hmem a.val

/-- In the Banach-valued case, the exact compatibility condition in the closed-set
extension criterion is convergence of point-to-fiber distances to zero from outside
the prescribed subset. -/
theorem exists_selection_off_closed_iff_tendsto_infEDist
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set X} (hA : IsClosed A) {F : X → Set E}
    (hF : LowerHemicontinuousOn F Aᶜ) (hne : ∀ x ∉ A, (F x).Nonempty)
    (hclosed : ∀ x ∉ A, IsClosed (F x)) (hconv : ∀ x ∉ A, Convex ℝ (F x)) (g : C(A, E)) :
    (∃ f : C(X, E), (∀ x ∉ A, f x ∈ F x) ∧ f.restrict A = g) ↔
      ∀ a : A, Tendsto (fun x ↦ Metric.infEDist (g a) (F x)) (𝓝[Aᶜ] a.val) (𝓝 0) := by
  rw [exists_selection_off_closed_iff hA hF hne hclosed hconv g]
  constructor
  · intro h a
    refine ENNReal.nhds_zero_basis.tendsto_right_iff.mpr fun r hr ↦ ?_
    exact (h a (Metric.eball (g a) r) Metric.isOpen_eball (Metric.mem_eball_self hr)).mono
      fun x hx ↦ infEDist_lt_iff_inter_eball_nonempty.mpr hx
  · intro h a U hU ha
    obtain ⟨r, hr, hrU⟩ := EMetric.isOpen_iff.mp hU (g a) ha
    exact (ENNReal.nhds_zero_basis.tendsto_right_iff.mp (h a) r hr).mono fun x hx ↦
      (infEDist_lt_iff_inter_eball_nonempty.mp hx).mono (inter_subset_inter_right _ hrU)

end SelectionOffClosed

/-!
### Prescriptions on arbitrary subsets

Let `A` be any subset of a normal paracompact space `X`, let `E` be a real
Fréchet space, and let `F` have nonempty closed convex values and be lower
hemicontinuous on `X \ closure A`. A function `g : A → E` extends to a continuous
selection of `F` on `X` if and only if for every `x ∈ closure A` there is a
`y ∈ F x` satisfying both of the following conditions. The prescribed values
converge to `y` as the parameter approaches `x` in `A`. Every neighborhood of
`y` meets all sufficiently nearby fibers off `closure A`. The first condition
gives the continuous prescription on `closure A` by Mathlib's
`IsDenseInducing.continuous_extend`. The second applies the closed-set
construction of Example 1.3* and the selection implication of Theorem 3.2″.

For a lower hemicontinuous correspondence on the whole space, the second
condition follows from `y ∈ F x`. For Banach targets the first condition and
membership can be tested without specifying the limits. Near each point of the
closure the prescribed values must be Cauchy, and their distances to the fiber
at that point must tend to zero. If the graph is closed over `closure A` and
the prescription respects the fibers on `A`, the Cauchy condition suffices.

On a paracompact Hausdorff domain with sequential product `X × E`, closedness
of the graph has a converse. Suppose every ambient continuous map that satisfies
the constraints on a subset can be replaced by a global selection that agrees
on that subset. Then the graph is closed. A failed closed-graph test yields a
sequence of feasible pairs tending to an infeasible pair. On a subsequence,
the base points and their limit form a closed copy of `OnePoint ℕ`. Extend the
sequence of values from that copy by the constant-correspondence case of
Theorem 3.2″. Agreement with a global selection along the sequence would force
agreement at its limit.

On arbitrary normal paracompact domains the exact condition for the same
extension property is closedness of `{x | g x ∈ F x}` for each continuous
ambient map `g`. For real-valued convex fibers, the constant maps already
detect closedness of the graph. A planar example shows the difference in
dimension two. On the one-point Lindelöfication of the discrete real line,
use the segments from `0` to `(1, t)` at isolated points indexed by `t` and
the singleton `{0}` at infinity. Every continuous planar map is constant on
a neighborhood of infinity, and a nonzero point is in at most one segment.
Nevertheless, `(1, 0)` is a limit of feasible values at infinity since each
open interval around zero contains uncountably many slopes.
When the topology of `X × E` is determined by its compact subsets, testing
extensions after every continuous change of base from a compact Hausdorff
space recovers closedness of the graph. In the converse direction take the
two coordinate maps on a compact subset of the product.
-/

section SelectionOnSubset

variable {X E : Type*} [TopologicalSpace X] {A : Set X}

private theorem comap_inclusion_closure_nhds (x : closure A) :
    comap (inclusion (subset_closure : A ⊆ closure A)) (𝓝 x) =
      comap (Subtype.val : A → X) (𝓝 x.val) := by
  rw [IsInducing.subtypeVal.nhds_eq_comap, comap_comap]
  rfl

private theorem comap_prescription_nhds_neBot {x : X} (hx : x ∈ closure A) :
    NeBot (comap (Subtype.val : A → X) (𝓝 x)) := by
  apply comap_neBot_iff.mpr
  intro U hU
  obtain ⟨z, hzU, hzA⟩ := mem_closure_iff_nhds.mp hx U hU
  exact ⟨⟨z, hzA⟩, hzU⟩

variable [NormalSpace X] [ParacompactSpace X]

/-- Example 1.3* and Theorem 3.2″ give an exact criterion for extending a
prescription on an arbitrary subset, even if the only lower hemicontinuity
assumed is on the open complement of its closure. -/
theorem exists_selection_extend_iff_limits_of_prescription
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    {F : X → Set E} (hF : LowerHemicontinuousOn F (closure A)ᶜ)
    (hne : ∀ x ∉ closure A, (F x).Nonempty) (hclosed : ∀ x ∉ closure A, IsClosed (F x))
    (hconv : ∀ x ∉ closure A, Convex ℝ (F x)) (g : A → E) :
    (∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ a : A, f a = g a) ↔
      ∀ x ∈ closure A, ∃ y ∈ F x,
        Tendsto g (comap (Subtype.val : A → X) (𝓝 x)) (𝓝 y) ∧
        ∀ U : Set E, IsOpen U → y ∈ U →
          ∀ᶠ z in 𝓝[(closure A)ᶜ] x, (F z ∩ U).Nonempty := by
  constructor
  · rintro ⟨f, hf, hfg⟩ x _
    refine ⟨f x, hf x, ?_, fun U hU hxU ↦ ?_⟩
    · rw [← show f ∘ (Subtype.val : A → X) = g from funext hfg]
      exact (f.continuous.tendsto x).comp tendsto_comap
    · have hnear : ∀ᶠ z in 𝓝[(closure A)ᶜ] x, f z ∈ U :=
        f.continuous.continuousWithinAt (hU.mem_nhds hxU)
      exact hnear.mono fun z hz ↦ ⟨f z, hf z, hz⟩
  · intro h
    let i : A → closure A := inclusion subset_closure
    have hi : IsDenseInducing i :=
      ⟨(IsEmbedding.inclusion subset_closure).isInducing, (denseRange_inclusion_iff _).2 subset_rfl⟩
    have hlim (x : closure A) : ∃ y, Tendsto g (comap i (𝓝 x)) (𝓝 y) := by
      rw [show comap i (𝓝 x) = _ from comap_inclusion_closure_nhds x]
      obtain ⟨y, _, hy, _⟩ := h x.val x.property
      exact ⟨y, hy⟩
    let G : C(closure A, E) := ⟨hi.extend g, hi.continuous_extend hlim⟩
    have hG (x : closure A) : G x ∈ F x.val ∧
        ∀ U : Set E, IsOpen U → G x ∈ U →
          ∀ᶠ z in 𝓝[(closure A)ᶜ] x.val, (F z ∩ U).Nonempty := by
      obtain ⟨y, hy, hy_lim, hy_out⟩ := h x.val x.property
      have heq : G x = y := hi.extend_eq_of_tendsto (comap_inclusion_closure_nhds x ▸ hy_lim)
      simpa only [heq] using And.intro hy hy_out
    obtain ⟨f, hf, hfG⟩ := (exists_selection_off_closed_iff isClosed_closure hF hne hclosed
      hconv G).mpr (fun x ↦ (hG x).2)
    have heq (x : closure A) : f x = G x := DFunLike.congr_fun hfG x
    refine ⟨f, fun x ↦ ?_, fun a ↦ (heq (i a)).trans (hi.extend_eq' hlim a)⟩
    by_cases hx : x ∈ closure A
    · rw [heq ⟨x, hx⟩]
      exact (hG ⟨x, hx⟩).1
    · exact hf x hx

/-- For a globally lower hemicontinuous correspondence, extension of a
prescription on any subset is equivalent to convergence within the prescribed
subset to a permitted value at every point of its closure. -/
theorem exists_selection_extend_iff_limits
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (g : A → E) :
    (∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ a : A, f a = g a) ↔
      ∀ x ∈ closure A, ∃ y ∈ F x, Tendsto g (comap (Subtype.val : A → X) (𝓝 x)) (𝓝 y) := by
  rw [exists_selection_extend_iff_limits_of_prescription (hF.lowerHemicontinuousOn _)
    (fun x _ ↦ hne x) (fun x _ ↦ hclosed x) (fun x _ ↦ hconv x)]
  constructor
  · rintro h x hx
    obtain ⟨y, hy, hlim, _⟩ := h x hx
    exact ⟨y, hy, hlim⟩
  · rintro h x hx
    obtain ⟨y, hy, hlim⟩ := h x hx
    refine ⟨y, hy, hlim, fun U hU hyU ↦ ?_⟩
    exact lowerHemicontinuousWithinAt_iff.mp (hF.lowerHemicontinuousWithinAt _ x) U hU
      ⟨y, hy, hyU⟩

/-- For Banach-valued constraints, one can test the existence and membership
of the limits by the Cauchy condition on the prescribed values and convergence
of their distances to the fiber at each point of the closure. -/
theorem exists_selection_extend_iff_cauchy_and_infDist
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (g : A → E) :
    (∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ a : A, f a = g a) ↔
      ∀ x ∈ closure A,
        Cauchy (map g (comap (Subtype.val : A → X) (𝓝 x))) ∧
        Tendsto (fun a ↦ Metric.infDist (g a) (F x)) (comap (Subtype.val : A → X) (𝓝 x))
          (𝓝 0) := by
  rw [exists_selection_extend_iff_limits hF hne hclosed hconv]
  refine forall₂_congr fun x hx ↦ ?_
  have := comap_prescription_nhds_neBot hx
  constructor
  · rintro ⟨y, hy, hlim⟩
    refine ⟨hlim.cauchy_map, ?_⟩
    simpa only [Function.comp_def, Metric.infDist_zero_of_mem hy] using
      ((Metric.continuous_infDist_pt (F x)).tendsto y).comp hlim
  · rintro ⟨hc, hd⟩
    obtain ⟨y, hlim⟩ := cauchy_map_iff_exists_tendsto.mp hc
    have hy := tendsto_nhds_unique (((Metric.continuous_infDist_pt (F x)).tendsto y).comp hlim) hd
    exact ⟨y, ((hclosed x).mem_iff_infDist_zero (hne x)).mpr hy, hlim⟩

/-- For a closed graph over the closure of the prescription, the Cauchy
condition alone suffices once the prescribed values belong to their fibers. -/
theorem exists_selection_extend_of_closedGraph_iff_cauchy
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hgraph : IsClosed {p : closure A × E | p.2 ∈ F p.1.val})
    {g : A → E} (hg : ∀ a : A, g a ∈ F a.val) :
    (∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ a : A, f a = g a) ↔
      ∀ x ∈ closure A, Cauchy (map g (comap (Subtype.val : A → X) (𝓝 x))) := by
  rw [exists_selection_extend_iff_limits hF hne hclosed hconv]
  refine forall₂_congr fun x hx ↦ ?_
  have := comap_prescription_nhds_neBot hx
  constructor
  · rintro ⟨_, _, hlim⟩
    exact hlim.cauchy_map
  · intro hc
    obtain ⟨y, hlim⟩ := cauchy_map_iff_exists_tendsto.mp hc
    let i : A → closure A := inclusion subset_closure
    have hi : Tendsto i (comap (Subtype.val : A → X) (𝓝 x)) (𝓝 ⟨x, hx⟩) := by
      rw [← comap_inclusion_closure_nhds ⟨x, hx⟩]
      exact tendsto_comap
    have hy : (⟨x, hx⟩, y) ∈ {p : closure A × E | p.2 ∈ F p.1.val} :=
      hgraph.mem_of_tendsto (hi.prodMk_nhds hlim) (Eventually.of_forall hg)
    exact ⟨y, hy, hlim⟩

/-- Example 1.3* and Theorem 3.2″ characterize the extension of arbitrary
restrictions of continuous ambient maps by closedness of their feasible sets. -/
theorem extendable_prescriptions_iff_isClosed_feasible_sets
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∀ (A : Set X) (g : C(X, E)), (∀ x ∈ A, g x ∈ F x) →
      ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ EqOn f g A) ↔
    ∀ g : C(X, E), IsClosed {x | g x ∈ F x} := by
  constructor
  · intro h g
    let A := {x | g x ∈ F x}
    obtain ⟨f, hf, heq⟩ := h A g (fun _ hx ↦ hx)
    refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
    have hx' : x ∈ {y | f y = g y} :=
      closure_minimal (fun _ hy ↦ heq hy) (isClosed_eq f.continuous g.continuous) hx
    change g x ∈ F x
    rw [← show f x = g x from hx']
    exact hf x
  · intro h A g hg
    have hsub : A ⊆ {x | g x ∈ F x} := fun x hx ↦ hg x hx
    obtain ⟨f, hf, hfg⟩ := (exists_selection_extend_iff_limits hF hne hclosed hconv
      (g.restrict A)).mpr fun x hx ↦
        ⟨g x, closure_minimal hsub (h g) hx, (g.continuous.tendsto x).comp tendsto_comap⟩
    exact ⟨f, hf, fun x hx ↦ hfg ⟨x, hx⟩⟩

private theorem exists_strictMono_injective_subseq {Y : Type*} {u : ℕ → Y} (x : Y)
    (h : ∀ p : Y, ∀ᶠ n in atTop, u n ≠ p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (u ∘ φ) ∧ ∀ n, u (φ n) ≠ x := by
  obtain ⟨n₀, hn₀⟩ := (h x).exists
  have hstep (k : ℕ) : ∃ m > k, (∀ j ≤ k, u m ≠ u j) ∧ u m ≠ x := by
    have hprev : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (k + 1), u m ≠ u j :=
      (eventually_all_finset _).mpr fun j _ ↦ h (u j)
    have htail : ∀ᶠ m in atTop, k < m ∧ (∀ j ≤ k, u m ≠ u j) ∧ u m ≠ x := by
      filter_upwards [eventually_gt_atTop k, hprev, h x] with m hmk hm hx
      exact ⟨hmk, fun j hj ↦ hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), hx⟩
    exact htail.exists
  choose next hnext_lt hnext_ne hnext_x using hstep
  let φ : ℕ → ℕ := Nat.rec n₀ fun _ k ↦ next k
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_lt (φ n)
  have hφne {i j : ℕ} (hij : i < j) : u (φ i) ≠ u (φ j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    exact (hnext_ne (φ k) (φ i) (hφ.monotone (Nat.le_of_lt_succ hij))).symm
  refine ⟨φ, hφ, fun i j hij ↦ ?_, ?_⟩
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hφne hlt hij).elim
    · exact heq
    · exact (hφne hgt hij.symm).elim
  · intro n
    cases n with
    | zero => exact hn₀
    | succ k => exact hnext_x (φ k)

/-- A closed graph is exactly the condition that an ambient continuous map
agreeing with the fibers on some subset always admits a global selection with
the same values there. The converse applies when the product is sequential. -/
theorem isClosed_graph_iff_extendable_prescriptions [T2Space X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    [SequentialSpace (X × E)]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    IsClosed {p : X × E | p.2 ∈ F p.1} ↔
      ∀ (A : Set X) (g : C(X, E)), (∀ x ∈ A, g x ∈ F x) →
        ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ EqOn f g A := by
  constructor
  · intro hgraph B g hg
    exact (extendable_prescriptions_iff_isClosed_feasible_sets hF hne hclosed hconv).mpr
      (fun k ↦ hgraph.preimage (continuous_id.prodMk k.continuous)) B g hg
  · intro hext
    refine IsSeqClosed.isClosed fun u p hu hup ↦ ?_
    by_contra hp
    have hu₁ : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hup
    have hu₂ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hup
    have hne' (x : X) : ∀ᶠ n in atTop, (u n).1 ≠ x := by
      by_cases hx : x = p.1
      · subst x
        have hy : p.2 ∈ (F p.1)ᶜ := hp
        filter_upwards [hu₂ ((hclosed p.1).isOpen_compl.mem_nhds hy)] with n hn heq
        apply hn
        exact heq ▸ hu n
      · exact hu₁ (isOpen_compl_singleton.mem_nhds (show p.1 ≠ x from Ne.symm hx))
    obtain ⟨φ, hφ, hinj, hφ_ne⟩ := exists_strictMono_injective_subseq p.1 hne'
    let e := OnePoint.continuousMapMkNat (fun n ↦ (u (φ n)).1) p.1 (hu₁.comp hφ.tendsto_atTop)
    let d := OnePoint.continuousMapMkNat (fun n ↦ (u (φ n)).2) p.2 (hu₂.comp hφ.tendsto_atTop)
    have he : IsClosedEmbedding e := e.continuous.isClosedEmbedding (by
      intro a b hab
      cases a using OnePoint.rec <;> cases b using OnePoint.rec
      · rfl
      · exact (hφ_ne _ hab.symm).elim
      · exact (hφ_ne _ hab).elim
      · congr 1
        exact hinj hab)
    let e' := he.isEmbedding.toHomeomorph
    let q : C(range e, E) := ⟨d ∘ e'.symm, d.continuous.comp e'.symm.continuous⟩
    obtain ⟨g, _, hg⟩ := (exists_selection_off_closed_iff (F := fun _ ↦ (univ : Set E))
      he.isClosed_range LowerHemicontinuousOn.const
      (fun _ _ ↦ univ_nonempty) (fun _ _ ↦ isClosed_univ) (fun _ _ ↦ convex_univ) q).mpr
      (fun a U _ ha ↦ Eventually.of_forall fun _ ↦ ⟨q a, mem_univ _, ha⟩)
    have hg' (t : OnePoint ℕ) : g (e t) = d t := by
      have ht := DFunLike.congr_fun hg (e' t)
      change g (e t) = d (e'.symm (e' t)) at ht
      simpa only [Homeomorph.symm_apply_apply] using ht
    let B := range fun n ↦ (u (φ n)).1
    have hB (x : X) : x ∈ B → g x ∈ F x := by
      rintro ⟨n, rfl⟩
      rw [show g (u (φ n)).1 = (u (φ n)).2 from hg' n]
      exact hu (φ n)
    obtain ⟨f, hf, hfg⟩ := hext B g hB
    have hlim : Tendsto (fun n ↦ (u (φ n)).2) atTop (𝓝 (f p.1)) := by
      refine ((f.continuous.tendsto p.1).comp (hu₁.comp hφ.tendsto_atTop)).congr fun n ↦ ?_
      exact (hfg (mem_range_self n)).trans (hg' n)
    apply hp
    change p.2 ∈ F p.1
    rw [tendsto_nhds_unique (hu₂.comp hφ.tendsto_atTop) hlim]
    exact hf p.1

end SelectionOnSubset

/-- Example 1.3* and Theorem 3.2″ give a test for closedness of the graph
using pullbacks to compact Hausdorff domains when the product topology is
determined by its compact subsets. -/
theorem isClosed_graph_iff_extendable_prescriptions_on_compact_bases
    {X : Type u} {E : Type v} [TopologicalSpace X] [T2Space X]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E] [T1Space E]
    [CompactlyCoherentSpace (X × E)]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    IsClosed {z : X × E | z.2 ∈ F z.1} ↔
      ∀ (K : Type (max u v)) [TopologicalSpace K] [CompactSpace K] [T2Space K],
        ∀ (p : C(K, X)) (A : Set K) (g : C(K, E)), (∀ k ∈ A, g k ∈ F (p k)) →
          ∃ f : C(K, E), (∀ k, f k ∈ F (p k)) ∧ EqOn f g A := by
  constructor
  · intro h K _ _ _ p A g hg
    exact (extendable_prescriptions_iff_isClosed_feasible_sets (F := F ∘ p)
      (hF.comp p.continuous) (fun k ↦ hne (p k)) (fun k ↦ hclosed (p k))
      (fun k ↦ hconv (p k))).mpr (fun q ↦ h.preimage (p.continuous.prodMk q.continuous)) A g hg
  · intro h
    apply (CompactlyCoherentSpace.isClosed_iff _).mpr
    intro K hK
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let p : C(K, X) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
    let g : C(K, E) := ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩
    exact (extendable_prescriptions_iff_isClosed_feasible_sets (F := F ∘ p)
      (hF.comp p.continuous) (fun k ↦ hne (p k)) (fun k ↦ hclosed (p k))
      (fun k ↦ hconv (p k))).mp (fun A q hq ↦ h K p A q hq) g

section RealSelectionGraph

variable {X : Type*} [TopologicalSpace X] {F : X → Set ℝ}

/-- For lower hemicontinuous closed interval fibers, the horizontal sections
of the graph detect closedness of the entire graph. -/
theorem isClosed_realConvex_graph_iff_isClosed_lower_sections
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    IsClosed {p : X × ℝ | p.2 ∈ F p.1} ↔ ∀ y : ℝ, IsClosed {x | y ∈ F x} := by
  constructor
  · intro h y
    exact h.preimage (continuous_id.prodMk continuous_const)
  · intro h
    apply closure_subset_iff_isClosed.mp
    rintro ⟨x, y⟩ hxy
    by_contra hy
    change y ∉ F x at hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hclosed x).isOpen_compl y hy
    obtain ⟨z, hz⟩ := hne x
    have hne_yz : y ≠ z := fun heq ↦ hy (heq ▸ hz)
    have hhit {V : Set ℝ} (hV : IsOpen V) (hzV : z ∈ V) :
        {q | (F q ∩ V).Nonempty} ∈ 𝓝 x :=
      (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF V hV).mem_nhds ⟨z, hz, hzV⟩
    rcases lt_or_gt_of_ne hne_yz with hyz | hzy
    · obtain ⟨t, hyt, ht⟩ := exists_between (lt_min (lt_add_of_pos_right y hε) hyz)
      have htz : t < z := ht.trans_le (min_le_right _ _)
      have htF : t ∉ F x := hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyt)]
        linarith [ht.trans_le (min_le_left (y + ε) z)]))
      have hx : x ∈ closure {q | t ∈ F q} := by
        apply mem_closure_iff_nhds.mpr
        intro U hU
        have hN := mem_nhds_prod_iff.mpr
          ⟨U ∩ {q | (F q ∩ Ioi t).Nonempty}, inter_mem hU (hhit isOpen_Ioi htz),
            Iio t, isOpen_Iio.mem_nhds hyt, Subset.rfl⟩
        obtain ⟨⟨q, w⟩, ⟨⟨hqU, ⟨v, hv, htv⟩⟩, hwt⟩, hw⟩ :=
          mem_closure_iff_nhds.mp hxy _ hN
        exact ⟨q, hqU, (convex_iff_ordConnected.mp (hconv q)).out hw hv
          ⟨(show w < t from hwt).le, (show t < v from htv).le⟩⟩
      rw [(h t).closure_eq] at hx
      exact htF hx
    · obtain ⟨t, ht, hty⟩ := exists_between (max_lt (sub_lt_self y hε) hzy)
      have hzt : z < t := (le_max_right _ _).trans_lt ht
      have htF : t ∉ F x := hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hty)]
        linarith [(le_max_left (y - ε) z).trans_lt ht]))
      have hx : x ∈ closure {q | t ∈ F q} := by
        apply mem_closure_iff_nhds.mpr
        intro U hU
        have hN := mem_nhds_prod_iff.mpr
          ⟨U ∩ {q | (F q ∩ Iio t).Nonempty}, inter_mem hU (hhit isOpen_Iio hzt),
            Ioi t, isOpen_Ioi.mem_nhds hty, Subset.rfl⟩
        obtain ⟨⟨q, w⟩, ⟨⟨hqU, ⟨v, hv, hvt⟩⟩, htw⟩, hw⟩ :=
          mem_closure_iff_nhds.mp hxy _ hN
        exact ⟨q, hqU, (convex_iff_ordConnected.mp (hconv q)).out hv hw
          ⟨(show v < t from hvt).le, (show t < w from htw).le⟩⟩
      rw [(h t).closure_eq] at hx
      exact htF hx

/-- For real intervals, the prescribed-selection test detects closedness of
the graph on every normal paracompact domain. -/
theorem isClosed_realConvex_graph_iff_extendable_prescriptions
    [NormalSpace X] [ParacompactSpace X]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    IsClosed {p : X × ℝ | p.2 ∈ F p.1} ↔
      ∀ (A : Set X) (g : C(X, ℝ)), (∀ x ∈ A, g x ∈ F x) →
        ∃ f : C(X, ℝ), (∀ x, f x ∈ F x) ∧ EqOn f g A := by
  rw [extendable_prescriptions_iff_isClosed_feasible_sets hF hne hclosed hconv]
  exact ⟨fun h g ↦ h.preimage (continuous_id.prodMk g.continuous), fun h ↦
    (isClosed_realConvex_graph_iff_isClosed_lower_sections hF hne hclosed hconv).mpr
      (fun y ↦ h (ContinuousMap.const X y))⟩

end RealSelectionGraph

section PlanarSelectionGraph

open TopologicalSpace (OnePointLindelof IsPSpace)
open TopologicalSpace.OnePointLindelof (infty)

private def slopeSegment : OnePointLindelof ℝ → Set (ℝ × ℝ)
  | none => {0}
  | Option.some t => segment ℝ 0 (1, t)

private theorem slopeSegment_nonempty (x : OnePointLindelof ℝ) : (slopeSegment x).Nonempty :=
  ⟨0, match x with
    | none => rfl
    | Option.some t => left_mem_segment ℝ 0 (1, t)⟩

private theorem slopeSegment_compact_convex (x : OnePointLindelof ℝ) :
    IsCompact (slopeSegment x) ∧ Convex ℝ (slopeSegment x) :=
  match x with
  | none => ⟨isCompact_singleton, convex_singleton _⟩
  | Option.some t => ⟨TauCeti.isCompact_segment ℝ 0 (1, t), convex_segment 0 (1, t)⟩

private theorem lowerHemicontinuous_slopeSegment : LowerHemicontinuous slopeSegment := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U _
  apply TopologicalSpace.OnePointLindelof.isOpen_iff.mpr
  rintro ⟨_, hzero, hzU⟩
  change _ ∈ ({0} : Set (ℝ × ℝ)) at hzero
  have h0U := mem_singleton_iff.mp hzero ▸ hzU
  exact countable_empty.mono fun t ht ↦ (ht ⟨0, left_mem_segment ℝ 0 (1, t), h0U⟩).elim

private theorem nonzero_mem_slopeSegment_eq {z : ℝ × ℝ} (hz : z ≠ 0) {t : ℝ}
    (h : z ∈ slopeSegment (OnePointLindelof.some t)) : t = z.2 / z.1 := by
  change z ∈ segment ℝ 0 (1, t) at h
  rw [segment_eq_image] at h
  obtain ⟨a, _, ha⟩ := h
  have heq : (a, a * t) = z := by simpa [Prod.smul_mk, smul_eq_mul] using ha
  have ha0 : a ≠ 0 := by
    intro ha0
    exact hz (by rw [← heq, ha0, zero_mul, Prod.zero_eq_mk])
  rw [← heq]
  exact (eq_div_iff ha0).mpr (mul_comm t a)

private theorem isClosed_feasible_slopeSegment (g : C(OnePointLindelof ℝ, ℝ × ℝ)) :
    IsClosed {x | g x ∈ slopeSegment x} := by
  let z := g infty
  let W := g ⁻¹' {z}
  have hW : IsOpen W := IsPSpace.isOpen_of_isGδ
    (IsClosed.isGδ isClosed_singleton |>.preimage g.continuous)
  have hinfW : infty ∈ W := rfl
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  cases x with
  | none =>
      have hz : z ≠ 0 := hx
      have hV : IsOpen (W \ {OnePointLindelof.some (z.2 / z.1)}) := hW.sdiff isClosed_singleton
      have hinfV : infty ∈ W \ {OnePointLindelof.some (z.2 / z.1)} :=
        ⟨hinfW, fun h ↦ TopologicalSpace.OnePointLindelof.infty_ne_some _ (mem_singleton_iff.mp h)⟩
      refine Filter.mem_of_superset (hV.mem_nhds hinfV) ?_
      intro y hy hyA
      cases y with
      | none => exact hx hyA
      | some t =>
          have hgz : g (OnePointLindelof.some t) = z := hy.1
          change g (OnePointLindelof.some t) ∈ slopeSegment (OnePointLindelof.some t) at hyA
          rw [hgz] at hyA
          have ht := nonzero_mem_slopeSegment_eq hz hyA
          exact hy.2 (mem_singleton_iff.mpr (congrArg OnePointLindelof.some ht))
  | some t =>
      exact Filter.mem_of_superset ((TopologicalSpace.OnePointLindelof.isClopen_singleton_some
        t).isOpen.mem_nhds (mem_singleton _)) (singleton_subset_iff.mpr hx)

private theorem not_isClosed_slopeSegment_graph :
    ¬ IsClosed {p : OnePointLindelof ℝ × (ℝ × ℝ) | p.2 ∈ slopeSegment p.1} := by
  intro h
  let p : OnePointLindelof ℝ × (ℝ × ℝ) := (infty, (1, 0))
  have hp : p ∉ {p | p.2 ∈ slopeSegment p.1} := by simp [p, infty, slopeSegment]
  obtain ⟨U, V, hU, hpU, hV, hpV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (h.isOpen_compl.mem_nhds hp)
  have hcnt := TopologicalSpace.OnePointLindelof.isOpen_iff.mp hU hpU
  have hnear : IsOpen {t : ℝ | ((1 : ℝ), t) ∈ V} :=
    hV.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hnear 0 hpV
  have hnotcnt : ¬ (Ioo (0 : ℝ) ε).Countable := by
    simpa [Cardinal.Real.Ioo_countable_iff] using hε
  obtain ⟨t, ht, htU⟩ : ∃ t ∈ Ioo (0 : ℝ) ε, OnePointLindelof.some t ∈ U := by
    by_contra! hno
    exact hnotcnt (hcnt.mono fun t ht ↦ hno t ht)
  have htV : ((1 : ℝ), t) ∈ V := hεV (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2)
  exact hUV (mk_mem_prod htU htV) (right_mem_segment ℝ 0 ((1 : ℝ), t))

/-- Compact convex planar fibers can have the arbitrary-subset extension
property from Example 1.3* and Theorem 3.2″ with a graph that is not closed. -/
theorem exists_compactConvex_nonclosed_graph_extendable_prescriptions :
    ∃ F : OnePointLindelof ℝ → Set (ℝ × ℝ), LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x)) ∧
      (¬ IsClosed {p : OnePointLindelof ℝ × (ℝ × ℝ) | p.2 ∈ F p.1}) ∧
      ∀ (A : Set (OnePointLindelof ℝ)) (g : C(OnePointLindelof ℝ, ℝ × ℝ)),
        (∀ x ∈ A, g x ∈ F x) →
        ∃ f : C(OnePointLindelof ℝ, ℝ × ℝ), (∀ x, f x ∈ F x) ∧ EqOn f g A := by
  refine ⟨slopeSegment, lowerHemicontinuous_slopeSegment,
    fun x ↦ ⟨slopeSegment_nonempty x, slopeSegment_compact_convex x⟩,
    not_isClosed_slopeSegment_graph, ?_⟩
  exact (extendable_prescriptions_iff_isClosed_feasible_sets lowerHemicontinuous_slopeSegment
    slopeSegment_nonempty (fun x ↦ (slopeSegment_compact_convex x).1.isClosed)
    (fun x ↦ (slopeSegment_compact_convex x).2)).mpr isClosed_feasible_slopeSegment

end PlanarSelectionGraph

/-- Even for compact convex interval fibers on the real line, a continuous
ambient map that respects the fibers on a dense open subset may fail the
compatibility test at a point of its closure. -/
theorem exists_compactConvex_no_selection_agreeOn_dense_open :
    ∃ (F : ℝ → Set ℝ) (A : Set ℝ) (g : C(ℝ, ℝ)),
      LowerHemicontinuous F ∧ (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x)) ∧
      Dense A ∧ IsOpen A ∧ (∀ x ∈ A, g x ∈ F x) ∧
      ¬ ∃ f : C(ℝ, ℝ), (∀ x, f x ∈ F x) ∧ EqOn f g A := by
  let F₀ : ℝ → Set ℝ := fun _ ↦ Icc 0 1
  let F := prescribeOn F₀ {0} fun _ ↦ 1
  let g : C(ℝ, ℝ) := ContinuousMap.const ℝ 0
  have hA : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  have hF : LowerHemicontinuous F :=
    lowerHemicontinuous_prescribeOn LowerHemicontinuous.const isClosed_singleton
      continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  refine ⟨F, {0}ᶜ, g, hF, fun x ↦ ?_, hA, isOpen_compl_singleton, fun x hx ↦ ?_, ?_⟩
  · by_cases hx : x ∈ ({0} : Set ℝ)
    · rw [show F x = {1} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _⟩
    · rw [show F x = Icc 0 1 from prescribeOn_of_notMem hx]
      exact ⟨nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc _ _⟩
  · rw [show F x = Icc 0 1 from prescribeOn_of_notMem hx]
    exact ⟨le_rfl, zero_le_one⟩
  · rintro ⟨f, hf, hfg⟩
    have heq : Set.EqOn f g (closure ({0}ᶜ : Set ℝ)) :=
      closure_minimal hfg (isClosed_eq f.continuous g.continuous)
    have hz : f 0 = 0 := heq (hA 0)
    have hmem := hf 0
    rw [show F 0 = {1} from prescribeOn_of_mem (mem_singleton _), hz] at hmem
    exact zero_ne_one (mem_singleton_iff.mp hmem)

/-!
### A selection criterion for arbitrary closed convex correspondences

Theorem 3.2″ supplies a continuous selection for every lower semicontinuous
correspondence with nonempty closed convex values in a real Banach space over a
paracompact Hausdorff space. As a consequence, for an arbitrary closed convex
correspondence on such a space, a continuous selection exists exactly when the
largest lower hemicontinuous correspondence contained in it is nonempty at every
point. This largest subcorrespondence is obtained as a greatest fixed point of
the neighborhood test for lower hemicontinuity. If it has nonempty values, its
value at each point is precisely the set of all values attained there by
continuous selections. Example 1.3* gives the relative version by replacing
the fibers on the prescribed set with singletons.
-/

section LowerHemicontinuousKernel

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The lower limit of the fibers at `x` includes `y` when every open neighborhood
of `y` meets every sufficiently nearby fiber. -/
@[expose] def fiberLowerLimit (G : X → Set E) (x : X) : Set E :=
  {y | ∀ U : Set E, IsOpen U → y ∈ U → ∀ᶠ z in 𝓝 x, (G z ∩ U).Nonempty}

theorem fiberLowerLimit_mono {G H : X → Set E} (h : G ≤ H) :
    fiberLowerLimit G ≤ fiberLowerLimit H :=
  fun _ _ hy U hU hyU ↦ (hy U hU hyU).mono fun z hz ↦
    hz.mono (inter_subset_inter_left _ (h z))

/-- The lower limit is closed, even when the original fibers are arbitrary. -/
theorem isClosed_fiberLowerLimit (G : X → Set E) (x : X) : IsClosed (fiberLowerLimit G x) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have h : ¬ ∀ U : Set E, IsOpen U → y ∈ U → ∀ᶠ z in 𝓝 x, (G z ∩ U).Nonempty := hy
  classical
  simp only [not_forall] at h
  obtain ⟨U, hU, hyU, hhit⟩ := h
  exact Filter.mem_of_superset (hU.mem_nhds hyU) fun w hw hwG ↦ hhit (hwG U hU hw)

/-- A closed set containing the fibers along an approach to `x` contains the
entire lower limit at `x`. The approach may be along any nontrivial filter. -/
theorem fiberLowerLimit_subset_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {p : ι → X} {x : X} (hp : Tendsto p l (𝓝 x)) {G : X → Set E} {S : Set E}
    (hS : IsClosed S) (h : ∀ᶠ i in l, G (p i) ⊆ S) : fiberLowerLimit G x ⊆ S := by
  intro y hy
  by_contra hyS
  have hhit := hp.eventually (hy Sᶜ hS.isOpen_compl hyS)
  obtain ⟨i, ⟨z, hzG, hzS⟩, hi⟩ := (hhit.and h).exists
  exact hzS (hi hzG)

/-- At a point with a closed fiber, the lower limit is contained in that fiber. -/
theorem fiberLowerLimit_subset_of_isClosed {F : X → Set E} {x : X} (hx : IsClosed (F x)) :
    fiberLowerLimit F x ⊆ F x := by
  intro y hy
  by_contra hyF
  obtain ⟨z, hz, hzc⟩ := mem_of_mem_nhds (hy (F x)ᶜ hx.isOpen_compl hyF)
  exact hzc hz

/-- A correspondence is lower hemicontinuous just when each fiber lies in its own lower limit. -/
theorem lowerHemicontinuous_iff_le_fiberLowerLimit {G : X → Set E} :
    LowerHemicontinuous G ↔ G ≤ fiberLowerLimit G := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  constructor
  · intro h x y hy U hU hyU
    exact (h U hU).mem_nhds ⟨y, hy, hyU⟩
  · intro h U hU
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y, hy, hyU⟩
    exact h x hy U hU hyU

/-- Keep only values allowed by `F` that pass the neighborhood test against `G`. -/
@[expose] def refineByFiberLowerLimit (F : X → Set E) : (X → Set E) →o (X → Set E) where
  toFun G := F ⊓ fiberLowerLimit G
  monotone' _ _ h := inf_le_inf_left F (fiberLowerLimit_mono h)

/-- The greatest fixed point keeps all the lower hemicontinuous subcorrespondences of `F`. -/
@[expose] def lowerHemicontinuousKernel (F : X → Set E) : X → Set E :=
  (refineByFiberLowerLimit F).gfp

theorem lowerHemicontinuousKernel_eq_refinement (F : X → Set E) :
    lowerHemicontinuousKernel F = refineByFiberLowerLimit F (lowerHemicontinuousKernel F) :=
  (refineByFiberLowerLimit F).map_gfp.symm

theorem lowerHemicontinuousKernel_le (F : X → Set E) : lowerHemicontinuousKernel F ≤ F := by
  rw [lowerHemicontinuousKernel_eq_refinement F]
  exact inf_le_left

theorem lowerHemicontinuous_lowerHemicontinuousKernel (F : X → Set E) :
    LowerHemicontinuous (lowerHemicontinuousKernel F) := by
  apply lowerHemicontinuous_iff_le_fiberLowerLimit.mpr
  conv_lhs => rw [lowerHemicontinuousKernel_eq_refinement F]
  exact inf_le_right

theorem lowerHemicontinuousKernel_le_fiberLowerLimit (F : X → Set E) :
    lowerHemicontinuousKernel F ≤ fiberLowerLimit F :=
  (lowerHemicontinuous_iff_le_fiberLowerLimit.mp (lowerHemicontinuous_lowerHemicontinuousKernel F)).trans
    (fiberLowerLimit_mono (lowerHemicontinuousKernel_le F))

/-- Every lower hemicontinuous minorant of `F` is contained in its kernel. -/
theorem le_lowerHemicontinuousKernel {F G : X → Set E}
    (hG : LowerHemicontinuous G) (hGF : G ≤ F) : G ≤ lowerHemicontinuousKernel F :=
  (refineByFiberLowerLimit F).le_gfp
    (le_inf hGF (lowerHemicontinuous_iff_le_fiberLowerLimit.mp hG))

theorem lowerHemicontinuousKernel_eq_self_iff {F : X → Set E} :
    lowerHemicontinuousKernel F = F ↔ LowerHemicontinuous F := by
  constructor
  · intro h
    exact h ▸ lowerHemicontinuous_lowerHemicontinuousKernel F
  · intro h
    exact le_antisymm (lowerHemicontinuousKernel_le F) (le_lowerHemicontinuousKernel h le_rfl)

/-- Closed constraints give closed values of the largest lower hemicontinuous minorant. -/
theorem isClosed_lowerHemicontinuousKernel {F : X → Set E} (hF : ∀ x, IsClosed (F x)) (x : X) :
    IsClosed (lowerHemicontinuousKernel F x) := by
  have heq := congrFun (lowerHemicontinuousKernel_eq_refinement F) x
  rw [heq]
  exact (hF x).inter (isClosed_fiberLowerLimit _ x)

variable [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Lower limits preserve convexity. A neighborhood of a convex combination
contains the combinations of points from neighborhoods of the two inputs. -/
theorem convex_fiberLowerLimit {F : X → Set E} (hF : ∀ x, Convex ℝ (F x)) (x : X) :
    Convex ℝ (fiberLowerLimit F x) := by
  intro y hy z hz a b ha hb hab U hU hyz
  have hc : Continuous (fun p : E × E ↦ a • p.1 + b • p.2) :=
    (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  obtain ⟨V, W, hVo, hWo, hyV, hzW, hVW⟩ := isOpen_prod_iff.mp (hU.preimage hc) y z hyz
  filter_upwards [hy V hVo hyV, hz W hWo hzW] with q ⟨v, hv, hvV⟩ ⟨w, hw, hwW⟩
  exact ⟨a • v + b • w, hF q hv hw ha hb hab, hVW (mk_mem_prod hvV hwW)⟩

/-- Convex constraints give convex values of the largest lower hemicontinuous minorant. -/
theorem convex_lowerHemicontinuousKernel {F : X → Set E} (hF : ∀ x, Convex ℝ (F x)) (x : X) :
    Convex ℝ (lowerHemicontinuousKernel F x) := by
  have hK := lowerHemicontinuous_lowerHemicontinuousKernel F
  have hle := le_lowerHemicontinuousKernel hK.convexHull
    (fun z ↦ convexHull_min (lowerHemicontinuousKernel_le F z) (hF z))
  have heq := (hle x).antisymm (subset_convexHull ℝ (lowerHemicontinuousKernel F x))
  exact heq ▸ convex_convexHull ℝ (lowerHemicontinuousKernel F x)

end LowerHemicontinuousKernel

section SelectionKernel

variable {X E : Type*} [TopologicalSpace X]

/-- Every continuous selection of a correspondence already takes values in its
largest lower hemicontinuous subcorrespondence. -/
theorem mem_lowerHemicontinuousKernel_of_selection [TopologicalSpace E] {F : X → Set E}
    {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (x : X) : f x ∈ lowerHemicontinuousKernel F x :=
  le_lowerHemicontinuousKernel f.continuous.lowerHemicontinuous
    (fun z ↦ singleton_subset_iff.mpr (hf z)) x (mem_singleton _)

variable [T2Space X] [ParacompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A closed convex correspondence admits a continuous selection exactly when
its largest lower hemicontinuous subcorrespondence has nonempty values. -/
theorem exists_selection_iff_nonempty_lowerHemicontinuousKernel {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : C(X, E), ∀ x, f x ∈ F x) ↔ ∀ x, (lowerHemicontinuousKernel F x).Nonempty := by
  constructor
  · rintro ⟨f, hf⟩ x
    exact ⟨f x, mem_lowerHemicontinuousKernel_of_selection hf x⟩
  · intro hne
    obtain ⟨f, hf, hmem⟩ := (lowerHemicontinuous_lowerHemicontinuousKernel F).exists_continuous_selection
      hne (convex_lowerHemicontinuousKernel hconv) (isClosed_lowerHemicontinuousKernel hclosed)
    exact ⟨⟨f, hf⟩, fun x ↦ lowerHemicontinuousKernel_le F x (hmem x)⟩

/-- When the kernel is nonempty everywhere, a closed-set prescription extends if and
only if its values lie in the kernel. The resulting selection takes values in `F`. -/
theorem exists_selection_extend_iff_mem_lowerHemicontinuousKernel {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hne : ∀ x, (lowerHemicontinuousKernel F x).Nonempty)
    {A : Set X} (hA : IsClosed A) (g : C(A, E)) :
    (∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g) ↔
      ∀ a : A, g a ∈ lowerHemicontinuousKernel F a.val := by
  constructor
  · rintro ⟨f, hf, rfl⟩ a
    exact mem_lowerHemicontinuousKernel_of_selection hf a.val
  · intro hg
    obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend
      (lowerHemicontinuous_lowerHemicontinuousKernel F) hne
      (isClosed_lowerHemicontinuousKernel hclosed) (convex_lowerHemicontinuousKernel hconv) hA hg
    exact ⟨f, fun x ↦ lowerHemicontinuousKernel_le F x (hf x), hfg⟩

/-- In a `T₁` domain the kernel records the attainable values of continuous
selections, provided that it has nonempty values everywhere. -/
theorem lowerHemicontinuousKernel_eq_selection_values {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hne : ∀ x, (lowerHemicontinuousKernel F x).Nonempty) (x : X) :
    lowerHemicontinuousKernel F x = {y | ∃ f : C(X, E), (∀ z, f z ∈ F z) ∧ f x = y} := by
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf, hfg⟩ := (exists_selection_extend_iff_mem_lowerHemicontinuousKernel
      hclosed hconv hne (isClosed_singleton (x := x)) (ContinuousMap.const _ y)).mpr
        (fun a ↦ by simpa only [ContinuousMap.const_apply, mem_singleton_iff.mp a.property] using hy)
    exact ⟨f, hf, DFunLike.congr_fun hfg ⟨x, mem_singleton x⟩⟩
  · rintro ⟨f, hf, rfl⟩
    exact mem_lowerHemicontinuousKernel_of_selection hf x

end SelectionKernel

section RealIntervalKernel

variable {X : Type*} [TopologicalSpace X]

private theorem clamp_mem_of_ordConnected {S : Set ℝ} (hS : OrdConnected S)
    {l r v w : ℝ} (hv : v ∈ S ∩ Ioo l r) (hw : w ∈ S) : max l (min r w) ∈ S := by
  by_cases hl : w < l
  · rw [max_eq_left ((min_le_right r w).trans hl.le)]
    exact hS.out hw hv.1 ⟨hl.le, hv.2.1.le⟩
  by_cases hr : r < w
  · rw [min_eq_left hr.le, max_eq_right (hv.2.1.le.trans hv.2.2.le)]
    exact hS.out hv.1 hw ⟨hv.2.2.le, hr.le⟩
  rwa [min_eq_right (le_of_not_gt hr), max_eq_right (le_of_not_gt hl)]

/-- If the lower limits of real interval fibers are everywhere nonempty, they
form a lower hemicontinuous correspondence. An interval hit by all nearby
fibers gives a continuous clipping map preserving those fibers. -/
theorem lowerHemicontinuous_fiberLowerLimit_of_ordConnected {F : X → Set ℝ}
    (hc : ∀ x, OrdConnected (F x)) (hne : ∀ x, (fiberLowerLimit F x).Nonempty) :
    LowerHemicontinuous (fiberLowerLimit F) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hy, hyU⟩
  obtain ⟨a, b, ⟨hay, hyb⟩, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hyU)
  obtain ⟨l, hal, hly⟩ := exists_between hay
  obtain ⟨r, hyr, hrb⟩ := exists_between hyb
  have hlr : l ≤ r := (hly.trans hyr).le
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (hy (Ioo l r) isOpen_Ioo ⟨hly, hyr⟩)
  let c (w : ℝ) : ℝ := max l (min r w)
  have hccont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  refine Filter.mem_of_superset (hVo.mem_nhds hxV) fun q hq ↦ ?_
  obtain ⟨z, hz⟩ := hne q
  have hcU : c z ∈ U := habU ⟨hal.trans_le (le_max_left _ _),
    (max_le hlr (min_le_left _ _)).trans_lt hrb⟩
  refine ⟨c z, ?_, hcU⟩
  intro W hW hzW
  have hw := hz (c ⁻¹' W) (hW.preimage hccont) hzW
  filter_upwards [hw, hVo.mem_nhds hq] with p ⟨w, hwF, hwW⟩ hpV
  obtain ⟨v, hv⟩ := hV hpV
  exact ⟨c w, clamp_mem_of_ordConnected (hc p) hv hwF, hwW⟩

/-- For closed interval constraints with nonempty lower limits, one refinement
already gives the greatest lower hemicontinuous subcorrespondence. -/
theorem lowerHemicontinuousKernel_eq_fiberLowerLimit_of_realConvex {F : X → Set ℝ}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hne : ∀ x, (fiberLowerLimit F x).Nonempty) :
    lowerHemicontinuousKernel F = fiberLowerLimit F :=
  le_antisymm (lowerHemicontinuousKernel_le_fiberLowerLimit F)
    (le_lowerHemicontinuousKernel
      (lowerHemicontinuous_fiberLowerLimit_of_ordConnected (fun x ↦ (hconv x).ordConnected) hne)
      (fun x ↦ fiberLowerLimit_subset_of_isClosed (hclosed x)))

/-- Michael's closed-interval selection theorem and Example 1.3* give an exact extension test
for arbitrary closed interval constraints on a normal countably paracompact space. Normality
suffices for compact intervals. The lower limits must be nonempty everywhere, and each
prescribed value must lie in the lower limit at its point. -/
theorem exists_real_interval_selection_extend_iff_forall_mem_fiberLowerLimit [NormalSpace X]
    {F : X → Set ℝ} (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hX : CountablyParacompactSpace X ∨ ∀ x, IsCompact (F x))
    {A : Set X} (hA : IsClosed A) (g : C(A, ℝ)) :
    (∃ f : C(X, ℝ), (∀ x, f x ∈ F x) ∧ f.restrict A = g) ↔
      (∀ x, (fiberLowerLimit F x).Nonempty) ∧ ∀ a : A, g a ∈ fiberLowerLimit F a.val := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hm (x : X) : f x ∈ fiberLowerLimit F x :=
      lowerHemicontinuousKernel_le_fiberLowerLimit F x (mem_lowerHemicontinuousKernel_of_selection hf x)
    exact ⟨fun x ↦ ⟨f x, hm x⟩, fun a ↦ hm a.val⟩
  · rintro ⟨hne, hg⟩
    let K := fiberLowerLimit F
    have hKF (x : X) : K x ⊆ F x := fiberLowerLimit_subset_of_isClosed (hclosed x)
    have hKo : LowerHemicontinuous K :=
      lowerHemicontinuous_fiberLowerLimit_of_ordConnected (fun x ↦ (hconv x).ordConnected) hne
    have hKc (x : X) : Convex ℝ (K x) := by
      change Convex ℝ (fiberLowerLimit F x)
      rw [← lowerHemicontinuousKernel_eq_fiberLowerLimit_of_realConvex hclosed hconv hne]
      exact convex_lowerHemicontinuousKernel hconv x
    suffices ∃ f : C(X, ℝ), (∀ x, f x ∈ K x) ∧ f.restrict A = g by
      obtain ⟨f, hf, hfg⟩ := this
      exact ⟨f, fun x ↦ hKF x (hf x), hfg⟩
    rcases hX with hpar | hcomp
    · let _ := hpar
      exact exists_selection_extend_of_value_property
        (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S ∧ IsClosed S)
        (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y, isClosed_singleton⟩)
        (fun G hG hP ↦ exists_selection_of_countablyParacompactSpace hG
          (fun x ↦ (hP x).1) (fun x ↦ (hP x).2.1) (fun x ↦ (hP x).2.2))
        hKo (fun x ↦ ⟨hne x, hKc x, isClosed_fiberLowerLimit F x⟩) hA hg
    · exact exists_selection_extend_of_value_property
        (P := fun _ S ↦ S.Nonempty ∧ Convex ℝ S ∧ IsCompact S)
        (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y, isCompact_singleton⟩)
        (fun G hG hP ↦ exists_selection_of_separableSpace hG
          (fun x ↦ (hP x).1) (fun x ↦ (hP x).2.1) (fun x ↦ Or.inl (hP x).2.2))
        hKo (fun x ↦ ⟨hne x, hKc x, (hcomp x).of_isClosed_subset
          (isClosed_fiberLowerLimit F x) (hKF x)⟩) hA hg

end RealIntervalKernel

section RelativeCharacterization

variable {X : Type u} [TopologicalSpace X] [T1Space X]

/-- Theorem 3.2″ with closed-set prescription. This combines statements (1)
and (2) on p. 792 of Michael's *Some extension theorems for continuous
functions*. The extension implication is also Theorem 1 of his 1954 ICM
announcement, pp. 241–242. -/
theorem paracompactHausdorff_iff_hasClosedConvexSelectionExtensions :
    (T2Space X ∧ ParacompactSpace X) ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        ∀ {A : Set X}, IsClosed A → ∀ {g : C(A, E)}, (∀ a : A, g a ∈ F a.val) →
          ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  constructor
  · rintro ⟨hT2, hpara⟩ E _ _ _ F hF hne hclosed hconv A hA g hg
    exact exists_continuous_selection_extend hF hne hclosed hconv hA hg
  · intro h
    apply paracompactHausdorff_iff_hasClosedConvexSelections.mpr
    intro E _ _ _ F hF hne hclosed hconv
    obtain ⟨f, hf, _⟩ := h E F hF hne hclosed hconv (A := ∅) isClosed_empty
      (g := ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩

end RelativeCharacterization

section CompactValues

open TopologicalSpace
open scoped BoundedContinuousFunction lp Pointwise

variable {X : Type u} [TopologicalSpace X]

/-- The compact-or-whole selection property used in Michael's characterization
of collectionwise normality. -/
@[expose] def HasCompactOrWholeConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x) ∨ F x = univ) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The compact convex selection property for separable Banach targets. -/
@[expose] def HasSeparableCompactConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The selection property for nonempty compact convex values in arbitrary
Banach targets. -/
@[expose] def HasCompactConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The selection property for nonempty open convex values in Banach targets. -/
@[expose] def HasOpenConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsOpen (F x)) → ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- A constant specified on each member of a discrete family is continuous
on the union. -/
theorem exists_continuous_on_discrete_family {ι E : Type*} [TopologicalSpace E]
    {K : ι → Set X} (hK : IsDiscreteFamily K) (a : ι → E) :
    ∃ g : C((⋃ i, K i : Set X), E), ∀ i (x : (⋃ j, K j : Set X)), x.val ∈ K i → g x = a i := by
  classical
  let A := ⋃ i, K i
  let label (x : A) : ι := (mem_iUnion.mp x.property).choose
  have hlabel (x : A) : x.val ∈ K (label x) := (mem_iUnion.mp x.property).choose_spec
  have hconst (x : A) : ∀ᶠ y in 𝓝 x, label y = label x := by
    obtain ⟨N, hNo, hxN, hN⟩ := hK x.val
    have hpre : Subtype.val ⁻¹' N ∈ 𝓝 x :=
      (hNo.preimage continuous_subtype_val).mem_nhds hxN
    filter_upwards [hpre] with y hy
    exact hN ⟨y.val, hy, hlabel y⟩ ⟨x.val, hxN, hlabel x⟩
  let g : C(A, E) := ⟨fun x ↦ a (label x), continuous_iff_continuousAt.mpr fun x ↦
    tendsto_const_nhds.congr' ((hconst x).mono fun y hy ↦ (congrArg a hy).symm)⟩
  refine ⟨g, fun i x hx ↦ ?_⟩
  have heq : label x = i := by
    by_contra hne
    exact disjoint_left.mp (hK.pairwise_disjoint hne) (hlabel x) hx
  change a (label x) = a i
  rw [heq]

/-- A discrete closed family encodes prescribed constants into a single
correspondence with a common value off the union of the family. -/
private theorem exists_prescribed_family {ι E : Type*} [TopologicalSpace E]
    {K : ι → Set X} (hK : IsDiscreteFamily K) (hKc : ∀ i, IsClosed (K i)) (a : ι → E)
    {S : Set E} (ha : ∀ i, a i ∈ S) :
    ∃ F : X → Set E, LowerHemicontinuous F ∧
      (∀ i x, x ∈ K i → F x = {a i}) ∧ ∀ x, (∃ i, F x = {a i}) ∨ F x = S := by
  let A := ⋃ i, K i
  have hA : IsClosed A := hK.locallyFinite.isClosed_iUnion hKc
  obtain ⟨g, hg⟩ := exists_continuous_on_discrete_family hK a
  let F := prescribeOn (fun _ ↦ S) A g
  have hgS (x : A) : g x ∈ S := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    rw [hg i x hi]
    exact ha i
  have hon (i : ι) (x : X) (hx : x ∈ K i) : F x = {a i} := by
    have hxA : x ∈ A := mem_iUnion_of_mem i hx
    rw [show F x = {g ⟨x, hxA⟩} from prescribeOn_of_mem hxA, hg i ⟨x, hxA⟩ hx]
  refine ⟨F, lowerHemicontinuous_prescribeOn LowerHemicontinuous.const hA g.continuous hgS,
    hon, fun x ↦ ?_⟩
  by_cases hx : x ∈ A
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl ⟨i, hon i x hi⟩
  · exact Or.inr (prescribeOn_of_notMem hx)

/-- An extension property for Banach targets in universe `v`. -/
@[expose] def HasBanachExtensions (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Set X), IsClosed A → ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g

/-- Two disjoint closed sets form a discrete family. -/
private theorem discrete_closed_pair {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : IsDiscreteFamily (fun i : Bool ↦ if i then B else A) := by
  intro x
  by_cases hx : x ∈ A
  · refine ⟨Bᶜ, hB.isOpen_compl, disjoint_left.mp hAB hx, ?_⟩
    intro i hi j hj
    have heq (k : Bool) (hk : (Bᶜ ∩ (if k then B else A)).Nonempty) : k = false := by
      cases k
      · rfl
      · obtain ⟨y, hy, hyB⟩ := hk
        exact (hy hyB).elim
    exact (heq i hi).trans (heq j hj).symm
  · refine ⟨Aᶜ, hA.isOpen_compl, hx, ?_⟩
    intro i hi j hj
    have heq (k : Bool) (hk : (Aᶜ ∩ (if k then B else A)).Nonempty) : k = true := by
      cases k
      · obtain ⟨y, hy, hyA⟩ := hk
        exact (hy hyA).elim
      · rfl
    exact (heq i hi).trans (heq j hj).symm

private theorem normalSpace_of_disjointOpenExpansions {ι : Type v} [Nontrivial ι]
    (h : HasDisjointOpenExpansions X ι) : NormalSpace X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let e : Bool ↪ ι := ⟨fun i ↦ if i then b else a, by
    intro i j hij
    cases i <;> cases j <;> simp_all⟩
  constructor
  intro A B hA hB hAB
  obtain ⟨G, hGo, hKG, hGd⟩ := h.of_embedding e (fun i ↦ if i then B else A)
    (discrete_closed_pair hA hB hAB) (by intro i; cases i <;> simp [hA, hB])
  exact ⟨G false, G true, hGo _, hGo _, hKG false, hKG true, hGd (by decide)⟩

/-- Preimages of disjoint unit balls about the unit vectors give the
expansion. The centers have ℓ¹ distance two. -/
private theorem disjoint_expansion_of_vertex_balls {ι : Type v} {K : ι → Set X}
    (f : C(X, ℓ¹(ι, ℝ))) (hf : ∀ i x, x ∈ K i → f x ∈ Metric.ball (vertex i) 1) :
    ∃ G : ι → Set X, (∀ i, IsOpen (G i)) ∧ (∀ i, K i ⊆ G i) ∧
      Pairwise (fun i j ↦ Disjoint (G i) (G j)) := by
  let G (i : ι) := f ⁻¹' Metric.ball (vertex i) 1
  refine ⟨G, fun _ ↦ Metric.isOpen_ball.preimage f.continuous, hf, ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  have hdist : 2 ≤ dist (vertex i) (vertex j) := by
    classical
    let z := vertex i - vertex j
    have hi : z i = 1 := by simp [z, vertex, hij]
    have hj : z j = -1 := by simp [z, vertex, hij.symm]
    have hsum := lp.hasSum_norm_one z
    have hle := hsum.summable.sum_le_tsum ({i, j} : Finset ι)
      (fun k _ ↦ norm_nonneg (z k))
    rw [hsum.tsum_eq, Finset.sum_insert (by simpa using hij), Finset.sum_singleton, hi, hj] at hle
    simpa only [dist_eq_norm, z, norm_one, norm_neg, one_add_one_eq_two] using hle
  have hxi' := Metric.mem_ball.mp hxi
  have hxj' := Metric.mem_ball.mp hxj
  linarith [dist_triangle (vertex i) (f x) (vertex j), dist_comm (vertex i) (f x)]

private theorem disjoint_expansion_of_vertex_values {ι : Type v} {K : ι → Set X}
    (f : C(X, ℓ¹(ι, ℝ))) (hf : ∀ i x, x ∈ K i → f x = vertex i) :
    ∃ G : ι → Set X, (∀ i, IsOpen (G i)) ∧ (∀ i, K i ⊆ G i) ∧
      Pairwise (fun i j ↦ Disjoint (G i) (G j)) :=
  disjoint_expansion_of_vertex_balls f fun i x hx ↦ hf i x hx ▸ Metric.mem_ball_self (by norm_num)

private theorem disjointOpenExpansions_of_compactOrWholeSelections {ι : Type v}
    (select : ∀ F : X → Set (ℓ¹(ι, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x) ∨ F x = univ) →
        ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, f x ∈ F x) :
    HasDisjointOpenExpansions X ι := by
  intro K hK hKc
  obtain ⟨F, hF, hon, hcases⟩ := exists_prescribed_family hK hKc
    (vertex : ι → ℓ¹(ι, ℝ)) (S := univ) (fun _ ↦ mem_univ _)
  have hvals (x : X) : (F x).Nonempty ∧ Convex ℝ (F x) ∧ (IsCompact (F x) ∨ F x = univ) := by
    rcases hcases x with ⟨i, hi⟩ | hi
    · rw [hi]
      exact ⟨singleton_nonempty _, convex_singleton _, Or.inl isCompact_singleton⟩
    · rw [hi]
      exact ⟨univ_nonempty, convex_univ, Or.inr rfl⟩
  obtain ⟨f, hf⟩ := select F hF (fun x ↦ (hvals x).1) (fun x ↦ (hvals x).2.1)
    (fun x ↦ (hvals x).2.2)
  exact disjoint_expansion_of_vertex_values f (fun i x hx ↦ by
    simpa only [hon i x hx, mem_singleton_iff] using hf x)

/-- The collectionwise normal characterization in §3 restricted to a fixed
infinite cardinality, for compact convex fibers or the whole target. -/
theorem disjointOpenExpansions_iff_compactOrWholeConvexSelections
    (ι : Type v) [Infinite ι] :
    HasDisjointOpenExpansions X ι ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (b : ι → E), DenseRange b →
          ∀ F : X → Set E, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
            (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x) ∨ F x = univ) →
              ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · intro h E _ _ _ b hb F hF hne hconv hcomp
    let : NormalSpace X := normalSpace_of_disjointOpenExpansions h
    exact exists_selection_of_disjointOpenExpansions hb h hF hne hconv hcomp
  · intro h
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    exact disjointOpenExpansions_of_compactOrWholeSelections (h _ b hb)

/-- A compact-or-whole selection property gives a disjoint open expansion by
taking preimages of separated balls around the unit vectors of ℓ¹. -/
theorem collectionwiseNormal_of_hasCompactOrWholeConvexSelections
    (h : HasCompactOrWholeConvexSelections.{u, u} X) : CollectionwiseNormalSpace X := by
  constructor
  intro ι K hKc hK
  exact disjointOpenExpansions_of_compactOrWholeSelections (h (ℓ¹(ι, ℝ))) K hK hKc

/-- The bounded approximate selection test for disjoint expansions of a
fixed infinite size. A prescribed vertex on each member of a discrete
closed family tests the expansion even at error strictly below one. -/
theorem disjointOpenExpansions_iff_compactOrUnitBallConvexApproxSelections_lp
    (ι : Type v) [Infinite ι] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    HasDisjointOpenExpansions X ι ↔
      ∀ F : X → Set (ℓ¹(ι, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
        (∀ x, IsCompact (F x) ∨ F x = Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  constructor
  · intro h F hF hne hconv _ hcomp
    let : NormalSpace X := normalSpace_of_disjointOpenExpansions h
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    obtain ⟨f, hf⟩ := exists_selection_of_disjointOpenExpansions_of_compact_or_movingClosedBall
      hb h hF hne hconv (ContinuousMap.const X 0) (ContinuousMap.const X 1) (fun _ ↦ zero_le_one)
      hcomp
    exact ⟨f, fun x ↦ ⟨f x, hf x, dist_self (f x) ▸ hε₀⟩⟩
  · intro select K hK hKc
    let B := Metric.closedBall (0 : ℓ¹(ι, ℝ)) 1
    have hv (i : ι) : vertex i ∈ B := by
      classical
      change vertex i ∈ Metric.closedBall 0 1
      rw [mem_closedBall_zero_iff]
      simp [vertex, lp.norm_single (p := 1) one_pos]
    obtain ⟨F, hF, hon, hcases⟩ := exists_prescribed_family hK hKc vertex hv
    have hval (x : X) : (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ B ∧
        (IsCompact (F x) ∨ F x = B) := by
      rcases hcases x with ⟨i, hi⟩ | hi
      · rw [hi]
        exact ⟨singleton_nonempty _, convex_singleton _, singleton_subset_iff.mpr (hv i),
          Or.inl isCompact_singleton⟩
      · rw [hi]
        exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall _ _,
          Subset.rfl, Or.inr rfl⟩
    obtain ⟨f, hf⟩ := select F hF (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1)
      (fun x ↦ (hval x).2.2.1) (fun x ↦ (hval x).2.2.2)
    apply disjoint_expansion_of_vertex_balls f
    intro i x hx
    obtain ⟨y, hy, hdist⟩ := hf x
    rw [hon i x hx, mem_singleton_iff] at hy
    exact Metric.mem_ball.mpr (hy ▸ hdist.trans_le hε₁)

/-- Selection for open convex values in arbitrary Banach spaces forces
collectionwise normality. Thicken each prescribed singleton in the
compact-or-whole test to an open ball of radius one half. -/
theorem collectionwiseNormal_of_hasOpenConvexSelections
    (h : HasOpenConvexSelections.{u, u} X) : CollectionwiseNormalSpace X := by
  classical
  constructor
  intro ι K hKc hK
  obtain ⟨F, hF, hon, hcases⟩ := exists_prescribed_family hK hKc
    (vertex : ι → ℓ¹(ι, ℝ)) (S := univ) (fun _ ↦ mem_univ _)
  let B : Set (ℓ¹(ι, ℝ)) := Metric.ball 0 (1 / 2)
  let G (x : X) := F x + B
  have hB : (0 : ℓ¹(ι, ℝ)) ∈ B := Metric.mem_ball_self (by norm_num)
  have hgraph : HasOpenCGraph G :=
    hF.hasOpenCGraph_of_add_hasOpenCGraph (.const Metric.isOpen_ball)
  have hvals (x : X) : (F x).Nonempty ∧ Convex ℝ (F x) := by
    rcases hcases x with ⟨i, hi⟩ | hi
    · rw [hi]
      exact ⟨singleton_nonempty _, convex_singleton _⟩
    · rw [hi]
      exact ⟨univ_nonempty, convex_univ⟩
  obtain ⟨f, hf⟩ := h _ G hgraph.hasOpenLowerSections.lowerHemicontinuous
    (fun x ↦ (hvals x).1.add ⟨0, hB⟩) (fun x ↦ (hvals x).2.add (convex_ball _ _))
    (fun x ↦ hgraph.preimage ((continuous_const (y := x)).prodMk continuous_id))
  apply disjoint_expansion_of_vertex_balls f
  intro i x hx
  obtain ⟨a, ha, b, hb, hab⟩ := hf x
  rw [hon i x hx, mem_singleton_iff] at ha
  rw [← hab, ha, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact (show ‖b‖ < (1 / 2 : ℝ) by simpa only [B, Metric.mem_ball, dist_zero_right] using hb)
    |>.trans (by norm_num)

private theorem disjointOpenExpansions_of_boundedUnitExtensions {ι : Type v}
    (extend : ∀ (A : Set X), IsClosed A → ∀ g : C(A, ℓ¹(ι, ℝ)),
      (∀ a, ‖g a‖ ≤ 1) → ∃ f : C(X, ℓ¹(ι, ℝ)), f.restrict A = g) :
    HasDisjointOpenExpansions X ι := by
  classical
  intro K hK hKc
  let A := ⋃ i, K i
  have hA : IsClosed A := hK.locallyFinite.isClosed_iUnion hKc
  obtain ⟨g, hg⟩ := exists_continuous_on_discrete_family hK (vertex : ι → ℓ¹(ι, ℝ))
  have hunit (a : A) : ‖g a‖ ≤ 1 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp a.property
    rw [hg i a hi]
    change ‖lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ)‖ ≤ 1
    rw [lp.norm_single (by norm_num), norm_one]
  obtain ⟨f, hf⟩ := extend A hA g hunit
  apply disjoint_expansion_of_vertex_values f
  intro i x hx
  let a : A := ⟨x, mem_iUnion_of_mem i hx⟩
  change f.restrict A a = vertex i
  rw [hf]
  exact hg i a hx

/-- Banach-valued extension from closed subsets forces collectionwise
normality. The test only extends maps taking values in unit vectors. -/
theorem collectionwiseNormal_of_hasBanachExtensions (h : HasBanachExtensions.{u, u} X) :
    CollectionwiseNormalSpace X := by
  constructor
  intro ι K hKc hK
  exact disjointOpenExpansions_of_boundedUnitExtensions
    (fun A hA g _ ↦ h (ℓ¹(ι, ℝ)) A hA g) K hK hKc

private theorem disjointOpenExpansions_of_boundedExtensions_lp {ι : Type v}
    (extend : ∀ (A : Set X), IsClosed A → ∀ g : A →ᵇ ℓ¹(ι, ℝ),
      ∃ f : X →ᵇ ℓ¹(ι, ℝ), f.domRestrict A = g) : HasDisjointOpenExpansions X ι := by
  apply disjointOpenExpansions_of_boundedUnitExtensions
  intro A hA g hg
  let b := BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous 1 hg
  obtain ⟨f, hf⟩ := extend A hA b
  exact ⟨f.toContinuousMap, ContinuousMap.ext fun a ↦ DFunLike.congr_fun hf a⟩

/-- In the extension characterization of collectionwise normality in §3,
extensions of bounded maps into the ℓ¹ test spaces suffice. -/
theorem collectionwiseNormal_of_boundedExtensions_lp
    (extend : ∀ (ι : Type u) (A : Set X), IsClosed A → ∀ g : A →ᵇ ℓ¹(ι, ℝ),
      ∃ f : X →ᵇ ℓ¹(ι, ℝ), f.domRestrict A = g) : CollectionwiseNormalSpace X := by
  constructor
  intro ι K hKc hK
  exact disjointOpenExpansions_of_boundedExtensions_lp (extend ι) K hK hKc

/-- Bounded extension in a single separable Banach space implies normality.
Two of the vertices of ℓ¹(ℕ) separate disjoint closed sets. -/
theorem normalSpace_of_boundedExtensions_lpNat
    (extend : ∀ (A : Set X), IsClosed A → ∀ g : A →ᵇ ℓ¹(ℕ, ℝ),
      ∃ f : X →ᵇ ℓ¹(ℕ, ℝ), f.domRestrict A = g) : NormalSpace X :=
  normalSpace_of_disjointOpenExpansions (disjointOpenExpansions_of_boundedExtensions_lp extend)

/-- For each infinite cardinality, disjoint open expansions of discrete
closed families are equivalent to extension into Banach targets with
a dense family of that size. -/
theorem disjointOpenExpansions_iff_banachExtensions (ι : Type v) [Infinite ι] :
    HasDisjointOpenExpansions X ι ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (b : ι → E), DenseRange b →
          ∀ (A : Set X), IsClosed A → ∀ g : C(A, E), ∃ f : C(X, E), f.restrict A = g := by
  constructor
  · intro h E _ _ _ b hb A hA g
    let : NormalSpace X := normalSpace_of_disjointOpenExpansions h
    obtain ⟨f, _, hf⟩ := exists_selection_extend_of_value_property
      (P := fun (_ : X) (s : Set E) ↦ s.Nonempty ∧ Convex ℝ s ∧ (IsCompact s ∨ s = univ))
      (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩)
      (fun _ hF hP ↦ exists_selection_of_disjointOpenExpansions hb h hF
        (fun x ↦ (hP x).1) (fun x ↦ (hP x).2.1) (fun x ↦ (hP x).2.2))
      (F := fun _ ↦ univ) LowerHemicontinuous.const
      (fun _ ↦ ⟨univ_nonempty, convex_univ, Or.inr rfl⟩) hA (g := g) (fun _ ↦ mem_univ _)
    exact ⟨f, hf⟩
  · intro extend
    obtain ⟨b, hb⟩ := exists_denseRange_lpOne (ι := ι)
    exact disjointOpenExpansions_of_boundedUnitExtensions (fun A hA g _ ↦ extend _ b hb A hA g)

/-- Michael's collectionwise normal selection equivalence.
Collectionwise normality is equivalent to continuous selection for all lower
hemicontinuous convex correspondences into Banach spaces whose values are
nonempty compact sets or the whole space. -/
theorem collectionwiseNormal_iff_hasCompactOrWholeConvexSelections :
    CollectionwiseNormalSpace X ↔ HasCompactOrWholeConvexSelections.{u, u} X := by
  refine ⟨?_, collectionwiseNormal_of_hasCompactOrWholeConvexSelections⟩
  intro h E _ _ _ F hF hne hconv hcap
  have : CollectionwiseNormalSpace X := h
  exact exists_selection_of_collectionwiseNormal h hF hne hconv hcap

/-- The collectionwise-normal characterization in Michael's §3 still
holds when every test fiber lies in the closed unit ball and is either
compact or that entire ball. It is enough to test the ℓ¹ targets. -/
theorem collectionwiseNormal_iff_hasCompactOrClosedUnitBallSelections_lp :
    CollectionwiseNormalSpace X ↔
      ∀ (ι : Type u) (F : X → Set (ℓ¹(ι, ℝ))), LowerHemicontinuous F →
        (∀ x, (F x).Nonempty) → (∀ x, Convex ℝ (F x)) →
          (∀ x, F x ⊆ Metric.closedBall 0 1) →
            (∀ x, IsCompact (F x) ∨ F x = Metric.closedBall 0 1) →
              ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro h ι F hF hne hconv _ hcomp
    exact exists_selection_of_collectionwiseNormal_of_compact_or_closedBall h hF hne hconv
      zero_le_one hcomp
  · intro select
    constructor
    intro ι K hKc hK
    let B := Metric.closedBall (0 : ℓ¹(ι, ℝ)) 1
    have hv (i : ι) : vertex i ∈ B := by
      classical
      change vertex i ∈ Metric.closedBall 0 1
      rw [mem_closedBall_zero_iff]
      simp [vertex, lp.norm_single (p := 1) one_pos]
    obtain ⟨F, hF, hon, hcases⟩ := exists_prescribed_family hK hKc
      (vertex : ι → ℓ¹(ι, ℝ)) hv
    have hval (x : X) : (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ B ∧
        (IsCompact (F x) ∨ F x = B) := by
      rcases hcases x with ⟨i, hi⟩ | hi
      · rw [hi]
        exact ⟨singleton_nonempty _, convex_singleton _, singleton_subset_iff.mpr (hv i),
          Or.inl isCompact_singleton⟩
      · rw [hi]
        exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall _ _,
          Subset.rfl, Or.inr rfl⟩
    obtain ⟨f, hf⟩ := select ι F hF (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1)
      (fun x ↦ (hval x).2.2.1) (fun x ↦ (hval x).2.2.2)
    exact disjoint_expansion_of_vertex_values f fun i x hx ↦ by
      simpa only [hon i x hx, mem_singleton_iff] using hf x

private theorem normalSpace_of_realCompactSelections
    (select : ∀ F : X → Set ℝ, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x)) → ∃ f : C(X, ℝ), ∀ x, f x ∈ F x) :
    NormalSpace X := by
  constructor
  intro A B hA hB hd
  let K (i : Bool) := if i then B else A
  let a (i : Bool) : ℝ := if i then 1 else 0
  have hKc (i : Bool) : IsClosed (K i) := by cases i <;> simp [K, hA, hB]
  obtain ⟨F, hF, hon, hcases⟩ := exists_prescribed_family
    (discrete_closed_pair hA hB hd) hKc a (S := Icc 0 1) (fun i ↦ by cases i <;> simp [a])
  have hval (x : X) : (F x).Nonempty ∧ Convex ℝ (F x) ∧ IsCompact (F x) := by
    rcases hcases x with ⟨i, hi⟩ | hi
    · rw [hi]
      exact ⟨singleton_nonempty _, convex_singleton _, isCompact_singleton⟩
    · rw [hi]
      exact ⟨nonempty_Icc.mpr zero_le_one, convex_Icc _ _, isCompact_Icc⟩
  obtain ⟨f, hf⟩ := select F hF (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1)
    (fun x ↦ (hval x).2.2)
  refine ⟨f ⁻¹' Iio (1 / 2), f ⁻¹' Ioi (1 / 2), isOpen_Iio.preimage f.continuous,
    isOpen_Ioi.preimage f.continuous, ?_, ?_, disjoint_left.mpr fun _ hx hy ↦ (not_lt_of_gt hx) hy⟩
  · intro x hx
    have hfx : f x = 0 := by simpa [hon false x hx, a] using hf x
    change f x < 1 / 2
    rw [hfx]
    norm_num
  · intro x hx
    have hfx : f x = 1 := by simpa [hon true x hx, a] using hf x
    change 1 / 2 < f x
    rw [hfx]
    norm_num

/-- The compact convex selection property for separable targets characterizes
normality. For the reverse implication, the compact interval $[0,1]$ is
enough, with the values prescribed as opposite endpoints on disjoint closed sets. -/
theorem normalSpace_iff_hasSeparableCompactConvexSelections :
    NormalSpace X ↔ HasSeparableCompactConvexSelections.{u, v} X := by
  constructor
  · intro h E _ _ _ _ F hF hne hconv hcap
    have : NormalSpace X := h
    exact exists_selection_of_separableSpace hF hne hconv (fun x ↦ Or.inl (hcap x))
  · intro h
    apply normalSpace_of_realCompactSelections
    intro F hF hne hconv hcomp
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let G (x : X) : Set (ULift.{v} ℝ) := e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hne' (x : X) : (G x).Nonempty := (hne x).image _
    have hconv' (x : X) : Convex ℝ (G x) := (hconv x).linear_image e.symm.toLinearMap
    have hcomp' (x : X) : IsCompact (G x) := (hcomp x).image e.symm.continuous
    obtain ⟨f, hf⟩ := h (ULift.{v} ℝ) G hG hne' hconv' hcomp'
    refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf x
    change e (f x) ∈ F x
    rw [← hfy, e.apply_symm_apply]
    exact hy

/-- For separable Banach targets, normality is equivalent to the
selection property for nonempty compact convex fibers or a fixed
closed unit ball. The converse already follows from the compact
interval test in the real line. -/
theorem normalSpace_iff_hasSeparableCompactOrClosedUnitBallSelections :
    NormalSpace X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          (∀ x, Convex ℝ (F x)) →
            (∀ x, IsCompact (F x) ∨ F x = Metric.closedBall 0 1) →
              ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · intro h E _ _ _ _ F hF hne hconv hcomp
    have : NormalSpace X := h
    exact exists_selection_of_normalSpace_of_compact_or_closedBall hF hne hconv zero_le_one hcomp
  · intro h
    apply normalSpace_of_realCompactSelections
    intro F hF hne hconv hcomp
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let G : X → Set (ULift.{v} ℝ) := fun x ↦ e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hne' (x : X) : (G x).Nonempty := (hne x).image _
    have hconv' (x : X) : Convex ℝ (G x) := (hconv x).linear_image e.symm.toLinearMap
    have hcomp' (x : X) : IsCompact (G x) := (hcomp x).image e.symm.continuous
    obtain ⟨f, hf⟩ := h (ULift.{v} ℝ) G hG hne' hconv'
      (fun x ↦ Or.inl (hcomp' x))
    refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf x
    change e (f x) ∈ F x
    rw [← hfy, e.apply_symm_apply]
    exact hy

/-- Compact-valued counterpart of the selection characterizations in §3.
Selection for all nonempty compact convex Banach-valued correspondences is
equivalent to normality and locally finite refinability of point-finite open
covers. The corresponding cover simplex has finitely many active vertices
in each fiber. -/
theorem normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} X ↔
      HasCompactConvexSelections.{u, u} X := by
  constructor
  · rintro ⟨hNormal, hRefine⟩ E _ _ _ F hF hne hconv hcomp
    exact exists_selection_of_pointFiniteCoverRefinements hRefine hF hne hconv hcomp
  · intro select
    have hNormal := normalSpace_of_realCompactSelections fun F hF hne hconv hcomp ↦ by
      let e : ULift.{u} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
      let G (x : X) : Set (ULift.{u} ℝ) := ULift.up '' F x
      have hG : LowerHemicontinuous G :=
        lowerHemicontinuous_image_of_continuous continuous_uliftUp hF
      obtain ⟨g, hg⟩ := select _ G hG (fun x ↦ (hne x).image _)
        (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
        (fun x ↦ (hcomp x).image continuous_uliftUp)
      refine ⟨⟨fun x ↦ (g x).down, continuous_uliftDown.comp g.continuous⟩, fun x ↦ ?_⟩
      obtain ⟨y, hy, heq⟩ := hg x
      change (g x).down ∈ F x
      exact congrArg ULift.down heq ▸ hy
    refine ⟨hNormal, fun ι U hU hcover hfinite ↦ ?_⟩
    obtain ⟨f, hf⟩ := select (ℓ¹(ι, ℝ)) (coverSimplex U) (coverSimplex_lowerHemicontinuous hU)
      (coverSimplex_nonempty hcover) (fun _ ↦ (convex_convexHull ℝ _).closure)
      (fun x ↦ coverSimplex_isCompact (hfinite x))
    exact locallyFinite_refinement_of_coverSimplex_selection hf

/-- Closed real interval selection, including closed half-lines and the real line. -/
@[expose] def HasClosedRealSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : X → Set ℝ, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
    (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → ∃ f : C(X, ℝ), ∀ x, f x ∈ F x

private theorem countablyParacompactSpace_of_continuous_majorants
    (majorant : ∀ a : X → ℝ, UpperSemicontinuous a → ∃ g : C(X, ℝ), ∀ x, a x ≤ g x) :
    CountablyParacompactSpace X := by
  classical
  rw [countablyParacompactSpace_iff_monotone_open_cover]
  intro W hWo hWm hWc
  let hW := iUnion_eq_univ_iff.mp hWc
  let n (x : X) := Nat.find (hW x)
  have hn (x : X) : x ∈ W (n x) := Nat.find_spec (hW x)
  have hlt (a : ℝ) : {x | (n x : ℝ) < a} = ⋃ k : {k : ℕ // (k : ℝ) < a}, W k := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion_of_mem ⟨n x, hx⟩ (hn x)
    · intro hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
      have hnk : n x ≤ k.val := Nat.find_le hxk
      exact (show (n x : ℝ) ≤ k.val by exact_mod_cast hnk).trans_lt k.property
  have hnupper : UpperSemicontinuous (fun x ↦ (n x : ℝ)) := by
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro a
    change IsOpen {x | (n x : ℝ) < a}
    rw [hlt]
    exact isOpen_iUnion fun k ↦ hWo k
  obtain ⟨g, hg⟩ := majorant (fun x ↦ (n x : ℝ)) hnupper
  let K (k : ℕ) := g ⁻¹' Iic (k : ℝ)
  have hK (k : ℕ) : IsClosed (K k) := isClosed_Iic.preimage g.continuous
  refine ⟨K, hK, ?_, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  · intro k x hx
    have hle : (n x : ℝ) ≤ k := (hg x).trans (mem_Iic.mp hx)
    exact hWm (by exact_mod_cast hle) (hn x)
  · obtain ⟨k, hk⟩ := exists_nat_gt (g x)
    refine ⟨k, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_Iio.preimage g.continuous).mem_nhds hk)
      (preimage_mono Iio_subset_Iic_self)

/-- Testing only correspondences of closed upper rays suffices to recover the
countable paracompactness condition on the source. -/
theorem countablyParacompactSpace_of_hasClosedRealSelections (h : HasClosedRealSelections X) :
    CountablyParacompactSpace X := by
  apply countablyParacompactSpace_of_continuous_majorants
  intro a ha
  let F (x : X) : Set ℝ := Ici (a x)
  have hopen : HasOpenLowerSections (fun x ↦ Ioi (a x)) :=
    hasOpenLowerSections_iff_isOpen.mpr fun y ↦ ha.isOpen_preimage y
  have hF : LowerHemicontinuous F := by
    simpa only [F, closure_Ioi] using hopen.lowerHemicontinuous.closure
  exact h F hF (fun x ↦ ⟨a x, le_rfl⟩) (fun _ ↦ isClosed_Ici) (fun _ ↦ convex_Ici _)

/-- A countable open cover carrying continuous local choices suffices for
continuous selection into convex values on a countably paracompact normal
domain. The candidate maps are defined on the entire domain. -/
theorem exists_selection_of_countable_open_cover [NormalSpace X] [CountablyParacompactSpace X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x))
    {ι : Type*} [Countable ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) (a : ι → C(X, E)) (ha : ∀ i x, x ∈ U i → a i x ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨V, hVo, hVcov, hVf, hVU⟩ := CountablyParacompactSpace.precise_refinement U hU hcover
  exact exists_selection_of_openCover_refinement hconv hVo hVcov hVf hVU
    (fun i ↦ a i) (fun i ↦ (a i).continuous.continuousOn) ha

/-- The countable-cover selection argument applies when an indexed countable
family of constant choices meets all convex fibers with open lower sections. -/
theorem exists_selection_of_openLowerSections_of_countable_range
    [NormalSpace X] [CountablyParacompactSpace X]
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [Countable ι] {F : X → Set E}
    (hF : HasOpenLowerSections F) (hconv : ∀ x, Convex ℝ (F x))
    (a : ι → E) (ha : ∀ x, ∃ i, a i ∈ F x) : ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_countable_open_cover (U := fun i ↦ {x | a i ∈ F x}) hconv
    (fun i ↦ hF.isOpen (a i)) (iUnion_eq_univ_iff.mpr ha)
    (fun i ↦ ContinuousMap.const X (a i)) (fun _ _ h ↦ h)

private theorem hasOpenLowerSections_Ioo {a b : X → ℝ}
    (ha : UpperSemicontinuous a) (hb : LowerSemicontinuous b) :
    HasOpenLowerSections (fun x ↦ Ioo (a x) (b x)) :=
  hasOpenLowerSections_iff_isOpen.mpr fun y ↦ (ha.isOpen_preimage y).inter (hb.isOpen_preimage y)

/-- Strict continuous insertion between real semicontinuous bounds
characterizes normality together with countable paracompactness. -/
theorem countablyParacompactNormal_iff_hasStrictRealInsertion :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ a b : X → ℝ, UpperSemicontinuous a → LowerSemicontinuous b →
        (∀ x, a x < b x) → ∃ f : C(X, ℝ), ∀ x, a x < f x ∧ f x < b x := by
  constructor
  · rintro ⟨hNormal, hParacompact⟩ a b ha hb hab
    exact exists_selection_of_openLowerSections_of_countable_range (hasOpenLowerSections_Ioo ha hb)
      (fun _ ↦ convex_Ioo _ _) Rat.cast (fun x ↦ exists_rat_btwn (hab x))
  · intro h
    constructor
    · constructor
      intro A B hA hB hd
      classical
      let a : X → ℝ := B.indicator (fun _ ↦ 1)
      let b : X → ℝ := fun x ↦ 2 + A.indicator (fun _ ↦ -1) x
      have ha : UpperSemicontinuous a := hB.upperSemicontinuous_indicator zero_le_one
      have hb : LowerSemicontinuous b :=
        lowerSemicontinuous_const.add (hA.lowerSemicontinuous_indicator (by norm_num))
      have hab (x : X) : a x < b x := by
        by_cases hx : x ∈ A
        · have hxB : x ∉ B := fun h ↦ disjoint_left.mp hd hx h
          simp [a, b, hx, hxB]
        · by_cases hxB : x ∈ B <;> norm_num [a, b, hx, hxB]
      obtain ⟨f, hf⟩ := h a b ha hb hab
      refine ⟨f ⁻¹' Iio 1, f ⁻¹' Ioi 1, isOpen_Iio.preimage f.continuous,
        isOpen_Ioi.preimage f.continuous, ?_, ?_,
        disjoint_left.mpr fun _ hx hy ↦ (mem_Iio.mp hx).not_gt (mem_Ioi.mp hy)⟩
      · intro x hx
        have hfx := (hf x).2
        change f x < 1
        norm_num [b, hx] at hfx
        exact hfx
      · intro x hx
        simpa [a, hx] using (hf x).1
    · apply countablyParacompactSpace_of_continuous_majorants
      intro a ha
      let c (x : X) : ℝ := 1 + max (a x) 0
      have hc : UpperSemicontinuous c :=
        upperSemicontinuous_const.add (ha.sup upperSemicontinuous_const)
      have hcpos (x : X) : 0 < c x := by dsimp [c]; positivity
      let b (x : X) : ℝ := (c x)⁻¹
      have hb : LowerSemicontinuous b := by
        intro x r hr
        by_cases hrpos : 0 < r
        · have hrx := (lt_inv_comm₀ hrpos (hcpos x)).mp hr
          filter_upwards [hc x _ hrx] with y hy
          exact (lt_inv_comm₀ hrpos (hcpos y)).mpr hy
        · exact Eventually.of_forall fun y ↦ (le_of_not_gt hrpos).trans_lt (inv_pos.mpr (hcpos y))
      obtain ⟨g, hg⟩ := h (fun _ ↦ 0) b upperSemicontinuous_const hb (fun x ↦ inv_pos.mpr (hcpos x))
      refine ⟨⟨fun x ↦ (g x)⁻¹, g.continuous.inv₀ fun x ↦ (hg x).1.ne'⟩, fun x ↦ ?_⟩
      have hle := inv_anti₀ (hg x).1 (hg x).2.le
      change (b x)⁻¹ ≤ (g x)⁻¹ at hle
      rw [show (b x)⁻¹ = c x by simp [b]] at hle
      change a x ≤ (g x)⁻¹
      have hax : a x ≤ c x := (le_max_left (a x) (0 : ℝ)).trans (by dsimp [c]; linarith)
      exact hax.trans hle

/-- Among correspondences with open lower sections, having a fixed countable
set that meets all convex fibers gives exactly the selection property of
normal countably paracompact spaces. -/
theorem countablyParacompactNormal_iff_hasOpenLowerSectionConvexSelections_of_countable_range :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ (E : Type v) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
        [ContinuousSMul ℝ E] (F : X → Set E), HasOpenLowerSections F →
        (∀ x, Convex ℝ (F x)) → (∃ D : Set E, D.Countable ∧ ∀ x, (F x ∩ D).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hP⟩ E _ _ _ _ _ F hF hconv ⟨D, hD, hmeet⟩
    have : Countable D := hD.to_subtype
    refine exists_selection_of_openLowerSections_of_countable_range hF hconv
      (Subtype.val : D → E) (fun x ↦ ?_)
    obtain ⟨y, hyF, hyD⟩ := hmeet x
    exact ⟨⟨y, hyD⟩, hyF⟩
  · intro h
    apply countablyParacompactNormal_iff_hasStrictRealInsertion.mpr
    intro a b ha hb hab
    let F (x : X) : Set (ULift.{v} ℝ) := ULift.down ⁻¹' Ioo (a x) (b x)
    have hF : HasOpenLowerSections F :=
      hasOpenLowerSections_iff_isOpen.mpr fun y ↦ (hasOpenLowerSections_Ioo ha hb).isOpen y.down
    let L : ULift.{v} ℝ →ₗ[ℝ] ℝ := ⟨⟨ULift.down, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let q (r : ℚ) : ULift.{v} ℝ := ULift.up (r : ℝ)
    have hmeet (x : X) : (F x ∩ range q).Nonempty := by
      obtain ⟨r, hr⟩ := exists_rat_btwn (hab x)
      exact ⟨q r, hr, mem_range_self _⟩
    obtain ⟨f, hf⟩ := h _ F hF (fun x ↦ (convex_Ioo _ _).linear_preimage L)
      ⟨range q, countable_range q, hmeet⟩
    exact ⟨⟨fun x ↦ (f x).down, continuous_uliftDown.comp f.continuous⟩, hf⟩

/-- Normality and countable paracompactness are precisely the conditions for
closed convex real selections. In the forward direction every separable real
Banach target is allowed by `exists_selection_of_countablyParacompactSpace`. -/
theorem countablyParacompactNormal_iff_hasClosedRealSelections :
    NormalSpace X ∧ CountablyParacompactSpace X ↔ HasClosedRealSelections X := by
  constructor
  · rintro ⟨hnormal, hcp⟩ F hF hne hc hv
    have : NormalSpace X := hnormal
    have : CountablyParacompactSpace X := hcp
    exact exists_selection_of_countablyParacompactSpace hF hne hv hc
  · intro h
    refine ⟨normalSpace_of_realCompactSelections ?_, countablyParacompactSpace_of_hasClosedRealSelections h⟩
    exact fun F hF hne hconv hcompact ↦ h F hF hne (fun x ↦ (hcompact x).isClosed) hconv

/-- The countable-paracompactness characterization for all separable Banach
targets. The converse already follows by testing the real line. -/
theorem countablyParacompactNormal_iff_hasSeparableClosedConvexSelections :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hn, hp⟩ E _ _ _ _ F hF hne hclosed hconv
    have : NormalSpace X := hn
    have : CountablyParacompactSpace X := hp
    exact exists_selection_of_countablyParacompactSpace hF hne hconv hclosed
  · intro h
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    exact countablyParacompactNormal_iff_hasClosedRealSelections.mpr
      (fun F hF hne hclosed hconv ↦ by
        let G : X → Set (ULift.{v} ℝ) := fun x ↦ e.symm '' F x
        have hG : LowerHemicontinuous G :=
          lowerHemicontinuous_image_of_continuous e.symm.continuous hF
        obtain ⟨f, hf⟩ := h (ULift.{v} ℝ) G hG
          (fun x ↦ (hne x).image _) (fun x ↦ e.symm.toHomeomorph.isClosedMap _ (hclosed x))
          (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
        refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
        obtain ⟨y, hy, hfy⟩ := hf x
        change e (f x) ∈ F x
        rw [← hfy, e.apply_symm_apply]
        exact hy)

/-- The bounded separable version of Michael's closed convex selection
characterization. Approximate selections at distance less than any
fixed positive tolerance at most one already suffice. -/
theorem countablyParacompactNormal_iff_hasClosedConvexApproxSelections_unitBall_lpNat
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(ℕ, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  rw [countablyParacompactSpace_iff_precise_refinement]
  simpa only [HasLocallyFiniteOpenRefinements, true_implies] using
    (normalSpace_and_openRefinements_iff_closedConvexApproxSelections_lp (X := X) ℕ hε₀ hε₁)

/-- Exact selection for bounded closed convex fibers in a single
separable Banach space also characterizes normal countably paracompact spaces. -/
theorem countablyParacompactNormal_iff_hasClosedConvexSelections_unitBall_lpNat :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ F : X → Set (ℓ¹(ℕ, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hP⟩ F hF hne hclosed hconv _
    let : NormalSpace X := hN
    let : CountablyParacompactSpace X := hP
    let : SeparableSpace (ℓ¹(ℕ, ℝ)) := lp.separableSpace (by simp)
    exact exists_selection_of_countablyParacompactSpace hF hne hconv hclosed
  · intro select
    apply (countablyParacompactNormal_iff_hasClosedConvexApproxSelections_unitBall_lpNat
      zero_lt_one le_rfl).mpr
    intro F hF hne hclosed hconv hbound
    obtain ⟨f, hf⟩ := select F hF hne hclosed hconv hbound
    exact ⟨f, fun x ↦ ⟨f x, hf x, by simp⟩⟩

/-- The normal-space characterization for separable Banach targets still holds
when the whole space is allowed as well as the compact convex sets. -/
theorem normalSpace_iff_hasSeparableCompactOrWholeConvexSelections :
    NormalSpace X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x) ∨ F x = univ) →
            ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · intro h E _ _ _ _ F hF hne hconv hcomp
    have : NormalSpace X := h
    exact exists_selection_of_separableSpace hF hne hconv hcomp
  · intro h
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    exact normalSpace_of_realCompactSelections (fun F hF hne hconv hc ↦ by
      let G : X → Set (ULift.{v} ℝ) := fun x ↦ e.symm '' F x
      have hG : LowerHemicontinuous G :=
        lowerHemicontinuous_image_of_continuous e.symm.continuous hF
      obtain ⟨f, hf⟩ := h (ULift.{v} ℝ) G hG
        (fun x ↦ (hne x).image _) (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
        (fun x ↦ Or.inl ((hc x).image e.symm.continuous))
      refine ⟨⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩, fun x ↦ ?_⟩
      obtain ⟨y, hy, hfy⟩ := hf x
      change e (f x) ∈ F x
      rw [← hfy, e.apply_symm_apply]
      exact hy)

end CompactValues

section SeparableValues

open TopologicalSpace
open scoped lp

variable {X : Type u} [TopologicalSpace X]

/-- Closed convex selection with a separability condition on each fiber. -/
@[expose] def HasFiberwiseSeparableClosedConvexSelections (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → (∀ x, IsSeparable (F x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x

omit [TopologicalSpace X] in
private theorem coverSimplex_isSeparable {ι : Type*} {U : ι → Set X} {x : X}
    (h : {i | x ∈ U i}.Countable) : IsSeparable (coverSimplex U x) := by
  have hspan := ((h.image (vertex : ι → ℓ¹(ι, ℝ))).isSeparable.span (R := ℝ)).closure
  exact hspan.mono (closure_mono
    (convexHull_min (Submodule.subset_span (R := ℝ)) (Submodule.convex _)))

/-- The bounded approximation test for point-countable covers. Any fixed
positive error at most one gives the same condition on the source. -/
theorem normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberApproxSelections_lp
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ↔
      ∀ (ι : Type v) (F : X → Set (ℓ¹(ι, ℝ))), LowerHemicontinuous F →
        (∀ x, (F x).Nonempty) → (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) →
        (∀ x, IsSeparable (F x)) → (∀ x, F x ⊆ Metric.closedBall 0 1) →
          ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  constructor
  · rintro ⟨hN, hX⟩ ι F hF hne hclosed hconv hsep _
    obtain ⟨f, hf⟩ := exists_selection_of_pointCountableCoverRefinements hX hF hne hconv hclosed hsep
    exact ⟨f, fun x ↦ ⟨f x, hf x, by simpa⟩⟩
  · intro select
    have htest (ι : Type v) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
        (hcover : ⋃ i, U i = univ) (hcnt : PointCountable U) :
        ∃ f : C(X, ℓ¹(ι, ℝ)), ∀ x, ∃ z ∈ coverSimplex U x, dist (f x) z < ε :=
      select ι (coverSimplex U) (coverSimplex_lowerHemicontinuous hU)
        (coverSimplex_nonempty hcover) (fun _ ↦ isClosed_closure)
        (fun _ ↦ (convex_convexHull ℝ _).closure)
        (fun x ↦ coverSimplex_isSeparable (hcnt x)) (coverSimplex_subset_closedBall U)
    refine ⟨normalSpace_of_coverSimplex_approximations (ι := ULift.{v} Bool) hε₁
      (fun _ ↦ inferInstance) (fun U hU hc hf ↦ htest _ U hU hc (fun x ↦ (hf x).countable)), ?_⟩
    intro ι U hU hc hcnt
    obtain ⟨f, hf⟩ := htest ι U hU hc hcnt
    exact locallyFinite_refinement_of_coverSimplex_approximation hU (fun x ↦ by
      obtain ⟨z, hz, hd⟩ := hf x
      exact ⟨z, hz, hd.trans_le hε₁⟩)

/-- Normality and locally finite refinability of point-countable covers
characterize selection for closed convex separable fibers in arbitrary
real Banach targets. This combines the compact-fiber and separable-target
cover arguments of §3. -/
theorem normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ↔
      HasFiberwiseSeparableClosedConvexSelections.{u, v} X := by
  constructor
  · rintro ⟨hN, hX⟩ E _ _ _ F hF hne hclosed hconv hsep
    exact exists_selection_of_pointCountableCoverRefinements hX hF hne hconv hclosed hsep
  · intro select
    apply (normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberApproxSelections_lp
      zero_lt_one le_rfl).mpr
    intro ι F hF hne hclosed hconv hsep _
    obtain ⟨f, hf⟩ := select _ F hF hne hclosed hconv hsep
    exact ⟨f, fun x ↦ ⟨f x, hf x, by simp⟩⟩

/-- Selecting in the unit ball of `ℓ¹(X)` suffices for the separable-fiber
test. A point-countable cover can be indexed by points of the domain by
assigning exactly one representative to each chosen cover label. -/
theorem normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections_unitBall_lp :
    NormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, u} X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → (∀ x, IsSeparable (F x)) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hX⟩ F hF hne hclosed hconv hsep _
    let : NormalSpace X := hN
    exact exists_selection_of_pointCountableCoverRefinements hX hF hne hconv hclosed hsep
  · intro select
    have simplex (U : X → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
        (hcnt : PointCountable U) : ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ coverSimplex U x :=
      select (coverSimplex U) (coverSimplex_lowerHemicontinuous hU) (coverSimplex_nonempty hc)
        (fun _ ↦ isClosed_closure) (fun _ ↦ (convex_convexHull ℝ _).closure)
        (fun x ↦ coverSimplex_isSeparable (hcnt x)) (coverSimplex_subset_closedBall U)
    refine ⟨normalSpace_of_coverSimplex_approximations (ε := 1) le_rfl id ?_, ?_⟩
    · intro U hU hc hf
      obtain ⟨f, hf⟩ := simplex U hU hc (fun x ↦ (hf x).countable)
      exact ⟨f, fun x ↦ ⟨f x, hf x, by simp⟩⟩
    · intro ι U hU hc hcnt
      classical
      choose i hi using iUnion_eq_univ_iff.mp hc
      let label := Set.rangeFactorization i
      let rep := Function.surjInv (Set.rangeFactorization_surjective (f := i))
      have hrep : Function.RightInverse rep label := Function.rightInverse_surjInv _
      let W (y : X) : Set X := if rep (label y) = y then U (i y) else ∅
      have hmem {x y : X} : x ∈ W y ↔ rep (label y) = y ∧ x ∈ U (i y) := by
        by_cases h : rep (label y) = y <;> simp [W, h]
      have hW (y : X) : IsOpen (W y) := by
        by_cases h : rep (label y) = y <;> simp [W, h, hU]
      have hWc : ⋃ y, W y = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
        have hr := hrep (label x)
        have hiRep : i (rep (label x)) = i x := congrArg Subtype.val hr
        exact ⟨rep (label x), hmem.mpr ⟨congrArg rep hr, hiRep.symm ▸ hi x⟩⟩
      have hWcnt (x : X) : {y | x ∈ W y}.Countable := by
        refine MapsTo.countable_of_injOn (f := i) (t := {j | x ∈ U j})
          (fun _ hy ↦ (hmem.mp hy).2) ?_ (hcnt x)
        intro a ha b hb hab
        exact (hmem.mp ha).1.symm.trans
          ((congrArg rep (Subtype.ext hab)).trans (hmem.mp hb).1)
      obtain ⟨f, hf⟩ := simplex W hW hWc hWcnt
      obtain ⟨V, hVo, hVc, hVf, hVW⟩ := locallyFinite_refinement_of_coverSimplex_selection hf
      refine ⟨fun j ↦ ⋃ y, ⋃ (_ : i y = j), V y,
        fun _ ↦ isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ hVo y, ?_, ?_, ?_⟩
      · rw [iUnion_eq_univ_iff]
        intro x
        obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.mp hVc x
        exact ⟨i y, mem_iUnion_of_mem y (mem_iUnion_of_mem rfl hy)⟩
      · intro x
        obtain ⟨N, hN, hNV⟩ := hVf x
        refine ⟨N, hN, (hNV.image i).subset ?_⟩
        simp only [subset_def, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_iUnion]
        rintro j ⟨z, ⟨y, rfl, hz⟩, hzN⟩
        exact mem_image_of_mem i ⟨z, hz, hzN⟩
      · intro j x hx
        obtain ⟨y, hy⟩ := mem_iUnion.mp hx
        obtain ⟨heq, hxV⟩ := mem_iUnion.mp hy
        exact heq ▸ (hmem.mp (hVW y hxV)).2

/-- The point-countable cover criterion extends selections prescribed on
closed subsets, also in real Fréchet targets. -/
theorem exists_separableFiber_selection_extend_of_pointCountableCoverRefinements
    [NormalSpace X] (hX : HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X)
    {E : Type v} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [T2Space E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E]
    [CompleteSpace E] {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) (hsep : ∀ x, IsSeparable (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  refine exists_selection_extend_of_value_property
    (P := fun _ S ↦ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ IsSeparable S)
    (fun _ y ↦ ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y,
      (countable_singleton y).isSeparable⟩) (fun G hG h ↦ ?_) hF
    (fun x ↦ ⟨hne x, hclosed x, hconv x, hsep x⟩) hA hg
  exact exists_selection_of_pointCountableCoverRefinements hX hG (fun x ↦ (h x).1)
    (fun x ↦ (h x).2.2.1) (fun x ↦ (h x).2.1) (fun x ↦ (h x).2.2.2)

/-- On a meta-Lindelöf space the separable-fiber selection criterion is
equivalent to normality and paracompactness. -/
theorem paracompactNormal_iff_hasSeparableFiberSelections_of_metaLindelof [MetaLindelofSpace X] :
    NormalSpace X ∧ ParacompactSpace X ↔ HasFiberwiseSeparableClosedConvexSelections.{u, u} X := by
  rw [← normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h ι U hU hc _
    let : ParacompactSpace X := h
    exact precise_refinement U hU hc
  · intro h
    constructor
    intro ι U hU hc
    obtain ⟨V, hVo, hVc, hVp, hVU⟩ := MetaLindelofSpace.precise_refinement U hU hc
    obtain ⟨W, hWo, hWc, hWf, hWV⟩ := h ι V hVo hVc hVp
    exact ⟨ι, W, hWo, hWc, hWf, fun i ↦ ⟨i, (hWV i).trans (hVU i)⟩⟩

end SeparableValues

section CountablyCompactSelections

open TopologicalSpace
open scoped lp

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Only finitely many members of a locally finite family in a countably
compact space are nonempty. -/
theorem finite_nonempty_of_locallyFinite_of_countablyCompactSpace [CountablyCompactSpace X]
    {V : ι → Set X} (hV : LocallyFinite V) : {i | (V i).Nonempty}.Finite := by
  classical
  by_contra h
  let S := {i | (V i).Nonempty}
  let a : ℕ ↪ S := (show S.Infinite from h).natEmbedding
  choose x hx using fun n ↦ (a n).property
  obtain ⟨y, -, hy⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨W, hW, hVW⟩ := hV y
  have hfreq := Nat.frequently_atTop_iff_infinite.mp (hy.frequently hW)
  have hinj : Function.Injective (fun n ↦ (a n).val) :=
    Subtype.val_injective.comp a.injective
  exact hfreq ((hVW.preimage hinj.injOn).subset fun n hn ↦ ⟨x n, hx n, hn⟩)

/-- A point-countable open cover of a countably compact space has a finite
subcover. If there were none, a sequence of points could eventually avoid
every member of the cover that contains any of its terms. A cluster point
of the sequence would lie in a member visited infinitely often. -/
theorem exists_finite_open_subcover_of_pointCountable [CountablyCompactSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcount : PointCountable U) : ∃ s : Finset ι, ⋃ i ∈ s, U i = univ := by
  classical
  by_contra! h
  have hmiss (s : Finset ι) : ∃ x : X, ∀ i ∈ s, x ∉ U i := by
    by_contra! hx
    refine h s (eq_univ_iff_forall.mpr fun x ↦ ?_)
    obtain ⟨i, hi, hxi⟩ := hx x
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  choose outside houtside using hmiss
  have hnonempty (x : X) : {i | x ∈ U i}.Nonempty :=
    iUnion_eq_univ_iff.mp hcover x
  choose label hlabel using fun x ↦ (hcount x).exists_eq_range (hnonempty x)
  let state : ℕ → Finset ι × Finset X := Nat.rec (∅, ∅) fun n p ↦
    let seen := insert (outside p.1) p.2
    let scheduled := seen.biUnion (fun x ↦ (Finset.range (n + 1)).image (label x))
    (p.1 ∪ scheduled, seen)
  let a (n : ℕ) := outside (state n).1
  have hlabels : Monotone (fun n ↦ (state n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    exact Finset.subset_union_left
  have hseen : Monotone (fun n ↦ (state n).2) := by
    apply monotone_nat_of_le_succ
    intro n
    exact Finset.subset_insert _ _
  obtain ⟨x, -, hx⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt a
    (Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover x
  have hfreq := hx.frequently ((hU i).mem_nhds hi)
  obtain ⟨n, hn⟩ := hfreq.exists
  obtain ⟨k, hk⟩ := (hlabel (a n) ▸ hn : i ∈ range (label (a n)))
  let m := max (n + 1) (k + 1)
  have ham : a n ∈ (state m).2 :=
    hseen (le_max_left _ _) (Finset.mem_insert_self _ _)
  have him : i ∈ (state (m + 1)).1 := by
    change i ∈ (state m).1 ∪ (insert (a m) (state m).2).biUnion _
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨a n, Finset.mem_insert_of_mem ham,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
        ((Nat.lt_succ_self k).trans_le ((le_max_right _ _).trans (Nat.le_succ m))), hk⟩⟩
  obtain ⟨j, hj, hji⟩ := frequently_atTop.mp hfreq (m + 1)
  exact houtside (state j).1 i (hlabels hj him) hji

/-- Point-finite open covers of a countably compact space have a finite subcover. -/
theorem exists_finite_open_subcover_of_pointFinite [CountablyCompactSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hfinite : PointFinite U) : ∃ s : Finset ι, ⋃ i ∈ s, U i = univ :=
  exists_finite_open_subcover_of_pointCountable hU hcover hfinite.pointCountable

private theorem locallyFinite_refinement_of_finite_subcover {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) {s : Finset ι} (hs : ⋃ i ∈ s, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  classical
  let V (i : ι) := if i ∈ s then U i else ∅
  have hVo (i : ι) : IsOpen (V i) := by
    by_cases hi : i ∈ s <;> simp [V, hi, hU]
  have hVc : ⋃ i, V i = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs ▸ mem_univ x)
    exact ⟨i, by simpa [V, hi] using hxi⟩
  refine ⟨V, hVo, hVc, ?_, fun i ↦ ?_⟩
  · refine fun _ ↦ ⟨univ, univ_mem, s.finite_toSet.subset fun i hi ↦ ?_⟩
    change i ∈ s
    by_contra hnot
    simp [V, hnot] at hi
  · by_cases hi : i ∈ s <;> simp [V, hi]

/-- A countably compact space has locally finite refinements of open
covers whenever every point belongs to only finitely many members. -/
theorem pointFiniteCoverRefinements_of_countablyCompactSpace [CountablyCompactSpace X] :
    HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X := by
  intro ι U hU hcov hpf
  obtain ⟨s, hs⟩ := exists_finite_open_subcover_of_pointFinite hU hcov hpf
  exact locallyFinite_refinement_of_finite_subcover hU hs

/-- Countable compactness supplies locally finite refinements of
point-countable open covers. -/
theorem pointCountableCoverRefinements_of_countablyCompactSpace [CountablyCompactSpace X] :
    HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X := by
  intro ι U hU hcov hcnt
  obtain ⟨s, hs⟩ := exists_finite_open_subcover_of_pointCountable hU hcov hcnt
  exact locallyFinite_refinement_of_finite_subcover hU hs

/-- Countably compact spaces are countably paracompact, since their
countable open covers have finite subcovers. -/
theorem countablyParacompactSpace_of_countablyCompactSpace [CountablyCompactSpace X] :
    CountablyParacompactSpace X := by
  refine countablyParacompactSpace_iff_precise_refinement.mpr fun U hU hcov ↦ ?_
  obtain ⟨s, hs⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover hU
    (ge_of_eq hcov)
  exact locallyFinite_refinement_of_finite_subcover hU (univ_subset_iff.mp hs)

/-- In a countably compact normal space, a discrete closed family reduces
to finitely many nonempty members, which admit disjoint open expansions. -/
theorem collectionwiseNormalSpace_of_countablyCompactSpace
    [CountablyCompactSpace X] [NormalSpace X] : CollectionwiseNormalSpace X := by
  classical
  refine ⟨fun {ι F} hFc hFd ↦ ?_⟩
  let S := {i | (F i).Nonempty}
  let : Finite S :=
    (finite_nonempty_of_locallyFinite_of_countablyCompactSpace hFd.locallyFinite).to_subtype
  obtain ⟨W, hWo, hFW, hWd⟩ := exists_pairwiseDisjoint_open_of_countable_discrete
    (hFd.comp_injective (Subtype.val_injective (p := fun i ↦ i ∈ S)))
    (fun i ↦ hFc i.val)
  let U (i : ι) : Set X := if hi : i ∈ S then W ⟨i, hi⟩ else ∅
  refine ⟨U, fun i ↦ ?_, fun i x hx ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i ∈ S
    · simpa [U, hi] using hWo ⟨i, hi⟩
    · simp [U, hi]
  · have hi : i ∈ S := ⟨x, hx⟩
    simpa only [U, dite_eq_left hi] using hFW ⟨i, hi⟩ hx
  · change Disjoint (U i) (U j)
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hne : (⟨i, hi⟩ : S) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
      simpa only [U, dite_eq_left hi, dite_eq_left hj] using hWd hne
    · simp [U, hi, hj]
    · simp [U, hi, hj]
    · simp [U, hi, hj]

/-- On a countably compact space, approximating the simplex of an open
cover within distance strictly less than one forces a finite subcover. -/
private theorem exists_finite_subcover_of_coverSimplex_approximation [CountablyCompactSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {f : C(X, ℓ¹(ι, ℝ))}
    (hf : ∀ x, ∃ z ∈ coverSimplex U x, dist (f x) z < 1) :
    ∃ s : Finset ι, ⋃ i ∈ s, U i = univ := by
  obtain ⟨V, hVo, hVc, hVlf, hVU⟩ :=
    locallyFinite_refinement_of_coverSimplex_approximation hU hf
  obtain ⟨s, hs⟩ := exists_finite_open_subcover_of_pointFinite hVo hVc hVlf.point_finite
  refine ⟨s, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs ▸ mem_univ x)
  exact mem_iUnion₂.mpr ⟨i, hi, hVU i hxi⟩

/-- Compact convex values in real Banach targets admit selection on a
normal countably compact domain. -/
theorem hasCompactConvexSelections_of_countablyCompactSpace
    [CountablyCompactSpace X] [NormalSpace X] : HasCompactConvexSelections.{u, u} X :=
  normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mp
    ⟨inferInstance, pointFiniteCoverRefinements_of_countablyCompactSpace⟩

private theorem firstUncountableOrdinal_iUnion_Iio :
    (⋃ a : FirstUncountableOrdinal, Iio a) = univ := by
  refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
  have h := (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt x.property
  exact ⟨⟨Order.succ x.val, h⟩, Order.lt_succ x.val⟩

/-- The open-initial-segment cover of the countable ordinals defines values
in the closed unit ball of ℓ¹ on the countable ordinals. Its fibers are
nonempty, closed, and convex, and no continuous map approximates all of
them within distance strictly less than one. -/
theorem exists_closedConvex_unitBall_no_approxSelection_firstUncountableOrdinal :
    ∃ F : FirstUncountableOrdinal → Set (ℓ¹(FirstUncountableOrdinal, ℝ)),
      LowerHemicontinuous F ∧ (∀ x, (F x).Nonempty) ∧ (∀ x, IsClosed (F x)) ∧
        (∀ x, Convex ℝ (F x)) ∧ (∀ x, F x ⊆ Metric.closedBall 0 1) ∧
          ∀ f : C(FirstUncountableOrdinal, ℓ¹(FirstUncountableOrdinal, ℝ)),
            ∃ x, ∀ z ∈ F x, 1 ≤ dist (f x) z := by
  let U (a : FirstUncountableOrdinal) := Iio a
  have hU (a : FirstUncountableOrdinal) : IsOpen (U a) := isOpen_Iio
  let : CountablyCompactSpace FirstUncountableOrdinal := countablyCompactSpace_firstUncountableOrdinal
  refine ⟨coverSimplex U, coverSimplex_lowerHemicontinuous hU,
    coverSimplex_nonempty firstUncountableOrdinal_iUnion_Iio, (fun _ ↦ isClosed_closure),
    (fun _ ↦ (convex_convexHull ℝ _).closure), coverSimplex_subset_closedBall U, fun f ↦ ?_⟩
  by_contra! hf
  obtain ⟨s, hs⟩ := exists_finite_subcover_of_coverSimplex_approximation hU hf
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.mp (hs ▸ mem_univ b)
  exact (not_lt_of_ge (hb hi)) hbi

/-- On the countable ordinals the compact-or-whole selection property
holds, as does the closed convex selection property for separable targets.
The arbitrary Banach target property of Theorem 3.2″ fails. -/
theorem selection_properties_firstUncountableOrdinal :
    HasCompactOrWholeConvexSelections.{1, v} FirstUncountableOrdinal ∧
      (∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (F : FirstUncountableOrdinal → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → ∃ f : C(FirstUncountableOrdinal, E),
            ∀ x, f x ∈ F x) ∧
      ¬ HasClosedConvexSelections.{1, 1} FirstUncountableOrdinal := by
  let : CountablyCompactSpace FirstUncountableOrdinal := countablyCompactSpace_firstUncountableOrdinal
  let : NormalSpace FirstUncountableOrdinal := normalSpace_firstUncountableOrdinal
  let : CountablyParacompactSpace FirstUncountableOrdinal :=
    countablyParacompactSpace_of_countablyCompactSpace
  have hC : CollectionwiseNormalSpace FirstUncountableOrdinal :=
    collectionwiseNormalSpace_of_countablyCompactSpace
  refine ⟨fun E _ _ _ F hF hn hconv hc ↦ exists_selection_of_collectionwiseNormal hC hF hn hconv hc,
    fun E _ _ _ _ F hF hn hc hv ↦ exists_selection_of_countablyParacompactSpace hF hn hv hc, ?_⟩
  intro select
  obtain ⟨F, hF, hn, hc, hv, -, hFbad⟩ :=
    exists_closedConvex_unitBall_no_approxSelection_firstUncountableOrdinal
  obtain ⟨f, hf⟩ := select _ F hF hn hc hv
  obtain ⟨x, hx⟩ := hFbad f
  exact (not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one))
    (by simpa only [dist_self] using hx (f x) (hf x))

/-- The countable ordinals admit selection for all separable closed convex
fibers in arbitrary real Banach spaces. The bounded correspondence from
the initial-segment cover still rules out unrestricted selection. -/
theorem separableFiberSelections_firstUncountableOrdinal :
    HasFiberwiseSeparableClosedConvexSelections.{1, v} FirstUncountableOrdinal ∧
      ¬ HasClosedConvexSelections.{1, 1} FirstUncountableOrdinal := by
  let : CountablyCompactSpace FirstUncountableOrdinal := countablyCompactSpace_firstUncountableOrdinal
  exact ⟨normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mp
    ⟨normalSpace_firstUncountableOrdinal, pointCountableCoverRefinements_of_countablyCompactSpace⟩,
    selection_properties_firstUncountableOrdinal.{v}.2.2⟩

end CountablyCompactSelections

section BingSelections

open TopologicalSpace
open scoped lp

/-- The separable-target selection theorem of §3 with closed-set
prescription applies on every subspace of Bing's Example G. -/
theorem exists_selection_extend_separable_bingSubspace {D : Type u}
    {S : Set (BingExample D)} {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {F : S → Set E} (hF : LowerHemicontinuous F) (hn : ∀ x, (F x).Nonempty)
    (hc : ∀ x, IsClosed (F x)) (hv : ∀ x, Convex ℝ (F x))
    {A : Set S} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a) :
    ∃ f : C(S, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  refine exists_selection_extend_of_value_property (P := fun _ C ↦
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C) ?_ ?_ hF (fun x ↦ ⟨hn x, hc x, hv x⟩) hA hg
  · intro x y
    exact ⟨singleton_nonempty y, isClosed_singleton, convex_singleton y⟩
  · intro G hG h
    exact exists_selection_of_countablyParacompactSpace hG
      (fun x ↦ (h x).1) (fun x ↦ (h x).2.2) (fun x ↦ (h x).2.1)

/-- Exact compact-or-whole selection in arbitrary Banach targets fails on
Bing's Example G as soon as the distinguished points are uncountable. -/
theorem not_hasCompactOrWholeConvexSelections_bingExample {D : Type u} [Uncountable D] :
    ¬ HasCompactOrWholeConvexSelections.{u, u} (BingExample D) := by
  intro h
  exact BingExample.not_collectionwiseNormalSpace
    (collectionwiseNormal_of_hasCompactOrWholeConvexSelections h)

/-- On Bing's Example G, closed convex fibers admit continuous selection
in an arbitrary real Banach space if each fiber is separable. With
uncountably many distinguished points, the compact-or-whole selection
property in arbitrary Banach targets fails. -/
theorem separableFiberSelections_bingExample {D : Type u} [Uncountable D] :
    HasFiberwiseSeparableClosedConvexSelections.{u, v} (BingExample D) ∧
      ¬ HasCompactOrWholeConvexSelections.{u, u} (BingExample D) := by
  refine ⟨normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mp
    ⟨inferInstance, ?_⟩, not_hasCompactOrWholeConvexSelections_bingExample⟩
  intro ι
  exact BingExample.exists_locallyFinite_open_refinement_of_pointCountable

/-- Prescribed unit vectors on the distinguished points give the bounded
obstruction to collectionwise normal selection. Continuity at those points
prevents approximation with any error strictly below one. -/
theorem exists_singletonOrUnitBall_no_approxSelection_bingExample
    {D : Type u} [Uncountable D] :
    ∃ F : BingExample D → Set (ℓ¹(D, ℝ)), LowerHemicontinuous F ∧
      (∀ x, (∃ z ∈ Metric.closedBall 0 1, F x = {z}) ∨ F x = Metric.closedBall 0 1) ∧
      ∀ f : C(BingExample D, ℓ¹(D, ℝ)), ∃ d, ∀ z ∈ F (BingExample.marked d),
        1 ≤ dist (f (BingExample.marked d)) z := by
  let B := Metric.closedBall (0 : ℓ¹(D, ℝ)) 1
  have hv (d : D) : vertex d ∈ B := by
    classical
    change vertex d ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff]
    simp [vertex, lp.norm_single (p := 1) one_pos]
  obtain ⟨F, hF, hon, hFcases⟩ := exists_prescribed_family BingExample.isDiscreteFamily_marked
    (fun _ ↦ isClosed_singleton) (vertex : D → ℓ¹(D, ℝ)) hv
  refine ⟨F, hF, fun x ↦ (hFcases x).imp (fun ⟨d, hd⟩ ↦ ⟨vertex d, hv d, hd⟩) id, fun f ↦ ?_⟩
  have h : ∃ d, 1 ≤ dist (f (BingExample.marked d)) (vertex d) := by
    by_contra! hf
    obtain ⟨G, hGo, hGsub, hGdisj⟩ := disjoint_expansion_of_vertex_balls
      (K := fun d : D ↦ {BingExample.marked d}) f
      (fun d x hx ↦ (mem_singleton_iff.mp hx).symm ▸ Metric.mem_ball.mpr (hf d))
    exact not_countable (BingExample.countable_of_pairwiseDisjoint_of_mem_range_marked hGo hGdisj
      (fun d ↦ ⟨d, hGsub d (mem_singleton _)⟩))
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun z hz ↦ ?_⟩
  rw [hon d _ (mem_singleton _), mem_singleton_iff] at hz
  exact hz ▸ hd

/-- Perfect normality can coexist with the separable-fiber selection
property and failure of the compact-or-whole property for arbitrary
Banach targets. -/
theorem separableFiberSelections_bingPerfectExample {D : Type u} [Uncountable D] :
    PerfectlyNormalSpace (BingPerfectExample D) ∧
      HasFiberwiseSeparableClosedConvexSelections.{u, v} (BingPerfectExample D) ∧
      ¬ HasCompactOrWholeConvexSelections.{u, u} (BingPerfectExample D) := by
  refine ⟨inferInstance, normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mp
    ⟨inferInstance, ?_⟩, fun h ↦ BingPerfectExample.not_collectionwiseNormalSpace
      (collectionwiseNormal_of_hasCompactOrWholeConvexSelections h)⟩
  intro ι
  exact BingPerfectExample.exists_locallyFinite_open_refinement_of_pointCountable

/-- A lower hemicontinuous correspondence on a perfectly normal Hausdorff
space with singleton or closed unit ball values, with no continuous
approximation of error strictly below one on any open neighborhood of the
marked set. -/
theorem exists_singletonOrUnitBall_no_neighborhood_approxSelection_bingPerfectExample
    {D : Type u} [Uncountable D] :
    ∃ F : BingPerfectExample D → Set (ℓ¹(D, ℝ)), LowerHemicontinuous F ∧
      (∀ x, (∃ z ∈ Metric.closedBall 0 1, F x = {z}) ∨ F x = Metric.closedBall 0 1) ∧
      ∀ (U : Set (BingPerfectExample D)), IsOpen U →
        (hU : range BingPerfectExample.marked ⊆ U) → ∀ f : C(U, ℓ¹(D, ℝ)),
          ∃ d, ∀ z ∈ F (BingPerfectExample.marked d),
            1 ≤ dist (f ⟨BingPerfectExample.marked d, hU (mem_range_self d)⟩) z := by
  let B := Metric.closedBall (0 : ℓ¹(D, ℝ)) 1
  have hv (d : D) : vertex d ∈ B := by
    classical
    change vertex d ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff]
    simp [vertex, lp.norm_single (p := 1) one_pos]
  obtain ⟨F, hF, hon, hFcases⟩ := exists_prescribed_family
    BingPerfectExample.isDiscreteFamily_marked (fun _ ↦ isClosed_singleton) (vertex : D → ℓ¹(D, ℝ)) hv
  refine ⟨F, hF, fun x ↦ (hFcases x).imp (fun ⟨d, hd⟩ ↦ ⟨vertex d, hv d, hd⟩) id, ?_⟩
  intro U hUo hU f
  let m (d : D) : U := ⟨BingPerfectExample.marked d, hU (mem_range_self d)⟩
  have h : ∃ d, 1 ≤ dist (f (m d)) (vertex d) := by
    by_contra! hf
    obtain ⟨G, hGo, hGsub, hGdisj⟩ := disjoint_expansion_of_vertex_balls
      (K := fun d : D ↦ {m d}) f
      (fun d x hx ↦ (mem_singleton_iff.mp hx).symm ▸ Metric.mem_ball.mpr (hf d))
    let V (d : D) := Subtype.val '' G d
    have hVo (d : D) : IsOpen (V d) := hUo.isOpenMap_subtype_val _ (hGo d)
    have hVd : Pairwise fun d e ↦ Disjoint (V d) (V e) := fun _ _ hde ↦
      (Set.disjoint_image_iff Subtype.val_injective).mpr (hGdisj hde)
    exact not_countable (BingPerfectExample.countable_of_pairwiseDisjoint_of_mem_range_marked
      hVo hVd (fun d ↦ ⟨d, m d, hGsub d (mem_singleton _), rfl⟩))
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun z hz ↦ ?_⟩
  rw [hon d _ (mem_singleton _), mem_singleton_iff] at hz
  exact hz ▸ hd

end BingSelections

/-- The compact convex range version of selection can fail without
metrizability of the range, even over a compact Hausdorff cube. The singleton
prescription of Example 1.3* would turn a selection on any open neighborhood
of the coordinate ball into a surjection onto that ball. -/
theorem exists_compactConvex_no_neighborhood_selection_coordinateCube
    {ι : Type u} [Uncountable ι] (hι : Cardinal.mk ι ≤ Cardinal.continuum) :
    ∃ F : realCoordinateCube ι → Set (ι → ℝ), LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x) ∧
        F x ⊆ hilbertCoordinateBall ι) ∧
      ∀ U : Set (realCoordinateCube ι), IsOpen U → range (hilbertCoordinateBallInclusion ι) ⊆ U →
        ¬ ∃ f : C(U, ι → ℝ), ∀ x : U, f x ∈ F x.val := by
  let K := hilbertCoordinateBall ι
  let A : Set (realCoordinateCube ι) := Subtype.val ⁻¹' K
  let g : A → ι → ℝ := fun x ↦ x.val.val
  let F := prescribeOn (fun _ : realCoordinateCube ι ↦ K) A g
  have hg : ∀ x : A, g x ∈ K := fun x ↦ x.property
  have hsub : ∀ x, F x ⊆ K := prescribeOn_subset hg
  have hA : IsClosed A := (isClosed_hilbertCoordinateBall ι).preimage continuous_subtype_val
  have hgcont : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨F, lowerHemicontinuous_prescribeOn LowerHemicontinuous.const hA hgcont hg, ?_, ?_⟩
  · intro x
    have hprops : (F x).Nonempty ∧ IsCompact (F x) ∧ Convex ℝ (F x) := by
      by_cases hx : x ∈ A
      · rw [show F x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
        exact ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _⟩
      · rw [show F x = K from prescribeOn_of_notMem hx]
        exact ⟨hilbertCoordinateBall_nonempty _, isCompact_hilbertCoordinateBall _,
          convex_hilbertCoordinateBall _⟩
    exact ⟨hprops.1, hprops.2.1, hprops.2.2, hsub x⟩
  · intro U hU hKU
    rintro ⟨f, hf⟩
    let r : C(U, K) := ⟨fun x ↦ ⟨f x, hsub x.val (hf x)⟩, f.continuous.subtype_mk _⟩
    have hr : Function.Surjective r := by
      intro k
      let j := hilbertCoordinateBallInclusion ι
      let x : U := ⟨j k, hKU (mem_range_self k)⟩
      have hx : x.val ∈ A := by
        change (hilbertCoordinateBallInclusion ι k).val ∈ K
        simpa only [hilbertCoordinateBallInclusion_val] using k.property
      refine ⟨x, Subtype.ext ?_⟩
      change f x = k.val
      simpa only [F, prescribeOn_of_mem hx, mem_singleton_iff, g, x, j,
        hilbertCoordinateBallInclusion_val] using hf x
    exact not_exists_open_surjection_hilbertCoordinateBall hι hU ⟨r, hr⟩

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section SelectionCalculus

variable {X E G : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous selection remains a selection after enlarging every fiber. -/
theorem ContinuousMap.mem_of_mem_of_subset {F H : X → Set E} (f : C(X, E))
    (hf : ∀ x, f x ∈ F x) (hFH : ∀ x, F x ⊆ H x) : ∀ x, f x ∈ H x := by
  intro x
  exact hFH x (hf x)

/-- Two continuous selections can be paired into a continuous selection of product fibers. -/
theorem ContinuousMap.prod_selection {F : X → Set E} {H : X → Set G}
    {f : C(X, E)} {g : C(X, G)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, (ContinuousMap.prodMk f g) x ∈ F x ×ˢ H x := by
  intro x
  exact ⟨hf x, hg x⟩

/-- A continuous selection of singleton fibers is uniquely determined by the fibers. -/
theorem ContinuousMap.eq_of_mem_singleton {F : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hF : ∀ x, F x = {g x}) : f = g := by
  ext x
  have hfx : f x ∈ ({g x} : Set E) := hF x ▸ hf x
  exact mem_singleton_iff.mp hfx

/-- A continuous map whose values lie in each fiber is a selection. -/
theorem continuousMap_isSelection {F : X → Set E} {f : X → E}
    (hf : Continuous f) (hmem : ∀ x, f x ∈ F x) : ∃ g : C(X, E), ∀ x, g x ∈ F x := by
  exact ⟨⟨f, hf⟩, hmem⟩

/-- A constant point in every fiber gives a continuous selection. -/
theorem exists_constant_selection {F : X → Set E} {y : E}
    (hy : ∀ x, y ∈ F x) : ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact ⟨ContinuousMap.const X y, hy⟩

/-- A continuous singleton-valued correspondence has its defining map as selection. -/
theorem exists_selection_of_singleton_map {g : C(X, E)} :
    ∃ f : C(X, E), ∀ x, f x ∈ ({g x} : Set E) := by
  exact ⟨g, fun x ↦ mem_singleton _⟩

/-- Every selection also selects the pointwise convex hull of the correspondence. -/
theorem ContinuousMap.mem_closure_convexHull {F : X → Set E} {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) : ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  intro x
  exact subset_closure (subset_convexHull ℝ _ (hf x))

/-- A selection into closed fibers remains a selection after taking pointwise closures. -/
theorem ContinuousMap.mem_closure {F : X → Set E} {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hclosed : ∀ x, IsClosed (F x)) : ∀ x, f x ∈ closure (F x) := by
  intro x
  simpa only [(hclosed x).closure_eq] using hf x

/-- A selection into convex fibers remains a selection after taking convex hulls. -/
theorem ContinuousMap.mem_convexHull {F : X → Set E} {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) : ∀ x, f x ∈ convexHull ℝ (F x) := by
  intro x
  exact subset_convexHull ℝ _ (hf x)

/-- Scalar multiplication by a fixed real number transports a selection. -/
theorem ContinuousMap.smul_selection {F : X → Set E} {f : C(X, E)} (a : ℝ)
    (hf : ∀ x, f x ∈ F x) : ∀ x, a • f x ∈ (fun x ↦ a • F x) x := by
  intro x
  exact Set.mem_smul_set.mpr ⟨f x, hf x, rfl⟩

/-- Addition of two selected correspondences gives a selection of their Minkowski sum. -/
theorem ContinuousMap.add_selection {F : X → Set E} {H : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x + g x ∈ F x + H x := by
  intro x
  exact Set.mem_add.mpr ⟨f x, hf x, g x, hg x, rfl⟩

/-- Subtraction of two selected correspondences gives a selection of the difference fibers. -/
theorem ContinuousMap.sub_selection {F : X → Set E} {H : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x - g x ∈ F x - H x := by
  intro x
  exact Set.mem_sub.mpr ⟨f x, hf x, g x, hg x, rfl⟩

/-- A finite convex combination of two selections stays in convex fibers. -/
theorem ContinuousMap.convex_combination_selection {F : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, t • f x + (1 - t) • g x ∈ F x := by
  intro x
  exact (hconv x) (hf x) (hg x) ht0 (by linarith) (by ring)

/-- The midpoint of two selections is a selection in convex fibers. -/
theorem ContinuousMap.midpoint_selection {F : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x) (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • g x) ∈ F x := by
  have h := ContinuousMap.convex_combination_selection hf hg (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hconv
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  simpa only [hhalf] using h

/-- A selection can be transported through a continuous linear map. -/
theorem ContinuousLinearMap.selection {F : X → Set E} {f : C(X, E)}
    (L : E →L[ℝ] G) (hf : ∀ x, f x ∈ F x) :
    ∀ x, L (f x) ∈ (fun x ↦ L '' F x) x := by
  intro x
  exact ⟨f x, hf x, rfl⟩

/-- A linear equivalence transports a selection in both directions. -/
theorem ContinuousLinearEquiv.selection {F : X → Set E} {f : C(X, E)}
    (e : E ≃L[ℝ] G) (hf : ∀ x, f x ∈ F x) :
    ∀ x, e (f x) ∈ (fun x ↦ e '' F x) x := by
  intro x
  exact ⟨f x, hf x, rfl⟩

/-- The inverse linear equivalence recovers every fiber from its image. -/
theorem ContinuousLinearEquiv.image_preimage_selection (e : E ≃L[ℝ] G)
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, e.symm (e (f x)) ∈ F x := by
  intro x
  simpa using hf x

/-- Product fibers are nonempty when both factors are nonempty. -/
theorem nonempty_prod_fibers {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, (F x).Nonempty) (hH : ∀ x, (H x).Nonempty) :
    ∀ x, (F x ×ˢ H x).Nonempty := by
  intro x
  exact (hF x).prod (hH x)

/-- Product fibers are convex when both factors are convex. -/
theorem convex_prod_fibers {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, Convex ℝ (F x)) (hH : ∀ x, Convex ℝ (H x)) :
    ∀ x, Convex ℝ (F x ×ˢ H x) := by
  intro x
  exact (hF x).prod (hH x)

/-- Product fibers are closed when both factors are closed. -/
theorem isClosed_prod_fibers {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, IsClosed (F x)) (hH : ∀ x, IsClosed (H x)) :
    ∀ x, IsClosed (F x ×ˢ H x) := by
  intro x
  exact (hF x).prod (hH x)

/-- Product fibers are compact when both factors are compact. -/
theorem isCompact_prod_fibers {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, IsCompact (F x)) (hH : ∀ x, IsCompact (H x)) :
    ∀ x, IsCompact (F x ×ˢ H x) := by
  intro x
  exact (hF x).prod (hH x)

/-- Lower hemicontinuity is preserved by taking products of correspondences. -/
theorem lowerHemicontinuous_prod {F : X → Set E} {H : X → Set G}
    (hF : LowerHemicontinuous F) (hH : LowerHemicontinuous H) :
    LowerHemicontinuous (fun x ↦ F x ×ˢ H x) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, hzprod, hzU⟩
  rcases z with ⟨p, q⟩
  rcases hzprod with ⟨hpF, hqH⟩
  obtain ⟨V, W, hV, hW, hpV, hqW, hVW⟩ := isOpen_prod_iff.mp hU p q hzU
  have hFV : IsOpen {y | (F y ∩ V).Nonempty} :=
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF) V hV
  have hHW : IsOpen {y | (H y ∩ W).Nonempty} :=
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hH) W hW
  apply mem_of_superset ((hFV.inter hHW).mem_nhds ⟨⟨p, hpF, hpV⟩, ⟨q, hqH, hqW⟩⟩)
  rintro y ⟨⟨p, hpF, hpV⟩, ⟨q, hqH, hqW⟩⟩
  exact ⟨(p, q), ⟨hpF, hqH⟩, hVW ⟨hpV, hqW⟩⟩

/-- The product of two lower hemicontinuous nonempty convex correspondences has a selection
whenever the product target has the corresponding selection theorem. -/
theorem exists_product_selection_of_selection
    {F : X → Set E} {H : X → Set G}
    (hselect : ∀ (K : X → Set (E × G)), LowerHemicontinuous K → (∀ x, (K x).Nonempty) →
      (∀ x, IsClosed (K x)) → (∀ x, Convex ℝ (K x)) → ∃ f : C(X, E × G), ∀ x, f x ∈ K x)
    (hF : LowerHemicontinuous F) (hH : LowerHemicontinuous H)
    (hFne : ∀ x, (F x).Nonempty) (hHne : ∀ x, (H x).Nonempty)
    (hFc : ∀ x, IsClosed (F x)) (hHc : ∀ x, IsClosed (H x))
    (hFv : ∀ x, Convex ℝ (F x)) (hHv : ∀ x, Convex ℝ (H x)) :
    ∃ f : C(X, E × G), ∀ x, f x ∈ F x ×ˢ H x := by
  apply hselect
  · exact lowerHemicontinuous_prod (F := F) (H := H) hF hH
  · exact nonempty_prod_fibers hFne hHne
  · exact isClosed_prod_fibers hFc hHc
  · exact convex_prod_fibers hFv hHv

/-- The coordinate projections of a product selection are selections of the factors. -/
theorem ContinuousMap.fst_snd_selection {F : X → Set E} {H : X → Set G}
    {f : C(X, E × G)} (hf : ∀ x, f x ∈ F x ×ˢ H x) :
    (∀ x, (f x).1 ∈ F x) ∧ (∀ x, (f x).2 ∈ H x) := by
  constructor
  · intro x
    exact (hf x).1
  · intro x
    exact (hf x).2

/-- A product selection is equivalent to a pair of coordinate selections. -/
theorem exists_product_selection_iff {F : X → Set E} {H : X → Set G}
    :
    (∃ f : C(X, E × G), ∀ x, f x ∈ F x ×ˢ H x) ↔
      (∃ f : C(X, E), ∀ x, f x ∈ F x) ∧ (∃ g : C(X, G), ∀ x, g x ∈ H x) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨fun x ↦ (f x).1, continuous_fst.comp f.continuous⟩, fun x ↦ (hf x).1⟩,
      ⟨⟨fun x ↦ (f x).2, continuous_snd.comp f.continuous⟩, fun x ↦ (hf x).2⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨ContinuousMap.prodMk f g, ?_⟩
    exact ContinuousMap.prod_selection (F := F) (H := H) (f := f) (g := g) hf hg

end SelectionCalculus



section FiberOperations

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The whole target is a lower hemicontinuous correspondence. -/
theorem lowerHemicontinuous_univ_fiber :
    LowerHemicontinuous (fun _ : X ↦ (univ : Set E)) :=
  LowerHemicontinuous.const

/-- A constant nonempty closed convex fiber has a constant continuous selection. -/
theorem exists_selection_of_constant_closedConvex {D : Set E}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) :
    ∃ f : C(X, E), ∀ x, f x ∈ D := by
  obtain ⟨y, hy⟩ := hne
  exact ⟨ContinuousMap.const X y, fun _ ↦ hy⟩

/-- The constant singleton correspondence has a constant selection. -/
theorem exists_selection_of_constant_singleton (y : E) :
    ∃ f : C(X, E), ∀ x, f x ∈ ({y} : Set E) := by
  exact ⟨ContinuousMap.const X y, fun _ ↦ mem_singleton y⟩

/-- The constant whole-space correspondence has the zero selection. -/
theorem exists_selection_of_constant_univ :
    ∃ f : C(X, E), ∀ x, f x ∈ (univ : Set E) := by
  exact ⟨ContinuousMap.const X 0, fun _ ↦ mem_univ _⟩

/-- A continuous map gives a selection for its singleton correspondence. -/
theorem continuous_singleton_correspondence (g : C(X, E)) :
    ∃ f : C(X, E), ∀ x, f x ∈ ({g x} : Set E) := by
  exact ⟨g, fun x ↦ mem_singleton _⟩

/-- Closed intervals are nonempty under the endpoint inequality. -/
theorem nonempty_Icc_of_le {a b : ℝ} (hab : a ≤ b) : (Icc a b).Nonempty := by
  exact ⟨a, left_mem_Icc.mpr hab⟩

/-- Closed upper rays are nonempty. -/
theorem nonempty_Ici_real (a : ℝ) : (Ici a).Nonempty := by
  exact ⟨a, le_rfl⟩

/-- Closed lower rays are nonempty. -/
theorem nonempty_Iic_real (a : ℝ) : (Iic a).Nonempty := by
  exact ⟨a, le_rfl⟩

/-- Closed intervals are convex. -/
theorem convex_Icc_real (a b : ℝ) : Convex ℝ (Icc a b) :=
  convex_Icc a b

/-- Closed upper rays are convex. -/
theorem convex_Ici_real (a : ℝ) : Convex ℝ (Ici a) :=
  convex_Ici a

/-- Closed lower rays are convex. -/
theorem convex_Iic_real (a : ℝ) : Convex ℝ (Iic a) :=
  convex_Iic a

/-- Closed intervals are closed. -/
theorem isClosed_Icc_real (a b : ℝ) : IsClosed (Icc a b) :=
  isClosed_Icc

/-- Closed upper rays are closed. -/
theorem isClosed_Ici_real (a : ℝ) : IsClosed (Ici a) :=
  isClosed_Ici

/-- Closed lower rays are closed. -/
theorem isClosed_Iic_real (a : ℝ) : IsClosed (Iic a) :=
  isClosed_Iic

/-- The midpoint gives a continuous selection for closed intervals with ordered continuous endpoints. -/
theorem exists_selection_Icc_of_continuous {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ x, a x ≤ b x) :
    ∃ f : C(X, ℝ), (∀ x, f x ∈ Icc (a x) (b x)) := by
  let f : C(X, ℝ) := ⟨fun x ↦ (a x + b x) / 2, (ha.add hb).div_const 2⟩
  refine ⟨f, fun x ↦ ?_⟩
  change a x ≤ (a x + b x) / 2 ∧ (a x + b x) / 2 ≤ b x
  constructor <;> linarith [hab x]

/-- The lower endpoint is a continuous selection for closed upper rays. -/
theorem exists_selection_Ici_of_continuous {a : X → ℝ} (ha : Continuous a) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Ici (a x) := by
  let f : C(X, ℝ) := ⟨a, ha⟩
  exact ⟨f, fun x ↦ le_rfl⟩

/-- The upper endpoint is a continuous selection for closed lower rays. -/
theorem exists_selection_Iic_of_continuous {b : X → ℝ} (hb : Continuous b) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Iic (b x) := by
  let f : C(X, ℝ) := ⟨b, hb⟩
  exact ⟨f, fun x ↦ le_rfl⟩

/-- A constant zero map selects the whole real line. -/
theorem exists_selection_real_univ :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ (univ : Set ℝ) := by
  exact ⟨ContinuousMap.const X 0, fun _ ↦ mem_univ _⟩

/-- A continuous interval selection remains a selection after enlarging the interval. -/
theorem exists_selection_Icc_of_subset {a b c d : X → ℝ}
    (hsel : ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x))
    (hca : ∀ x, c x ≤ a x) (hbd : ∀ x, b x ≤ d x) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (c x) (d x) := by
  rcases hsel with ⟨f, hf⟩
  refine ⟨f, fun x ↦ ?_⟩
  exact ⟨(hca x).trans (hf x).1, (hf x).2.trans (hbd x)⟩

/-- A selection into a closed interval is a selection into its closed upper ray. -/
theorem exists_selection_Ici_of_Icc {a b : X → ℝ}
    (hsel : ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x)) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Ici (a x) := by
  rcases hsel with ⟨f, hf⟩
  exact ⟨f, fun x ↦ (hf x).1⟩

/-- A selection into a closed interval is a selection into its closed lower ray. -/
theorem exists_selection_Iic_of_Icc {a b : X → ℝ}
    (hsel : ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x)) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Iic (b x) := by
  rcases hsel with ⟨f, hf⟩
  exact ⟨f, fun x ↦ (hf x).2⟩

/-- A closed interval selection is unchanged by pointwise equality of its endpoints. -/
theorem exists_selection_Icc_congr {a b c d : X → ℝ}
    (ha : ∀ x, a x = c x) (hb : ∀ x, b x = d x)
    (hsel : ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x)) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (c x) (d x) := by
  rcases hsel with ⟨f, hf⟩
  refine ⟨f, fun x ↦ ?_⟩
  simpa only [ha x, hb x] using hf x

/-- A closed interval selection can be paired with an independent selection. -/
theorem exists_selection_Icc_prod {H : X → Set E} {a b : X → ℝ}
    (hinterval : ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x))
    (hH : ∃ g : C(X, E), ∀ x, g x ∈ H x) :
    ∃ h : C(X, ℝ × E), ∀ x, h x ∈ Icc (a x) (b x) ×ˢ H x := by
  rcases hinterval with ⟨f, hf⟩
  rcases hH with ⟨g, hg⟩
  refine ⟨ContinuousMap.prodMk f g, ?_⟩
  intro x
  exact ⟨hf x, hg x⟩

/-- The midpoint selection is bounded between the endpoint selections. -/
theorem midpoint_selection_bounds {a b : X → ℝ} (hab : ∀ x, a x ≤ b x) :
    ∀ x, a x ≤ (a x + b x) / 2 ∧ (a x + b x) / 2 ≤ b x := by
  intro x
  constructor <;> linarith [hab x]

/-- A continuous real-valued selection on an interval is itself continuous at every point. -/
theorem continuousAt_Icc_selection {a b : X → ℝ} {f : C(X, ℝ)}
    (hf : ∀ x, f x ∈ Icc (a x) (b x)) (x : X) : ContinuousAt f x :=
  f.continuous.continuousAt

end FiberOperations



section SelectionProperties

open TopologicalSpace


variable {X : Type u} [TopologicalSpace X]
  {E G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paracompact normal domains satisfy the full closed convex Banach-valued selection property. -/
theorem hasClosedConvexSelections_of_normal_paracompact
    [NormalSpace X] [ParacompactSpace X] : HasClosedConvexSelections.{u,u} X := by
  intro E _ _ _ F hF hne hclosed hconv
  obtain ⟨f, hf, hmem⟩ := hF.exists_continuous_selection hne hconv hclosed
  exact ⟨⟨f, hf⟩, hmem⟩

/-- A paracompact Hausdorff domain satisfies the closed convex selection property. -/
theorem hasClosedConvexSelections_of_paracompact_hausdorff
    [T1Space X] [T2Space X] [ParacompactSpace X] : HasClosedConvexSelections.{u,u} X := by
  let h : T2Space X ∧ ParacompactSpace X := ⟨inferInstance, inferInstance⟩
  exact paracompactHausdorff_iff_hasClosedConvexSelections.mp h

/-- The closed-set extension property follows from paracompact Hausdorffness. -/
theorem hasClosedConvexSelectionExtensions_of_paracompact_hausdorff
    [T1Space X] [T2Space X] [ParacompactSpace X] :
    HasClosedConvexSelectionExtensions.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections.mpr
    (hasClosedConvexSelections_of_normal_paracompact (X := X))

/-- The selection property and the closed-set extension property are interchangeable. -/
theorem hasClosedConvexSelectionExtensions_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u,u} X) :
    HasClosedConvexSelectionExtensions.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections.mpr h

/-- Forgetting the prescribed map from an extension property gives selection. -/
theorem hasClosedConvexSelections_of_hasClosedConvexSelectionExtensions
    (h : HasClosedConvexSelectionExtensions.{u,u} X) :
    HasClosedConvexSelections.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections.mp h

/-- The full selection property recovers normality on a T₁ domain. -/
theorem normalSpace_of_hasClosedConvexSelections_t1 [T1Space X]
    (h : HasClosedConvexSelections.{u,u} X) : NormalSpace X := by
  exact normalSpace_of_hasClosedConvexSelections h

/-- The full selection property recovers paracompactness on a T₁ domain. -/
theorem paracompactSpace_of_hasClosedConvexSelections_t1 [T1Space X]
    (h : HasClosedConvexSelections.{u,u} X) : ParacompactSpace X := by
  exact paracompactSpace_of_hasClosedConvexSelections h

/-- On a T₁ domain, the full selection property recovers both separation conditions. -/
theorem t2_and_paracompact_of_hasClosedConvexSelections [T1Space X]
    (h : HasClosedConvexSelections.{u,u} X) : T2Space X ∧ ParacompactSpace X := by
  exact paracompactHausdorff_iff_hasClosedConvexSelections.mpr h

/-- Collectionwise normal domains satisfy the compact-or-whole selection property. -/
theorem hasCompactOrWholeConvexSelections_of_collectionwiseNormal
    [CollectionwiseNormalSpace X] :
    HasCompactOrWholeConvexSelections.{u,u} X := by
  exact collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mp inferInstance

/-- Normal domains satisfy compact convex selection for separable Banach targets. -/
theorem hasSeparableCompactConvexSelections_of_normal
    [NormalSpace X] : HasSeparableCompactConvexSelections.{u,u} X := by
  exact normalSpace_iff_hasSeparableCompactConvexSelections.mp inferInstance

/-- Normal domains satisfy compact-or-whole selection for separable Banach targets. -/
theorem hasSeparableCompactOrWholeConvexSelections_of_normal
    [NormalSpace X] :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SeparableSpace E] (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (F x) ∨ F x = univ) →
      ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  intro E _ _ _ _ F hF hne hconv hvalue
  exact exists_selection_of_separableSpace hF hne hconv hvalue

/-- Normal countably paracompact domains satisfy separable closed convex selection. -/
theorem hasSeparableClosedConvexSelections_of_normal_countablyParacompact
    [NormalSpace X] [CountablyParacompactSpace X] :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SeparableSpace E] (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, IsClosed (F x)) → (∀ x, Convex ℝ (F x)) → ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  intro E _ _ _ _ F hF hne hclosed hconv
  exact exists_selection_of_countablyParacompactSpace hF hne hconv hclosed

/-- The closed convex selection property can be used at any one correspondence. -/
theorem exists_selection_of_hasClosedConvexSelections
    (h : HasClosedConvexSelections.{u,u} X) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact h E F hF hne hclosed hconv

/-- The extension property can be used with a specified closed-set prescription. -/
theorem exists_extension_of_hasClosedConvexSelectionExtensions
    (h : HasClosedConvexSelectionExtensions.{u,u} X) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  exact h E F hF hne hclosed hconv hA hg

/-- A prescribed constant on a closed subset extends inside a fixed closed convex fiber. -/
theorem exists_extension_constant_to_closedConvex [T2Space X] [ParacompactSpace X] [CompleteSpace E] {D : Set E}
    (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (y : D) :
    ∃ f : C(X, D), f.restrict A = ContinuousMap.const A y := by
  exact exists_extension_to_closedConvex hD hne hconv hA (ContinuousMap.const A y)

/-- Any prescribed map into a fixed closed convex fiber has an extension. -/
theorem exists_extension_map_to_closedConvex [T2Space X] [ParacompactSpace X] [CompleteSpace E] {D : Set E}
    (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g := by
  exact exists_extension_to_closedConvex hD hne hconv hA g

/-- The range of a closed-convex extension is contained in the closure of the convex hull
of the prescribed range. -/
theorem exists_extension_range_subset_convexHull [T2Space X] [ParacompactSpace X] [CompleteSpace E] {A : Set X} (hA : IsClosed A)
    (hne : A.Nonempty) (g : C(A, E)) :
    ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ closure (convexHull ℝ (range g)) := by
  exact exists_extension_range_subset_closedConvexHull hA hne g

/-- An extension agrees pointwise with the prescription on the closed subset. -/
theorem extension_agrees_on_closed_subset {D : Set E}
    (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (g : C(A, D))
    (f : C(X, D)) (hf : f.restrict A = g) (a : A) : f a = g a := by
  exact DFunLike.congr_fun hf a

/-- Two extensions of the same prescription agree on the prescribed subset. -/
theorem extensions_agree_on_closed_subset {D : Set E}
    {A : Set X} {g : C(A, D)} {f₁ f₂ : C(X, D)}
    (h₁ : f₁.restrict A = g) (h₂ : f₂.restrict A = g) (a : A) : f₁ a = f₂ a := by
  exact (DFunLike.congr_fun h₁ a).trans (DFunLike.congr_fun h₂ a).symm


end SelectionProperties



section LowerHemicontinuityAPI

variable {X : Type*} [TopologicalSpace X]

/-- Lower hemicontinuity is preserved by continuous pullback. -/
theorem lowerHemicontinuous_comap {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {F : X → Set E} {p : Y → X} (hp : Continuous p) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun y ↦ F (p y)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hF ⊢
  intro U hU
  simpa only [Set.preimage_ofPred_eq] using
    (hF U hU).preimage hp

/-- Restriction to a subtype preserves lower hemicontinuity. -/
theorem lowerHemicontinuous_subtype_val {E : Type*} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (A : Set X) :
    LowerHemicontinuous (fun a : A ↦ F a.val) := by
  exact lowerHemicontinuous_comap continuous_subtype_val hF

/-- Lower sections of a lower hemicontinuous correspondence are open. -/
theorem isOpen_lowerSection {E : Type*} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) {U : Set E} (hU : IsOpen U) :
    IsOpen {x | (F x ∩ U).Nonempty} := by
  exact (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF) U hU

end LowerHemicontinuityAPI

section DerivedSelectionConsequences

open TopologicalSpace


variable {X : Type u} [TopologicalSpace X]

/-- An exact selection supplies an approximation at every positive tolerance. -/
theorem exists_approx_selection_of_selection {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) {ε : ℝ} (hε : 0 < ε) :
    ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  intro x
  exact ⟨f x, hf x, by simpa using hε⟩

/-- A continuous selection gives an approximation with any prescribed upper error. -/
theorem exists_approx_selection_of_exists_selection {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} (hF : ∃ f : C(X, E), ∀ x, f x ∈ F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, E), ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  rcases hF with ⟨f, hf⟩
  exact ⟨f, exists_approx_selection_of_selection hf hε⟩

/-- The distance from a selected point to its fiber is zero. -/
theorem infDist_eq_zero_of_selection {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, Metric.infDist (f x) (F x) = 0 := by
  intro x
  exact Metric.infDist_zero_of_mem (hf x)

/-- The extended distance from a selected point to its fiber is zero. -/
theorem infEDist_eq_zero_of_selection {E : Type v} [PseudoEMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, Metric.infEDist (f x) (F x) = 0 := by
  intro x
  exact Metric.infEDist_zero_of_mem (hf x)

/-- The pointwise closure of a selected correspondence has the same selection. -/
theorem exists_selection_of_closure_of_exists_selection {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hF : ∃ f : C(X, E), ∀ x, f x ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ closure (F x) := by
  rcases hF with ⟨f, hf⟩
  exact ⟨f, fun x ↦ subset_closure (hf x)⟩

/-- The pointwise convex hull of a selected correspondence has the same selection. -/
theorem exists_selection_of_convexHull_of_exists_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    (hF : ∃ f : C(X, E), ∀ x, f x ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ convexHull ℝ (F x) := by
  rcases hF with ⟨f, hf⟩
  exact ⟨f, fun x ↦ subset_convexHull ℝ _ (hf x)⟩

/-- The closed convex hull of a selected correspondence has the same selection. -/
theorem exists_selection_of_closedConvexHull_of_exists_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    (hF : ∃ f : C(X, E), ∀ x, f x ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  rcases hF with ⟨f, hf⟩
  exact ⟨f, fun x ↦ subset_closure (subset_convexHull ℝ _ (hf x))⟩

/-- Pointwise inclusion of correspondences transports an exact selection. -/
theorem selection_mono {E : Type v} [TopologicalSpace E]
    {F H : X → Set E} (hFH : ∀ x, F x ⊆ H x)
    {f : C(X, E)} (hf : ∀ x, f x ∈ F x) : ∀ x, f x ∈ H x := by
  intro x
  exact hFH x (hf x)

/-- Pointwise equality of correspondences transports an exact selection. -/
theorem selection_congr {E : Type v} [TopologicalSpace E]
    {F H : X → Set E} (hFH : ∀ x, F x = H x)
    {f : C(X, E)} (hf : ∀ x, f x ∈ F x) : ∀ x, f x ∈ H x := by
  intro x
  exact hFH x ▸ hf x

/-- A constant selection is valid for every correspondence containing that constant. -/
theorem constant_selection_of_mem {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Set E} {y : E} (hy : ∀ x, y ∈ F x) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact exists_constant_selection hy

/-- A singleton correspondence has no choice of selection. -/
theorem selection_unique_for_singletons {E : Type v} [TopologicalSpace E]
    {g : C(X, E)} {f : C(X, E)}
    (hf : ∀ x, f x ∈ ({g x} : Set E)) : f = g := by
  ext x
  exact mem_singleton_iff.mp (hf x)

/-- The product of two exact selection statements is an exact selection statement. -/
theorem exists_selection_prod_iff {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} :
    (∃ f : C(X, E × G), ∀ x, f x ∈ F x ×ˢ H x) ↔
      (∃ f : C(X, E), ∀ x, f x ∈ F x) ∧ (∃ g : C(X, G), ∀ x, g x ∈ H x) := by
  exact exists_product_selection_iff

/-- A pair of selections is a selection into product fibers. -/
theorem selection_prod {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E)} {g : C(X, G)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, (ContinuousMap.prodMk f g) x ∈ F x ×ˢ H x := by
  exact ContinuousMap.prod_selection hf hg

/-- The coordinate maps of a product selection are continuous selections. -/
theorem coordinate_selections {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E × G)}
    (hf : ∀ x, f x ∈ F x ×ˢ H x) :
    (∀ x, (f x).1 ∈ F x) ∧ (∀ x, (f x).2 ∈ H x) := by
  exact ⟨fun x ↦ (hf x).1, fun x ↦ (hf x).2⟩

/-- A continuous linear image of a selected correspondence is selected. -/
theorem linear_image_selection {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {f : C(X, E)} (L : E →L[ℝ] G)
    (hf : ∀ x, f x ∈ F x) :
    ∀ x, L (f x) ∈ L '' F x := by
  intro x
  exact ⟨f x, hf x, rfl⟩

/-- A continuous linear equivalence transports a selected correspondence. -/
theorem linear_equiv_image_selection {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {f : C(X, E)} (e : E ≃L[ℝ] G)
    (hf : ∀ x, f x ∈ F x) :
    ∀ x, e (f x) ∈ e '' F x := by
  exact ContinuousLinearEquiv.selection e hf

/-- A scalar multiple of a selection is a selection of the scaled fibers. -/
theorem scalar_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Set E} {f : C(X, E)} (a : ℝ)
    (hf : ∀ x, f x ∈ F x) :
    ∀ x, a • f x ∈ a • F x := by
  exact ContinuousMap.smul_selection a hf

/-- The sum of two selections is a selection of the fiberwise Minkowski sum. -/
theorem add_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x + g x ∈ F x + H x := by
  exact ContinuousMap.add_selection hf hg

/-- The difference of two selections is a selection of the fiberwise difference. -/
theorem sub_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x - g x ∈ F x - H x := by
  exact ContinuousMap.sub_selection hf hg

/-- Convex combinations of selections remain in convex fibers. -/
theorem convex_combination_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, t • f x + (1 - t) • g x ∈ F x := by
  exact ContinuousMap.convex_combination_selection hf hg ht0 ht1 hconv

/-- Midpoints of two selections remain in every convex fiber. -/
theorem midpoint_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x) (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • g x) ∈ F x := by
  exact ContinuousMap.midpoint_selection hf hg hconv

/-- Lower hemicontinuity of a constant correspondence is immediate. -/
theorem lowerHemicontinuous_constant {E : Type v} [TopologicalSpace E] (S : Set E) :
    LowerHemicontinuous (fun _ : X ↦ S) :=
  LowerHemicontinuous.const

/-- Lower hemicontinuity of a singleton map follows from continuity of its map. -/
theorem lowerHemicontinuous_singleton {E : Type v} [TopologicalSpace E]
    (g : C(X, E)) : LowerHemicontinuous (fun x ↦ ({g x} : Set E)) := by
  exact lowerHemicontinuous_singleton_iff.mpr g.continuous

/-- Lower hemicontinuity is preserved by continuous pullback. -/
theorem lowerHemicontinuous_pullback {Y : Type*} {E : Type v}
    [TopologicalSpace Y] [TopologicalSpace E] {F : X → Set E} {p : Y → X}
    (hp : Continuous p) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun y ↦ F (p y)) := by
  exact lowerHemicontinuous_comap hp hF

/-- Restriction to a subtype preserves lower hemicontinuity. -/
theorem lowerHemicontinuous_restrict {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (A : Set X) :
    LowerHemicontinuous (fun a : A ↦ F a.val) := by
  exact lowerHemicontinuous_subtype_val hF A

/-- The lower sections of a lower hemicontinuous correspondence are open. -/
theorem lower_section_isOpen {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) {U : Set E} (hU : IsOpen U) :
    IsOpen {x | (F x ∩ U).Nonempty} := by
  exact isOpen_lowerSection hF hU

/-- The closure of a lower hemicontinuous correspondence is lower hemicontinuous. -/
theorem lowerHemicontinuous_closed_hull {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun x ↦ closure (F x)) := by
  exact hF.closure

/-- The closed convex hull of a lower hemicontinuous correspondence is lower hemicontinuous. -/
theorem lowerHemicontinuous_closedConvexHull {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun x ↦ closure (convexHull ℝ (F x))) := by
  exact hF.convexHull.closure

/-- The closed convex hull of a nonempty fiber is nonempty. -/
theorem nonempty_closedConvexHull {E : Type v}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] {F : X → Set E}
    (hne : ∀ x, (F x).Nonempty) :
    ∀ x, (closure (convexHull ℝ (F x))).Nonempty := by
  intro x
  exact ((hne x).convexHull).closure

/-- The closed convex hull of every fiber is closed. -/
theorem isClosed_closedConvexHull {E : Type v}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] {F : X → Set E} :
    ∀ x, IsClosed (closure (convexHull ℝ (F x))) := by
  intro x
  exact isClosed_closure

/-- The closed convex hull of every fiber is convex. -/
theorem convex_closedConvexHull {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E} :
    ∀ x, Convex ℝ (closure (convexHull ℝ (F x))) := by
  intro x
  exact (convex_convexHull ℝ (F x)).closure

end DerivedSelectionConsequences



section PropertyCorollaries

open TopologicalSpace


variable {X : Type u} [TopologicalSpace X]

/-- The closed convex selection property is equivalent to normality and paracompactness. -/
theorem closedConvexSelections_iff_normal_paracompact :
    NormalSpace X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u,u} X := by
  exact paracompactNormal_iff_hasClosedConvexSelections

/-- On a T₁ space, the selection property is equivalent to Hausdorff paracompactness. -/
theorem closedConvexSelections_iff_t2_paracompact [T1Space X] :
    T2Space X ∧ ParacompactSpace X ↔ HasClosedConvexSelections.{u,u} X := by
  exact paracompactHausdorff_iff_hasClosedConvexSelections

/-- Closed-set prescription is equivalent to the unprescribed selection property. -/
theorem closedConvexSelectionExtensions_iff_closedConvexSelections :
    HasClosedConvexSelectionExtensions.{u,u} X ↔ HasClosedConvexSelections.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections

/-- A full selection property yields a normal space. -/
theorem normal_of_closedConvexSelections
    (h : HasClosedConvexSelections.{u,u} X) : NormalSpace X := by
  exact normalSpace_of_hasClosedConvexSelections h

/-- A full selection property yields a paracompact space. -/
theorem paracompact_of_closedConvexSelections
    (h : HasClosedConvexSelections.{u,u} X) : ParacompactSpace X := by
  exact paracompactSpace_of_hasClosedConvexSelections h

/-- On a T₁ space, a full selection property yields Hausdorffness. -/
theorem hausdorff_of_closedConvexSelections [T1Space X]
    (h : HasClosedConvexSelections.{u,u} X) : T2Space X := by
  exact (paracompactHausdorff_iff_hasClosedConvexSelections.mpr h).1

/-- A closed convex selection property yields the prescribed extension property. -/
theorem extensions_of_closedConvexSelections
    (h : HasClosedConvexSelections.{u,u} X) :
    HasClosedConvexSelectionExtensions.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections.mpr h

/-- The prescribed extension property yields the unprescribed selection property. -/
theorem selections_of_closedConvexExtensions
    (h : HasClosedConvexSelectionExtensions.{u,u} X) :
    HasClosedConvexSelections.{u,u} X := by
  exact hasClosedConvexSelectionExtensions_iff_hasClosedConvexSelections.mp h

/-- A paracompact normal space has prescribed closed-convex extensions. -/
theorem extensions_of_normal_paracompact [NormalSpace X] [ParacompactSpace X] :
    HasClosedConvexSelectionExtensions.{u,u} X := by
  exact extensions_of_closedConvexSelections
    (hasClosedConvexSelections_of_normal_paracompact (X := X))

/-- A paracompact Hausdorff space has prescribed closed-convex extensions. -/
theorem extensions_of_t2_paracompact [T1Space X] [T2Space X] [ParacompactSpace X] :
    HasClosedConvexSelectionExtensions.{u,u} X := by
  letI : NormalSpace X := inferInstance
  exact extensions_of_normal_paracompact (X := X)

/-- A compact-or-whole selection property yields collectionwise normality. -/
theorem collectionwiseNormal_of_compactOrWholeSelections
    (h : HasCompactOrWholeConvexSelections.{u,u} X) :
    CollectionwiseNormalSpace X := by
  exact collectionwiseNormal_of_hasCompactOrWholeConvexSelections h

/-- A separable compact selection property yields normality. -/
theorem normal_of_separableCompactSelections
    (h : HasSeparableCompactConvexSelections.{u,u} X) : NormalSpace X := by
  exact (normalSpace_iff_hasSeparableCompactConvexSelections.mpr h)

/-- Closed real interval selections yield countable paracompactness. -/
theorem countablyParacompact_of_closedRealSelections
    (h : HasClosedRealSelections X) : CountablyParacompactSpace X := by
  exact countablyParacompactSpace_of_hasClosedRealSelections h

/-- Closed real interval selections yield normality. -/
theorem normal_of_closedRealSelections
    (h : HasClosedRealSelections X) : NormalSpace X := by
  exact (countablyParacompactNormal_iff_hasClosedRealSelections.mpr h).1

/-- Closed real interval selections characterize normal countably paracompact spaces. -/
theorem closedRealSelections_iff_normal_countablyParacompact :
    NormalSpace X ∧ CountablyParacompactSpace X ↔ HasClosedRealSelections X := by
  exact countablyParacompactNormal_iff_hasClosedRealSelections

/-- A selected map can be precomposed with a continuous map. -/
theorem selection_precompose {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) {p : Y → X} (hp : Continuous p) :
    ∀ y, (f.comp ⟨p, hp⟩) y ∈ F (p y) := by
  intro y
  exact hf (p y)

/-- Restricting a continuous selection to a subtype preserves its values. -/
theorem selection_restrict {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) (A : Set X) :
    ∀ a : A, f.restrict A a ∈ F a.val := by
  intro a
  exact hf a.val

/-- A selection of a correspondence over a closed subset can be viewed as a selection
of the pulled-back correspondence on the subtype. -/
theorem selection_on_closed_subtype {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x)
    {A : Set X} (hA : IsClosed A) :
    ∃ g : C(A, E), ∀ a : A, g a ∈ F a.val := by
  exact ⟨f.restrict A, selection_restrict hf A⟩

/-- A continuous map into a closed convex set can be regarded as a selection of the
constant correspondence with that set as fiber. -/
theorem continuous_map_as_constant_selection {E : Type v} {D : Set E}
    [TopologicalSpace E] (g : C(X, E)) (hg : ∀ x, g x ∈ D) :
    ∃ f : C(X, E), ∀ x, f x ∈ (fun _ : X ↦ D) x := by
  exact ⟨g, hg⟩

/-- A constant correspondence is lower hemicontinuous independently of the target topology. -/
theorem constant_correspondence_lowerHemicontinuous {E : Type v} [TopologicalSpace E]
    (D : Set E) : LowerHemicontinuous (fun _ : X ↦ D) := by
  exact LowerHemicontinuous.const

/-- The union of two lower hemicontinuous correspondences is lower hemicontinuous. -/
theorem union_correspondence_lowerHemicontinuous {E : Type v} [TopologicalSpace E]
    {F H : X → Set E} (hF : LowerHemicontinuous F) (hH : LowerHemicontinuous H) :
    LowerHemicontinuous (fun x ↦ F x ∪ H x) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  have hF' := (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF) U hU
  have hH' := (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hH) U hU
  have hEq : {x | ((F x ∪ H x) ∩ U).Nonempty} =
      {x | (F x ∩ U).Nonempty} ∪ {x | (H x ∩ U).Nonempty} := by
    ext x
    constructor
    · rintro ⟨y, hy, hyU⟩
      rcases hy with hy | hy
      · exact Or.inl ⟨y, hy, hyU⟩
      · exact Or.inr ⟨y, hy, hyU⟩
    · rintro (⟨y, hy, hyU⟩ | ⟨y, hy, hyU⟩)
      · exact ⟨y, Or.inl hy, hyU⟩
      · exact ⟨y, Or.inr hy, hyU⟩
  rw [hEq]
  exact hF'.union hH'

/-- The pullback of a lower hemicontinuous correspondence along a continuous map is lower
hemicontinuous. -/
theorem pullback_correspondence_lowerHemicontinuous {Y E : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] {F : X → Set E} {p : Y → X}
    (hp : Continuous p) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun y ↦ F (p y)) := by
  exact lowerHemicontinuous_comap hp hF

/-- Lower hemicontinuity of a singleton correspondence is exactly continuity of its map. -/
theorem singleton_correspondence_lowerHemicontinuous_iff {E : Type v}
    [TopologicalSpace E] {g : X → E} :
    LowerHemicontinuous (fun x ↦ ({g x} : Set E)) ↔ Continuous g := by
  exact lowerHemicontinuous_singleton_iff

/-- The pointwise closure operation preserves lower hemicontinuity in both directions. -/
theorem closure_correspondence_lowerHemicontinuous_iff {E : Type v}
    [TopologicalSpace E] {F : X → Set E} :
    LowerHemicontinuous (fun x ↦ closure (F x)) ↔ LowerHemicontinuous F := by
  exact lowerHemicontinuous_closure_iff

/-- The metric form of lower hemicontinuity can be used for each fixed center. -/
theorem metric_lowerHemicontinuity_test {E : Type v} [PseudoEMetricSpace E]
    {F : X → Set E} :
    LowerHemicontinuous F ↔
      ∀ y : E, UpperSemicontinuous (fun x ↦ Metric.infEDist y (F x)) := by
  exact lowerHemicontinuous_iff_upperSemicontinuous_infEDist

/-- A continuous distance-to-fiber map gives lower hemicontinuity when fibers are nonempty. -/
theorem lowerHemicontinuous_of_continuous_metric_test {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty)
    (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x))) :
    LowerHemicontinuous F := by
  exact lowerHemicontinuous_of_continuous_infDist hne hd

/-- The joint distance-to-fiber map is continuous exactly when all fixed-center maps are. -/
theorem continuous_joint_infDist_test {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} :
    Continuous (fun q : X × E ↦ Metric.infDist q.2 (F q.1)) ↔
      ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x)) := by
  exact continuous_infDist_prod_iff

/-- A selected map realizes zero in the metric lower-hemi test. -/
theorem selected_map_distance_test {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, Metric.infDist (f x) (F x) = 0 := by
  exact infDist_eq_zero_of_selection hf

/-- A selection of a product correspondence supplies both coordinate selections. -/
theorem product_selection_coordinates {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E × G)}
    (hf : ∀ x, f x ∈ F x ×ˢ H x) :
    (∀ x, (f x).1 ∈ F x) ∧ (∀ x, (f x).2 ∈ H x) := by
  exact coordinate_selections hf

/-- A pair of coordinate selections assembles into a product selection. -/
theorem product_selection_assemble {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E)} {g : C(X, G)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, (ContinuousMap.prodMk f g) x ∈ F x ×ˢ H x := by
  exact selection_prod hf hg

/-- An exact selection of closed convex fibers gives one in their closed convex hull. -/
theorem closedConvexHull_selection {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  intro x
  exact subset_closure (subset_convexHull ℝ _ (hf x))

/-- If every fiber is already closed and convex, the hull selection reduces to the original one. -/
theorem closedConvexHull_selection_eq {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {f : C(X, E)} (hf : ∀ x, f x ∈ closure (convexHull ℝ (F x))) :
    ∀ x, f x ∈ F x := by
  intro x
  simpa only [(hconv x).convexHull_eq, (hclosed x).closure_eq] using hf x

end PropertyCorollaries



section FinalSelectionAPI

open TopologicalSpace


variable {X : Type u} [TopologicalSpace X]

/-- Product fibers are nonempty pointwise. -/
theorem product_fibers_nonempty {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, (F x).Nonempty) (hH : ∀ x, (H x).Nonempty) :
    ∀ x, (F x ×ˢ H x).Nonempty := by
  intro x
  exact (nonempty_prod_fibers hF hH) x

/-- Product fibers are closed pointwise. -/
theorem product_fibers_closed {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, IsClosed (F x)) (hH : ∀ x, IsClosed (H x)) :
    ∀ x, IsClosed (F x ×ˢ H x) := by
  intro x
  exact (isClosed_prod_fibers (F := F) (H := H) hF hH) x

/-- Product fibers are convex pointwise. -/
theorem product_fibers_convex {E G : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, Convex ℝ (F x)) (hH : ∀ x, Convex ℝ (H x)) :
    ∀ x, Convex ℝ (F x ×ˢ H x) := by
  intro x
  exact (hF x).prod (hH x)

/-- Product fibers are compact pointwise. -/
theorem product_fibers_compact {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G}
    (hF : ∀ x, IsCompact (F x)) (hH : ∀ x, IsCompact (H x)) :
    ∀ x, IsCompact (F x ×ˢ H x) := by
  intro x
  exact (isCompact_prod_fibers (F := F) (H := H) hF hH) x

/-- Product correspondences preserve lower hemicontinuity. -/
theorem product_correspondence_lowerHemicontinuous {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G}
    (hF : LowerHemicontinuous F) (hH : LowerHemicontinuous H) :
    LowerHemicontinuous (fun x ↦ F x ×ˢ H x) := by
  exact lowerHemicontinuous_prod (F := F) (H := H) hF hH

/-- Exact selections assemble into a product selection. -/
theorem product_correspondence_selection {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E)} {g : C(X, G)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, (ContinuousMap.prodMk f g) x ∈ F x ×ˢ H x := by
  exact selection_prod hf hg

/-- A singleton correspondence is selected by its defining map. -/
theorem singleton_correspondence_selection {E : Type v} [TopologicalSpace E]
    (g : C(X, E)) : ∀ x, g x ∈ ({g x} : Set E) := by
  intro x
  exact mem_singleton _

/-- A constant correspondence is selected by every constant contained in its fiber. -/
theorem constant_correspondence_selection {E : Type v} [TopologicalSpace E]
    {D : Set E} {y : E} (hy : y ∈ D) :
    ∀ x, (ContinuousMap.const X y) x ∈ (fun _ : X ↦ D) x := by
  intro x
  exact hy

/-- A selected point lies in every closed convex hull of its fiber. -/
theorem selection_in_closedConvexHull {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  exact closedConvexHull_selection hf

/-- Pointwise equality of correspondences preserves lower hemicontinuity. -/
theorem lowerHemicontinuous_of_pointwise_eq {E : Type v} [TopologicalSpace E]
    {F H : X → Set E} (hFH : ∀ x, F x = H x) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous H := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hF ⊢
  intro U hU
  have h := hF U hU
  have hEq : {x | (H x ∩ U).Nonempty} = {x | (F x ∩ U).Nonempty} := by
    ext x
    change (H x ∩ U).Nonempty ↔ (F x ∩ U).Nonempty
    rw [hFH x]
  rw [hEq]
  exact h

/-- Pointwise equality of correspondences preserves selection membership. -/
theorem selection_membership_of_pointwise_eq {E : Type v} [TopologicalSpace E]
    {F H : X → Set E} (hFH : ∀ x, F x = H x) {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) : ∀ x, f x ∈ H x := by
  exact selection_congr hFH hf

/-- Pulling back a selected correspondence along a continuous map gives a selected pullback. -/
theorem selected_pullback {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x)
    {p : Y → X} (hp : Continuous p) :
    ∃ g : C(Y, E), ∀ y, g y ∈ F (p y) := by
  refine ⟨f.comp ⟨p, hp⟩, ?_⟩
  exact selection_precompose hf hp

/-- Restricting a selected map to a closed subtype gives a selected map. -/
theorem selected_closed_restriction {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x)
    (A : Set X) (hA : IsClosed A) :
    ∃ g : C(A, E), ∀ a : A, g a ∈ F a.val := by
  exact selection_on_closed_subtype hf hA

/-- A prescribed map into a closed convex fiber admits an extension. -/
theorem closedConvex_extension_api {E : Type v}
    [T2Space X] [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsClosed D) (hne : D.Nonempty) (hconv : Convex ℝ D)
    {A : Set X} (hA : IsClosed A) (g : C(A, D)) :
    ∃ f : C(X, D), f.restrict A = g := by
  exact exists_extension_to_closedConvex hD hne hconv hA g

/-- A prescribed map extends with range inside the closed convex hull of its range. -/
theorem closedConvexHull_extension_api {E : Type v}
    [T2Space X] [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) (g : C(A, E)) :
    ∃ f : C(X, E), f.restrict A = g ∧ range f ⊆ closure (convexHull ℝ (range g)) := by
  exact exists_extension_range_subset_closedConvexHull hA hne g

/-- Paracompact normal selection applies to any closed convex correspondence. -/
theorem normal_paracompact_selection_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormalSpace X] [ParacompactSpace X] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨f, hf, hmem⟩ := hF.exists_continuous_selection hne hconv hclosed
  exact ⟨⟨f, hf⟩, hmem⟩

/-- A collectionwise normal selection API handles compact-or-whole fibers. -/
theorem collectionwiseNormal_selection_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CollectionwiseNormalSpace X] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalue : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact exists_selection_of_collectionwiseNormal (X := X) inferInstance hF hne hconv hvalue

/-- A normal selection API handles separable compact-or-whole fibers. -/
theorem normal_separable_selection_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [NormalSpace X] {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hvalue : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact exists_selection_of_separableSpace hF hne hconv hvalue

/-- A normal countably paracompact selection API handles separable closed convex fibers. -/
theorem normal_countablyParacompact_separable_selection_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [NormalSpace X] [CountablyParacompactSpace X]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact exists_selection_of_countablyParacompactSpace hF hne hconv hclosed

end FinalSelectionAPI



section CompletionAPI

open TopologicalSpace


variable {X : Type u} [TopologicalSpace X]

/-- The full closed-convex property supplies an exact selection for a named correspondence. -/
theorem complete_selection_api {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : HasClosedConvexSelections.{u,u} X) {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  exact exists_selection_of_hasClosedConvexSelections h hF hne hclosed hconv

/-- The extension property supplies an extension for a named correspondence. -/
theorem complete_extension_api {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : HasClosedConvexSelectionExtensions.{u,u} X) {F : X → Set E}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  exact exists_extension_of_hasClosedConvexSelectionExtensions h hF hne hclosed hconv hA hg

/-- Exact selections persist in the closed convex hull. -/
theorem complete_closedConvexHull_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ closure (convexHull ℝ (F x)) := by
  exact closedConvexHull_selection hf

/-- Exact selections yield metric approximations at every positive radius. -/
theorem complete_approximation_api {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x)
    {ε : ℝ} (hε : 0 < ε) : ∀ x, ∃ z ∈ F x, dist (f x) z < ε := by
  exact exists_approx_selection_of_selection hf hε

/-- Exact selections make the point-to-fiber distance vanish. -/
theorem complete_infDist_api {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, Metric.infDist (f x) (F x) = 0 := by
  exact infDist_eq_zero_of_selection hf

/-- Linear images of exact selections are exact selections. -/
theorem complete_linear_image_api {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {f : C(X, E)} (L : E →L[ℝ] G)
    (hf : ∀ x, f x ∈ F x) : ∀ x, L (f x) ∈ L '' F x := by
  exact linear_image_selection L hf

/-- Scalar images of exact selections are exact selections. -/
theorem complete_scalar_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f : C(X, E)} (a : ℝ) (hf : ∀ x, f x ∈ F x) :
    ∀ x, a • f x ∈ a • F x := by
  exact scalar_selection a hf

/-- Minkowski sums of exact selections are exact selections. -/
theorem complete_add_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : X → Set E} {f g : C(X, E)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x + g x ∈ F x + H x := by
  exact add_selection hf hg

/-- Midpoints of exact selections are exact selections in convex fibers. -/
theorem complete_midpoint_api {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x)
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • g x) ∈ F x := by
  exact midpoint_selection hf hg hconv

/-- Product exact selections are equivalent to coordinate exact selections. -/
theorem complete_product_api {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} :
    (∃ f : C(X, E × G), ∀ x, f x ∈ F x ×ˢ H x) ↔
      (∃ f : C(X, E), ∀ x, f x ∈ F x) ∧ (∃ g : C(X, G), ∀ x, g x ∈ H x) := by
  exact exists_selection_prod_iff

/-- Lower hemicontinuity survives closure of fibers. -/
theorem complete_closure_lowerHemi_api {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun x ↦ closure (F x)) := by
  exact lowerHemicontinuous_closed_hull hF

/-- Lower hemicontinuity survives a continuous pullback. -/
theorem complete_pullback_lowerHemi_api {Y E : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] {F : X → Set E} {p : Y → X}
    (hp : Continuous p) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (fun y ↦ F (p y)) := by
  exact pullback_correspondence_lowerHemicontinuous hp hF

/-- Continuous ordered endpoints admit a midpoint selection in every closed interval fiber. -/
theorem complete_real_interval_api {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ x, a x ≤ b x) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Icc (a x) (b x) := by
  exact exists_selection_Icc_of_continuous ha hb hab

/-- Continuous lower endpoints admit a selection in closed upper rays. -/
theorem complete_upper_ray_api {a : X → ℝ} (ha : Continuous a) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Ici (a x) := by
  exact exists_selection_Ici_of_continuous ha

/-- Continuous upper endpoints admit a selection in closed lower rays. -/
theorem complete_lower_ray_api {b : X → ℝ} (hb : Continuous b) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ Iic (b x) := by
  exact exists_selection_Iic_of_continuous hb


section LastCorollaries

open TopologicalSpace

/-- Closure preserves membership of an exact selection. -/
theorem exact_selection_to_closure {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ closure (F x) := by
  intro x
  exact subset_closure (hf x)

/-- Convex hull preserves membership of an exact selection. -/
theorem exact_selection_to_hull {E : Type v} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ convexHull ℝ (F x) := by
  intro x
  exact subset_convexHull ℝ _ (hf x)

/-- A product of exact selections is exact. -/
theorem exact_selection_product {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {H : X → Set G} {f : C(X, E)} {g : C(X, G)}
    (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, (ContinuousMap.prodMk f g) x ∈ F x ×ˢ H x := by
  exact selection_prod hf hg

/-- Scalar multiplication transports exact selection membership. -/
theorem exact_selection_scalar {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f : C(X, E)} (a : ℝ) (hf : ∀ x, f x ∈ F x) :
    ∀ x, a • f x ∈ a • F x := by
  exact scalar_selection a hf

/-- Minkowski addition transports exact selection membership. -/
theorem exact_selection_add {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F H : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x + g x ∈ F x + H x := by
  exact add_selection hf hg

/-- Minkowski subtraction transports exact selection membership. -/
theorem exact_selection_sub {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F H : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ H x) :
    ∀ x, f x - g x ∈ F x - H x := by
  exact sub_selection hf hg

/-- Convexity transports exact selection membership to midpoints. -/
theorem exact_selection_midpoint {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Set E}
    {f g : C(X, E)} (hf : ∀ x, f x ∈ F x) (hg : ∀ x, g x ∈ F x)
    (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • g x) ∈ F x := by
  exact midpoint_selection hf hg hconv

/-- Linear equivalences transport exact selections. -/
theorem exact_selection_linearEquiv {E G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X → Set E} {f : C(X, E)} (e : E ≃L[ℝ] G)
    (hf : ∀ x, f x ∈ F x) :
    ∀ x, e (f x) ∈ e '' F x := by
  exact linear_equiv_image_selection e hf

/-- Continuous pullback transports exact selections. -/
theorem exact_selection_precompose {Y E : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] {F : X → Set E} {f : C(X, E)}
    (hf : ∀ x, f x ∈ F x) {p : Y → X} (hp : Continuous p) :
    ∀ y, (f.comp ⟨p, hp⟩) y ∈ F (p y) := by
  exact selection_precompose hf hp

/-- Restriction transports exact selections to subtypes. -/
theorem exact_selection_restrict {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) (A : Set X) :
    ∀ a : A, f.restrict A a ∈ F a.val := by
  exact selection_restrict hf A


/-- Every selected fiber is nonempty. -/
theorem exact_selection_nonempty {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, (F x).Nonempty := by
  intro x
  exact ⟨f x, hf x⟩

/-- Closedness of fibers is independent of a selected map. -/
theorem exact_selection_closed {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x)) :
    ∀ x, IsClosed (F x) := by
  exact hclosed

/-- Convexity of fibers is independent of a selected map. -/
theorem exact_selection_convex {E : Type v} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {F : X → Set E} (hconv : ∀ x, Convex ℝ (F x)) :
    ∀ x, Convex ℝ (F x) := by
  exact hconv

/-- Compactness of fibers is independent of a selected map. -/
theorem exact_selection_compact {E : Type v} [TopologicalSpace E]
    {F : X → Set E} (hcompact : ∀ x, IsCompact (F x)) :
    ∀ x, IsCompact (F x) := by
  exact hcompact

/-- A selected point has zero distance to its fiber. -/
theorem exact_selection_zero_distance {E : Type v} [PseudoMetricSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, Metric.infDist (f x) (F x) = 0 := by
  exact infDist_eq_zero_of_selection hf


/-- A selected point belongs to the pointwise convex hull. -/
theorem exact_selection_hull_membership {E : Type v} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ convexHull ℝ (F x) := by
  exact exact_selection_to_hull hf

/-- A selected point belongs to the pointwise closure. -/
theorem exact_selection_closure_membership {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, f x ∈ closure (F x) := by
  exact exact_selection_to_closure hf

/-- Exact selection gives a nonempty selected fiber. -/
theorem exact_selection_fiber_nonempty {E : Type v} [TopologicalSpace E]
    {F : X → Set E} {f : C(X, E)} (hf : ∀ x, f x ∈ F x) :
    ∀ x, (F x).Nonempty := by
  intro x
  exact ⟨f x, hf x⟩

end LastCorollaries

end CompletionAPI


end UWCommons.MichaelSelections
