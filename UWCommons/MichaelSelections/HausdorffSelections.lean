module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import PaperLib.Topology.Hyperspace.Wijsman
public import UWCommons.MichaelSelections.SelectionApplications

/-!
# Approximate nearest points in closed convex sets

As an application of Ernest Michael, *Continuous Selections. I*, Theorem 3.2″,
Example 1.3*, and Proposition 2.5, one can choose approximate nearest points
continuously in both the point and the set, with an arbitrary multiplicative
factor greater than one. The Hausdorff edistance allows unbounded sets as well.
The approximation fixes points that already belong to the set and can extend a
prescribed approximation on a closed set of point–set pairs.
<https://doi.org/10.2307/1969615>

## Compact fibers with a Hausdorff-continuous alternative

The compact-or-whole theorem of §3 extends as follows. Let a lower
hemicontinuous correspondence into a real Banach space have nonempty convex
fibers. Suppose each fiber is compact or agrees at that parameter with a
given Hausdorff-continuous family of nonempty closed convex sets. On a
collectionwise normal domain, every continuous selection on a closed
subset extends to a continuous selection on the entire space. For
separable Banach targets, normality suffices. The continuous approximate
nearest-point rule for the given family permits a geometric sequence of
convex approximations. The closed-set agreement is supplied by
Example 1.3*.

## Wijsman continuity

For a separable real Banach space, fixed-point distances from a countable
dense sequence determine the Wijsman topology of nonempty closed sets.
This makes the convex Wijsman hyperspace metrizable. Michael's theorem
and the closed-set construction then give a continuous approximate
nearest-point rule on the hyperspace times the target, with any prescribed
factor greater than one and compatible values prescribed on a closed
subset. The fixed-distance criterion uses
`PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_iff`.
<https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/Hyperspace/Wijsman.lean>

Pullback along a Wijsman-continuous family works on any parameter space.
Conversely, the existence of continuous approximate nearest-point rules
for every factor greater than one implies Wijsman continuity. On a normal
domain, the compact-or-whole selection theorem with closed-set prescription
also works when the noncompact fibers come from a Wijsman-continuous
family in a separable Banach target. For instance, expanding closed
half-lines in the real line converge in the Wijsman topology to the
whole line, and the Hausdorff edistance does not tend to zero.
-/

public section

open Set Filter Topology TopologicalSpace
open PaperLib.TopologicalSpace.NonemptyCloseds (wijsman continuous_wijsman_iff)
open scoped ENNReal OnePoint

namespace UWCommons.MichaelSelections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subspace of Mathlib's Hausdorff space of closed sets consisting of
nonempty convex sets. Different sets can have infinite Hausdorff edistance. -/
abbrev HausdorffClosedConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {S : Closeds E // (S : Set E).Nonempty ∧ Convex ℝ (S : Set E)}

/-- If a nonempty closed set varies continuously in Hausdorff distance,
the distance from a continuously varying center to it is continuous. -/
theorem continuous_infDist_of_continuous_closeds {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] {c : X → Y} {S : X → Closeds Y}
    (hc : Continuous c) (hS : Continuous S) (hne : ∀ x, (S x : Set Y).Nonempty) :
    Continuous (fun x ↦ Metric.infDist (c x) (S x : Set Y)) := by
  have hd : Continuous (fun x ↦ Metric.infEDist (c x) (S x : Set Y)) :=
    Closeds.continuous_infEDist.comp (hc.prodMk hS)
  exact continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.comp
    (f := fun x ↦ Metric.infEDist (c x) (S x : Set Y))
    (ENNReal.continuousAt_toReal (Metric.infEDist_ne_top (x := c x) (hne x))) hd.continuousAt

/-- The distance used in approximate convex selection is jointly continuous. -/
theorem continuous_infDist_HausdorffClosedConvex :
    Continuous (fun p : E × HausdorffClosedConvex E ↦ Metric.infDist p.1 (p.2.val : Set E)) :=
  continuous_infDist_of_continuous_closeds continuous_fst
    (continuous_subtype_val.comp continuous_snd) (fun p ↦ p.2.property.1)

/-- Evaluation of a closed set as a correspondence is lower hemicontinuous
for the Hausdorff topology. -/
theorem lowerHemicontinuous_coe_closeds {F : Type*} [EMetricSpace F] :
    LowerHemicontinuous (fun S : Closeds F ↦ (S : Set F)) := by
  rw [lowerHemicontinuous_iff_upperSemicontinuous_infEDist]
  intro y
  exact (Closeds.continuous_infEDist.comp (continuous_const.prodMk continuous_id) :
    Continuous (fun S : Closeds F ↦ Metric.infEDist y (S : Set F))).upperSemicontinuous

variable [CompleteSpace E]

/-- A continuous choice of multiplicatively approximate nearest points for
closed convex sets in a real Banach space, with prescription on any closed
subset of the space of point–set pairs. The distance estimate forces `R (x, S)`
to be `x` if `x ∈ S`. -/
theorem exists_approxNearest_HausdorffClosedConvex_extend {k : ℝ} (hk : 1 < k)
    {A : Set (E × HausdorffClosedConvex E)} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ (a.val.2.val : Set E) ∧
      dist (g a) a.val.1 ≤ k * Metric.infDist a.val.1 (a.val.2.val : Set E)) :
    ∃ R : C(E × HausdorffClosedConvex E, E),
      (∀ p, R p ∈ (p.2.val : Set E) ∧ dist (R p) p.1 ≤ k * Metric.infDist p.1 (p.2.val : Set E)) ∧
      R.restrict A = g :=
  exists_selection_extend_dist_le_mul_infDist
    (lowerHemicontinuous_coe_closeds.comp (continuous_subtype_val.comp continuous_snd))
    (fun p ↦ p.2.property.1) (fun p ↦ p.2.val.isClosed) (fun p ↦ p.2.property.2)
    ⟨Prod.fst, continuous_fst⟩ continuous_infDist_HausdorffClosedConvex hk hA hg

/-- A single map gives an approximate nearest-point retraction onto each
nonempty closed convex set and varies continuously with the set. -/
theorem exists_approxNearest_HausdorffClosedConvex {k : ℝ} (hk : 1 < k) :
    ∃ R : C(E × HausdorffClosedConvex E, E),
      (∀ p, R p ∈ (p.2.val : Set E) ∧ dist (R p) p.1 ≤ k * Metric.infDist p.1 (p.2.val : Set E)) ∧
      (∀ p, p.1 ∈ (p.2.val : Set E) → R p = p.1) := by
  obtain ⟨R, hR, _⟩ := exists_approxNearest_HausdorffClosedConvex_extend hk
    (A := ∅) isClosed_empty (g := ContinuousMap.const _ (0 : E)) (fun a ↦ a.property.elim)
  refine ⟨R, hR, fun p hp ↦ dist_le_zero.mp ?_⟩
  simpa [Metric.infDist_zero_of_mem hp] using (hR p).2

/-- For a Hausdorff-continuous family, the approximate retractions are
continuous in the parameter and the point, for any topological parameter space. -/
theorem exists_fiberwise_approxNearest_of_continuous_closeds {X : Type*} [TopologicalSpace X]
    (F : C(X, Closeds E)) (hne : ∀ x, (F x : Set E).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x : Set E)) {k : ℝ} (hk : 1 < k) :
    ∃ R : C(X × E, E),
      (∀ x y, R (x, y) ∈ (F x : Set E) ∧ dist (R (x, y)) y ≤ k * Metric.infDist y (F x : Set E)) ∧
      (∀ x y, y ∈ (F x : Set E) → R (x, y) = y) := by
  let G : C(X, HausdorffClosedConvex E) :=
    ⟨fun x ↦ ⟨F x, hne x, hconv x⟩, F.continuous.subtype_mk _⟩
  let φ : C(X × E, E × HausdorffClosedConvex E) :=
    ⟨fun p ↦ (p.2, G p.1), continuous_snd.prodMk (G.continuous.comp continuous_fst)⟩
  obtain ⟨R, hR, hfix⟩ := exists_approxNearest_HausdorffClosedConvex (E := E) hk
  exact ⟨R.comp φ, fun x y ↦ hR (y, G x), fun x y ↦ hfix (y, G x)⟩

section CompactOrHausdorff

variable {X : Type*} [TopologicalSpace X]

omit [CompleteSpace E] in
private theorem exists_selection_extend_of_compact_or_approxNearest_of_select
    (select : ∀ {F : X → Set E}, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
      (∀ x, Convex ℝ (F x)) → (∀ x, IsClosed (F x)) →
      ∀ {S : Set X}, (∀ x ∉ S, IsCompact (F x)) → ∀ P : C(X × E, E),
        (∀ x ∈ S, ∀ y : E, P (x, y) ∈ F x ∧ ∀ z ∈ F x, dist y (P (x, y)) ≤ 2 * dist y z) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x)
    {D : X → Set E} (hDclosed : ∀ x, IsClosed (D x)) (R : C(X × E, E))
    (hR : ∀ x y, R (x, y) ∈ D x ∧ dist (R (x, y)) y ≤ 2 * Metric.infDist y (D x))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hval : ∀ x, IsCompact (F x) ∨ F x = D x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  refine exists_selection_extend_of_value_property
    (P := fun x K ↦ K.Nonempty ∧ Convex ℝ K ∧ (IsCompact K ∨ K = D x))
    (fun _ y ↦ ⟨singleton_nonempty y, convex_singleton y, Or.inl isCompact_singleton⟩)
    ?_ hF (fun x ↦ ⟨hne x, hconv x, hval x⟩) hA hg
  intro G hG hPG
  let S := {x | G x = D x}
  have hclosed (x : X) : IsClosed (G x) :=
    (hPG x).2.2.elim IsCompact.isClosed (fun h ↦ h ▸ hDclosed x)
  refine select hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1) hclosed
    (S := S) (fun x hx ↦ (hPG x).2.2.resolve_right hx) R ?_
  intro x hx y
  change G x = D x at hx
  rw [hx]
  refine ⟨(hR x y).1, fun z hz ↦ ?_⟩
  rw [dist_comm y (R (x, y))]
  exact (hR x y).2.trans (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hz) (by norm_num))

/-- A Hausdorff-continuous family of closed convex sets may supply the
noncompact fibers in Michael's compact-or-whole selection theorem.
On a collectionwise normal space the selection retains a prescription
on an arbitrary closed subset. -/
theorem exists_selection_extend_of_collectionwiseNormal_of_compact_or_Hausdorff
    (hX : CollectionwiseNormalSpace X)
    (D : C(X, Closeds E)) (hDne : ∀ x, (D x : Set E).Nonempty)
    (hDconv : ∀ x, Convex ℝ (D x : Set E))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hval : ∀ x, IsCompact (F x) ∨ F x = (D x : Set E))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨R, hR, _⟩ := exists_fiberwise_approxNearest_of_continuous_closeds D hDne hDconv
    (show (1 : ℝ) < 2 by norm_num)
  exact exists_selection_extend_of_compact_or_approxNearest_of_select
    (fun hG hne' hconv' hclosed _ hcomp P hP ↦
      exists_selection_of_collectionwiseNormal_of_approxNearest_on hX hG hne' hconv' hclosed
        hcomp P (by norm_num) hP)
    (fun x ↦ (D x).isClosed) R hR hF hne hconv hval hA hg

/-- For the compact-or-Hausdorff-continuous extension theorem in a
separable Banach target, normality of the domain suffices. -/
theorem exists_selection_extend_of_normalSpace_of_compact_or_Hausdorff
    [NormalSpace X] [SeparableSpace E]
    (D : C(X, Closeds E)) (hDne : ∀ x, (D x : Set E).Nonempty)
    (hDconv : ∀ x, Convex ℝ (D x : Set E))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x)) (hval : ∀ x, IsCompact (F x) ∨ F x = (D x : Set E))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨R, hR, _⟩ := exists_fiberwise_approxNearest_of_continuous_closeds D hDne hDconv
    (show (1 : ℝ) < 2 by norm_num)
  exact exists_selection_extend_of_compact_or_approxNearest_of_select
    (fun hG hne' hconv' hclosed _ hcomp P hP ↦
      exists_selection_of_normalSpace_of_approxNearest_on hG hne' hconv' hclosed
        hcomp P (by norm_num) hP)
    (fun x ↦ (D x).isClosed) R hR hF hne hconv hval hA hg

end CompactOrHausdorff

/-- Fixed-distance tests on a dense family imply all the fixed-distance
tests for Wijsman continuity. -/
theorem continuous_infDist_of_denseRange {X M ι : Type*} [TopologicalSpace X]
    [PseudoMetricSpace M] {F : X → Set M} {a : ι → M} (ha : DenseRange a)
    (hd : ∀ i, Continuous (fun x ↦ Metric.infDist (a i) (F x))) (y : M) :
    Continuous (fun x ↦ Metric.infDist y (F x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := ha.exists_dist_lt y (show 0 < ε / 3 by positivity)
  have hclose := Metric.tendsto_nhds.mp ((hd i).continuousAt (x := x)).tendsto
    (ε / 3) (by positivity)
  have estimate (z : X) :
      dist (Metric.infDist y (F z)) (Metric.infDist (a i) (F z)) ≤ dist y (a i) := by
    simpa only [NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt (F z)).dist_le_mul y (a i)
  filter_upwards [hclose] with z hz
  calc
    _ ≤ dist (Metric.infDist y (F z)) (Metric.infDist (a i) (F z)) +
        dist (Metric.infDist (a i) (F z)) (Metric.infDist (a i) (F x)) +
        dist (Metric.infDist (a i) (F x)) (Metric.infDist y (F x)) :=
      dist_triangle4 (Metric.infDist y (F z)) (Metric.infDist (a i) (F z))
        (Metric.infDist (a i) (F x)) (Metric.infDist y (F x))
    _ < ε := by
      have hx : dist (Metric.infDist (a i) (F x)) (Metric.infDist y (F x)) ≤ dist y (a i) :=
        (dist_comm _ _).trans_le (estimate x)
      linarith only [hi, hz, hx, estimate z]

/-- On the space of nonempty closed subsets of a separable metric space,
the Wijsman topology is metrizable. The distances to a fixed countable
dense sequence distinguish the closed sets and determine the topology. -/
theorem metrizableSpace_wijsman (M : Type*) [MetricSpace M] [SeparableSpace M] :
    @MetrizableSpace (NonemptyCloseds M) (wijsman M) := by
  let topology := wijsman M
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (NonemptyCloseds M) := ⟨fun S ↦ hM.false S.nonempty.some⟩
    have : DiscreteTopology (NonemptyCloseds M) := ⟨Subsingleton.elim _ _⟩
    infer_instance
  have := hM
  obtain ⟨a, ha⟩ := exists_dense_seq M
  let D (S : NonemptyCloseds M) (n : ℕ) := Metric.infDist (a n) (S : Set M)
  have hD : Continuous D := continuous_pi fun n ↦
    PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_infDist (a n)
  have ht : Continuous[TopologicalSpace.induced D inferInstance, wijsman M]
      (id : NonemptyCloseds M → NonemptyCloseds M) := by
    let t : TopologicalSpace (NonemptyCloseds M) := TopologicalSpace.induced D inferInstance
    exact (@continuous_wijsman_iff _ _ _ t _).mpr
      (@continuous_infDist_of_denseRange _ _ _ t _ (fun S ↦ (S : Set M)) a ha
        (fun n ↦ (continuous_apply n).comp (continuous_induced_dom : Continuous[t, _] D)))
  have hind : IsInducing D :=
    ⟨le_antisymm (continuous_iff_le_induced.mp hD) (continuous_id_iff_le.mp ht)⟩
  have hinj : Function.Injective D := by
    intro S T hST
    have hdist (y : M) : Metric.infDist y (S : Set M) = Metric.infDist y (T : Set M) := by
      let U : Set M := {z | Metric.infDist z (S : Set M) = Metric.infDist z (T : Set M)}
      have hU : IsClosed U := isClosed_eq (Metric.lipschitz_infDist_pt (S : Set M)).continuous
        (Metric.lipschitz_infDist_pt (T : Set M)).continuous
      have hsub : range a ⊆ U := by
        rintro _ ⟨n, rfl⟩
        exact congr_fun hST n
      exact closure_minimal hsub hU (ha y)
    apply NonemptyCloseds.ext
    ext y
    rw [S.isClosed.mem_iff_infDist_zero S.nonempty, T.isClosed.mem_iff_infDist_zero T.nonempty, hdist]
  exact (show IsEmbedding D from ⟨hind, hinj⟩).metrizableSpace

section WijsmanConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonempty closed convex sets with the topology of fixed-point
distance evaluations. -/
@[expose] def WijsmanClosedConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {K : NonemptyCloseds E // Convex ℝ (K : Set E)}

namespace WijsmanClosedConvex

/-- The underlying nonempty closed set of a convex Wijsman parameter. -/
abbrev toNonemptyCloseds (K : WijsmanClosedConvex E) : NonemptyCloseds E := K.val

noncomputable instance : TopologicalSpace (WijsmanClosedConvex E) :=
  TopologicalSpace.induced toNonemptyCloseds (wijsman E)

instance [SeparableSpace E] : MetrizableSpace (WijsmanClosedConvex E) := by
  let topology := wijsman E
  have : MetrizableSpace (NonemptyCloseds E) := metrizableSpace_wijsman E
  exact (show IsEmbedding (toNonemptyCloseds : WijsmanClosedConvex E → NonemptyCloseds E) from
    ⟨⟨rfl⟩, Subtype.val_injective⟩).metrizableSpace

/-- A family of Wijsman parameters is continuous if distances to all
fixed points vary continuously. -/
theorem continuous_iff_infDist {X : Type*} [TopologicalSpace X] {F : X → WijsmanClosedConvex E} :
    Continuous F ↔ ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x).toNonemptyCloseds) := by
  let topology := wijsman E
  have h : IsInducing (toNonemptyCloseds : WijsmanClosedConvex E → NonemptyCloseds E) := ⟨rfl⟩
  exact h.continuous_iff.trans continuous_wijsman_iff

end WijsmanClosedConvex

variable [CompleteSpace E] [SeparableSpace E]

/-- The approximate nearest-point rule obtained from Proposition 2.5 and
Theorem 3.2″ can vary continuously in the Wijsman topology of a separable
real Banach space. A compatible prescription on a closed set of
parameter–point pairs extends with the same multiplicative bound. -/
theorem exists_approxNearest_WijsmanClosedConvex_extend {k : ℝ} (hk : 1 < k)
    {A : Set (WijsmanClosedConvex E × E)} (hA : IsClosed A) {g : C(A, E)}
    (hg : ∀ a : A, g a ∈ a.val.1.toNonemptyCloseds ∧
      dist (g a) a.val.2 ≤ k * Metric.infDist a.val.2 a.val.1.toNonemptyCloseds) :
    ∃ r : C(WijsmanClosedConvex E × E, E),
      (∀ p, r p ∈ p.1.toNonemptyCloseds ∧
        dist (r p) p.2 ≤ k * Metric.infDist p.2 p.1.toNonemptyCloseds) ∧ r.restrict A = g := by
  let F (K : WijsmanClosedConvex E) := (K.toNonemptyCloseds : Set E)
  have hd (y : E) : Continuous (fun K ↦ Metric.infDist y (F K)) :=
    WijsmanClosedConvex.continuous_iff_infDist.mp continuous_id y
  have hF := lowerHemicontinuous_of_continuous_infDist
    (fun K : WijsmanClosedConvex E ↦ K.toNonemptyCloseds.nonempty) hd
  exact exists_selection_extend_dist_le_mul_infDist (hF.comp continuous_fst)
    (fun p ↦ p.1.toNonemptyCloseds.nonempty) (fun p ↦ p.1.toNonemptyCloseds.isClosed)
    (fun p ↦ p.1.property) ⟨Prod.snd, continuous_snd⟩ (continuous_infDist_prod_iff.mpr hd)
    hk hA hg

/-- Fixed-center distance continuity suffices for an approximate nearest-point
rule on any parameter space in a separable real Banach target. -/
theorem exists_fiberwise_approxNearest_of_continuous_infDist {X : Type*} [TopologicalSpace X]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x)))
    {k : ℝ} (hk : 1 < k) :
    ∃ r : C(X × E, E), ∀ p, r p ∈ F p.1 ∧ dist (r p) p.2 ≤ k * Metric.infDist p.2 (F p.1) := by
  let G (x : X) : WijsmanClosedConvex E := ⟨⟨⟨F x, hclosed x⟩, hne x⟩, hconv x⟩
  have hG : Continuous G := WijsmanClosedConvex.continuous_iff_infDist.mpr hd
  let φ : C(X × E, WijsmanClosedConvex E × E) :=
    ⟨fun p ↦ (G p.1, p.2), (hG.comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨r, hr, _⟩ := exists_approxNearest_WijsmanClosedConvex_extend hk
    (A := ∅) isClosed_empty (g := ContinuousMap.const _ (0 : E)) (fun a ↦ a.property.elim)
  exact ⟨r.comp φ, fun p ↦ hr (φ p)⟩


/-- For nonempty closed convex fibers in a separable real Banach space,
Wijsman continuity is equivalent to the existence of jointly continuous
approximate nearest-point rules for every factor above one. -/
theorem continuous_wijsman_iff_exists_approxNearest {X : Type*} [TopologicalSpace X]
    {F : X → NonemptyCloseds E} (hconv : ∀ x, Convex ℝ (F x : Set E)) :
    Continuous[inferInstance, wijsman E] F ↔
      ∀ k : ℝ, 1 < k → ∃ r : C(X × E, E),
        ∀ p, r p ∈ F p.1 ∧ dist (r p) p.2 ≤ k * Metric.infDist p.2 (F p.1) := by
  let G (x : X) := (F x : Set E)
  constructor
  · intro hd k hk
    exact exists_fiberwise_approxNearest_of_continuous_infDist
      (F := G) (fun x ↦ (F x).nonempty) (fun x ↦ (F x).isClosed) hconv
      (continuous_wijsman_iff.mp hd) hk
  · intro h
    exact continuous_wijsman_iff.mpr
      ((continuous_infDist_prod_iff (F := G)).mp (continuous_infDist_prod_of_approxNearest (F := G) h))

/-- In a separable real Banach target, a Wijsman-continuous family may supply
the noncompact fibers of the compact-or-whole selection theorem on a
normal space. Every prescription on a closed subset extends. -/
theorem exists_selection_extend_of_normalSpace_of_compact_or_wijsman
    {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (D : C(X, WijsmanClosedConvex E))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hconv : ∀ x, Convex ℝ (F x))
    (hval : ∀ x, IsCompact (F x) ∨ F x = ((D x).toNonemptyCloseds : Set E))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨R, hR⟩ := exists_fiberwise_approxNearest_of_continuous_infDist
    (fun x ↦ (D x).toNonemptyCloseds.nonempty) (fun x ↦ (D x).toNonemptyCloseds.isClosed)
    (fun x ↦ (D x).property) (WijsmanClosedConvex.continuous_iff_infDist.mp D.continuous)
    (show (1 : ℝ) < 2 by norm_num)
  exact exists_selection_extend_of_compact_or_approxNearest_of_select
    (fun hG hne' hconv' hclosed _ hcomp P hP ↦
      exists_selection_of_normalSpace_of_approxNearest_on hG hne' hconv' hclosed
        hcomp P (by norm_num) hP)
    (fun x ↦ (D x).toNonemptyCloseds.isClosed) R (fun x y ↦ hR (x, y)) hF hne hconv hval hA hg

end WijsmanConvex

private def expandingHalfLines (x : OnePoint ℕ) : NonemptyCloseds ℝ :=
  x.elim ⟨⟨univ, isClosed_univ⟩, univ_nonempty⟩
    fun n ↦ ⟨⟨Ici (-(n : ℝ)), isClosed_Ici⟩, nonempty_Ici⟩

/-- The expanding real half-lines converge to the whole real line in the
Wijsman topology and have no Hausdorff convergence to that limit. They
are noncompact closed convex fibers, so they give a Wijsman family for
the compact-or-whole selection extension on a compact metrizable domain. -/
theorem exists_continuous_wijsman_not_Hausdorff_halfLines :
    ∃ F : OnePoint ℕ → NonemptyCloseds ℝ,
      (F ∞ : Set ℝ) = univ ∧
      (∀ n : ℕ, (F n : Set ℝ) = Ici (-(n : ℝ))) ∧
      (∀ x, Convex ℝ (F x : Set ℝ)) ∧ Continuous[inferInstance, PaperLib.TopologicalSpace.NonemptyCloseds.wijsman ℝ] F ∧
      ¬ Continuous (fun x ↦ (F x).toCloseds) := by
  refine ⟨expandingHalfLines, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x
    exact x.rec (convex_univ : Convex ℝ (univ : Set ℝ)) fun n ↦ convex_Ici _
  · apply PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_iff.mpr
    intro y
    rw [OnePoint.continuous_iff_from_nat]
    change Tendsto (fun n : ℕ ↦ Metric.infDist y (Ici (-(n : ℝ)))) atTop
      (𝓝 (Metric.infDist y univ))
    have heq : (fun n : ℕ ↦ Metric.infDist y (Ici (-(n : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
      obtain ⟨N, hN⟩ := exists_nat_ge (-y)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact Metric.infDist_zero_of_mem (show -(n : ℝ) ≤ y by
        linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    rw [Metric.infDist_zero_of_mem (mem_univ y)]
    exact tendsto_const_nhds.congr' heq.symm
  · intro h
    have ht := (OnePoint.continuous_iff_from_nat _).mp h
    have hev := (EMetric.tendsto_nhds.mp ht) 1 zero_lt_one
    obtain ⟨n, hn⟩ := hev.exists
    have hdist : Metric.hausdorffEDist (univ : Set ℝ) (Ici (-(n : ℝ))) < 1 := by
      rw [Metric.hausdorffEDist_comm]
      exact hn
    obtain ⟨y, hy, hy'⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
      (x := -(n : ℝ) - 2) (mem_univ _) hdist
    have hnear : dist (-(n : ℝ) - 2) y < 1 := by
      rw [edist_dist, ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.one_ne_top] at hy'
      simpa using hy'
    have hfar : 2 ≤ dist (-(n : ℝ) - 2) y := by
      rw [Real.dist_eq]
      have hy0 : -(n : ℝ) ≤ y := hy
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith

end UWCommons.MichaelSelections
