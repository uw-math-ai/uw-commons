module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.UnitInterval
public import PaperLib.Topology.Separation.NormalMap

import Mathlib.Basic.Denumerable
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Perfect
import Mathlib.Topology.TietzeExtension
import PaperLib.Analysis.SequenceSpace.Compactness
import PaperLib.Topology.Compactness.ParacompactDecomp
import PaperLib.Topology.Compactness.ScatteredCompact
import PaperLib.Topology.Maps.ClosedCover
import PaperLib.Topology.Metrizable.SierpinskiRat
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Baire.Perfect
import UWCommons.MichaelSelections.HausdorffSelections
import UWCommons.MichaelSelections.MetrizableSubspaceExtension
import UWCommons.MichaelSelections.OrdinaryConvexSelections

/-!
# Nonclosed convex fibers in infinite dimensions

The source of the selection problem is Ernest Michael, *Continuous Selections. I*,
Annals of Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.

Even on the compact unit interval, a lower hemicontinuous correspondence with nonempty dense
convex values in a separable Banach space need not have a continuous selection.
Use the sequences in ℓ¹ that eventually agree with a fixed nonzero coordinate
sequence on a countable dense set, and the eventually zero sequences elsewhere.
A selection would express the complement of the dense set as a countable union
of closed sets disjoint from it, contradicting the Baire theorem.

Completeness is also essential in Theorem 3.2″. There exists a lower
hemicontinuous correspondence from the compact unit interval into the normed
space of finitely supported real sequences with the ℓ¹ norm, with nonempty
closed convex values and no continuous selection. At each point of a
countable dense set, prescribe a different small nonzero coordinate. A
selection would be finitely supported at each point, but no uniform bound
on its support could hold on any nonempty open set.
The same normed target also gives an obstruction to extending prescriptions
even to open neighborhoods of a closed subset in a paracompact Hausdorff
space. This illustrates the necessity of complete metrizability in
Michael's *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Theorem 3.1(b), p. 793,
<https://doi.org/10.2140/pjm.1953.3.789>, and in Arens's extension theorem
cited in footnote 3 of the 1956 paper. The finitely supported subspace is
meagre in itself, since it is a countable union of proper closed subspaces.

For the ordinary convex-hull question in footnote 7, the unit interval
example extends to every uncountable Polish domain. More precisely, fix a
subset `S` of a normal space. There is a lower hemicontinuous correspondence
with two convex values, one on `S` and one on its complement, both dense in
the same nonempty compact convex subset of ℓ¹. It has a continuous selection
if and only if both `S` and its complement are countable unions of closed
sets. The same criterion applies to extending any continuous selection
prescribed on a closed Gδ subset. On a Polish domain, the selection property for all convex
correspondences with a common nonempty compact closure holds exactly
when the domain is countable. In that case every continuous selection on
a closed subset also extends.

The countability characterization also holds for any compact Hausdorff
domain. On each uncountable compact Hausdorff space, two convex values
dense in one compact convex subset of ℓ¹ already obstruct selection.
Indeed, a compact Hausdorff space in which every countable subset is a
Gδ is first countable. A nonempty subspace without isolated points would
then contain a countable set without isolated points. In its compact
perfect closure that set is dense and meagre, so it cannot be a Gδ.
The resulting first-countable scattered compact space is countable.
For locally compact paracompact Hausdorff domains, the same selection test
is equivalent to every compact subset being countable. The decomposition
into clopen σ-compact pieces then gives a countable closed discrete cover
of the domain, so ordinary convex selection extends arbitrary closed-set
prescriptions even in incomplete real normed targets.

More generally, let each fiber consist of the sequences in a fixed compact
coordinate box that eventually agree with the coordinates of a bounded
real label times a fixed sequence with no zero coordinates. A continuous
selection exists exactly when the label is continuous on each member of a
countable closed cover. With a prescribed selection on a closed subset,
an increasing closed cover must also agree on that subset at the
corresponding coordinate. This condition is sufficient by applying Tietze
extension coordinate by coordinate. For a closed Gδ prescription the
agreement condition can always be met. When the label has countable range,
the closed cover criterion amounts to requiring that each label class is Fσ.
With a constant zero label there is a compatible closed-set prescription
on a paracompact Hausdorff domain that extends to no open neighborhood.
The zero-label fiber is meagre in itself, so Michael's 1953 extension
characterization rules out its neighborhood extension property.

Intersecting closed convex fibers with a fixed closed unit ball can also
destroy selection when strict feasibility fails. In the real plane with
the maximum norm, a Hausdorff-continuous family of compact segments meets
the square in opposite vertices on the two sides of the origin.
-/

public section

open Set Filter Topology TopologicalSpace
open PaperLib.TopologicalSpace (IsFσ isFσ_iff_eq_iUnion_nat)
open scoped lp ENNReal

namespace UWCommons.MichaelSelections

private def eventualAgreement (a : ℓ¹(ℕ, ℝ)) : Set (ℓ¹(ℕ, ℝ)) :=
  {z | ∃ N : ℕ, ∀ n ≥ N, z n = a n}

private noncomputable def replaceTail (a z : ℓ¹(ℕ, ℝ)) (N : ℕ) : ℓ¹(ℕ, ℝ) :=
  (∑ i ∈ Finset.range N, lp.single 1 i ((z - a) i)) + a

private theorem replaceTail_apply (a z : ℓ¹(ℕ, ℝ)) (N n : ℕ) :
    replaceTail a z N n = if n < N then z n else a n := by
  classical
  simp only [replaceTail, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]
  split_ifs <;> simp

private theorem tendsto_replaceTail (a z : ℓ¹(ℕ, ℝ)) :
    Tendsto (replaceTail a z) atTop (𝓝 z) := by
  have h := (lp.hasSum_single (by norm_num : (1 : ENNReal) ≠ ⊤) (z - a)).tendsto_sum_nat
  change Tendsto (fun N ↦ (∑ i ∈ Finset.range N, lp.single 1 i ((z - a) i)) + a) atTop (𝓝 z)
  simpa only [sub_add_cancel] using h.add_const a

private theorem replaceTail_mem_eventualAgreement (a z : ℓ¹(ℕ, ℝ)) (N : ℕ) :
    replaceTail a z N ∈ eventualAgreement a :=
  ⟨N, fun n hn ↦ by simp [replaceTail_apply, not_lt_of_ge hn]⟩

private theorem dense_eventualAgreement (a : ℓ¹(ℕ, ℝ)) : Dense (eventualAgreement a) := by
  intro z
  exact mem_closure_of_tendsto (tendsto_replaceTail a z)
    (.of_forall (replaceTail_mem_eventualAgreement a z))

private theorem convex_eventualAgreement (z : ℓ¹(ℕ, ℝ)) :
    Convex ℝ (eventualAgreement z) := by
  intro x hx y hy a b _ _ hab
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨max m n, fun k hk ↦ ?_⟩
  change a * x k + b * y k = z k
  rw [hm k ((le_max_left m n).trans hk), hn k ((le_max_right m n).trans hk),
    ← add_mul, hab, one_mul]

private theorem exists_lp_one_all_coordinates_ne_zero :
    ∃ a : ℓ¹(ℕ, ℝ), ∀ n, a n ≠ 0 := by
  let a (n : ℕ) : ℝ := (1 / 2) ^ n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hmem : Memℓp a 1 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (ha _).le] using
      (show Summable a from summable_geometric_two)
  exact ⟨⟨a, hmem⟩, fun n ↦ (ha n).ne'⟩

private theorem eq_iUnion_closed_of_eventualAgreement
    {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b : ℓ¹(ℕ, ℝ)} (hab : ∀ n, a n ≠ b n) (f : C(X, ℓ¹(ℕ, ℝ)))
    (hS : ∀ x ∈ S, f x ∈ eventualAgreement a)
    (hSc : ∀ x ∉ S, f x ∈ eventualAgreement b) :
    IsFσ S := by
  let K (N : ℕ) : Set X := ⋂ n ≥ N, {x | f x n = a n}
  refine isFσ_iff_eq_iUnion_nat.mpr ⟨K, fun N ↦ ?_, ?_⟩
  · refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
    let L := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
    exact isClosed_eq (L.continuous.comp f.continuous) continuous_const
  · ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := hS x hx
      exact mem_iUnion_of_mem N (mem_iInter₂.mpr hN)
    · intro hx
      by_contra hxS
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      obtain ⟨M, hM⟩ := hSc x hxS
      have heq := mem_iInter₂.mp hN (max N M) (le_max_left _ _)
      exact hab _ (heq.symm.trans (hM _ (le_max_right _ _)))

private theorem no_selection_eventualAgreement_of_dense_meagre
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {S : Set X} [DecidablePred (· ∈ S)] (hS : Dense S) (hSm : IsMeagre S)
    {a : ℓ¹(ℕ, ℝ)} (ha : ∀ n, a n ≠ 0) :
    ¬ ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ eventualAgreement (if x ∈ S then a else 0) := by
  rintro ⟨f, hf⟩
  have hSc : IsFσ Sᶜ :=
    eq_iUnion_closed_of_eventualAgreement (fun n ↦ (ha n).symm) f
      (fun x hx ↦ by simpa only [ite_eq_right hx] using hf x)
      (fun x hx ↦ by simpa only [ite_eq_left (not_not.mp hx)] using hf x)
  exact not_isMeagre_of_isGδ_of_dense (PaperLib.TopologicalSpace.isFσ_compl_iff.mp hSc) hS hSm

private theorem lowerHemicontinuous_of_constant_closure
    {X : Type*} [TopologicalSpace X] {F : X → Set (ℓ¹(ℕ, ℝ))} {K : Set (ℓ¹(ℕ, ℝ))}
    (hcl : ∀ x, closure (F x) = K) : LowerHemicontinuous F := by
  rw [← lowerHemicontinuous_closure_iff]
  have hEq : (fun x ↦ closure (F x)) = fun _ ↦ K := funext hcl
  rw [hEq]
  exact LowerHemicontinuous.const

/-- A dense meagre subset of a nonempty Baire space gives a lower
hemicontinuous correspondence with dense convex fibers into ℓ¹ for which
no continuous selection exists. -/
theorem exists_denseConvex_no_selection_of_dense_meagre
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {S : Set X} (hS : Dense S) (hSm : IsMeagre S) :
    ∃ F : X → Set (ℓ¹(ℕ, ℝ)), LowerHemicontinuous F ∧
      (∀ x, Dense (F x)) ∧ (∀ x, Convex ℝ (F x)) ∧
      ¬ ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  classical
  obtain ⟨a, ha⟩ := exists_lp_one_all_coordinates_ne_zero
  let F (x : X) := eventualAgreement (if x ∈ S then a else 0)
  have hFd (x : X) : Dense (F x) := dense_eventualAgreement _
  exact ⟨F, lowerHemicontinuous_of_constant_closure (fun x ↦ (hFd x).closure_eq),
    hFd, fun x ↦ convex_eventualAgreement _, no_selection_eventualAgreement_of_dense_meagre hS hSm ha⟩

/-- The compact unit interval admits a lower hemicontinuous correspondence
with dense convex fibers in ℓ¹ and no continuous selection. -/
theorem exists_denseConvex_no_selection_unitInterval :
    ∃ F : unitInterval → Set (ℓ¹(ℕ, ℝ)), LowerHemicontinuous F ∧
      (∀ x, Dense (F x)) ∧ (∀ x, Convex ℝ (F x)) ∧
      ¬ ∃ f : C(unitInterval, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq unitInterval
  exact exists_denseConvex_no_selection_of_dense_meagre ha (countable_range a).isMeagre

private def coordinateBox (a : ℓ¹(ℕ, ℝ)) : Set (ℓ¹(ℕ, ℝ)) :=
  {z | ∀ n, ‖z n‖ ≤ ‖a n‖}

private theorem coordinateBox_eq_iInter (a : ℓ¹(ℕ, ℝ)) :
    coordinateBox a = ⋂ n, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) ⁻¹' Metric.closedBall 0 ‖a n‖ := by
  ext z
  simp [coordinateBox, Metric.mem_closedBall, dist_zero_right]

private theorem isClosed_coordinateBox (a : ℓ¹(ℕ, ℝ)) : IsClosed (coordinateBox a) := by
  rw [coordinateBox_eq_iInter]
  exact isClosed_iInter fun _ ↦ Metric.isClosed_closedBall.preimage (ContinuousLinearMap.continuous _)

private theorem convex_coordinateBox (a : ℓ¹(ℕ, ℝ)) : Convex ℝ (coordinateBox a) := by
  rw [coordinateBox_eq_iInter]
  exact convex_iInter fun _ ↦ (convex_closedBall _ _).linear_preimage (ContinuousLinearMap.toLinearMap _)

private theorem isCompact_coordinateBox (a : ℓ¹(ℕ, ℝ)) : IsCompact (coordinateBox a) := by
  classical
  rw [← (isClosed_coordinateBox a).closure_eq, lp.isCompact_closure_one_iff]
  refine ⟨(Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖a‖, fun z hz ↦ ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_mono one_ne_zero (show ∀ n, ‖z n‖ ≤ ‖a n‖ from hz)
  · rw [SequenceSpace.isEquiSummableOne_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := (SequenceSpace.isEquiSummableOne_iff.mp
      (SequenceSpace.isEquiSummableOne_singleton a)) ε hε
    refine ⟨J, fun z hz ↦ ?_⟩
    have summableTail (w : ℓ¹(ℕ, ℝ)) :
        Summable (fun n ↦ if n ∈ J then (0 : ℝ) else ‖w n‖) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
        (lp.hasSum_norm_one w).summable
      split_ifs <;> simp
    exact ((summableTail z).tsum_le_tsum (fun n ↦ by
      split_ifs
      · rfl
      · exact hz n) (summableTail a)).trans_lt (hJ a (mem_singleton a))

private theorem closure_eventualAgreement_inter_coordinateBox {a b : ℓ¹(ℕ, ℝ)}
    (hb : b ∈ coordinateBox a) :
    closure (eventualAgreement b ∩ coordinateBox a) = coordinateBox a := by
  refine (closure_minimal inter_subset_right (isClosed_coordinateBox a)).antisymm ?_
  intro z hz
  refine mem_closure_of_tendsto (tendsto_replaceTail b z) (.of_forall fun N ↦
    ⟨replaceTail_mem_eventualAgreement b z N, fun n ↦ ?_⟩)
  rw [replaceTail_apply]
  split_ifs
  · exact hz n
  · exact hb n

/-- The coordinates stay in the box of radii `‖a n‖` and agree eventually
with the coordinates of `r • a`. -/
@[expose] def tailConvexFiber (a : ℓ¹(ℕ, ℝ)) (r : ℝ) : Set (ℓ¹(ℕ, ℝ)) :=
  {z | (∃ N : ℕ, ∀ n ≥ N, z n = (r • a) n) ∧ ∀ n, ‖z n‖ ≤ ‖a n‖}

/-- Each bounded label gives a convex fiber dense in the same compact
convex set. Consequently label-dependent fibers are lower hemicontinuous
for any label function. -/
theorem exists_compact_convex_closure_tailConvexFiber (a : ℓ¹(ℕ, ℝ)) :
    ∃ K : Set (ℓ¹(ℕ, ℝ)), IsCompact K ∧ K.Nonempty ∧ Convex ℝ K ∧
      ∀ r : ℝ, ‖r‖ ≤ 1 → Convex ℝ (tailConvexFiber a r) ∧ closure (tailConvexFiber a r) = K := by
  refine ⟨coordinateBox a, isCompact_coordinateBox a, ⟨a, fun _ ↦ le_rfl⟩,
    convex_coordinateBox a, fun r hr ↦
      ⟨(convex_eventualAgreement (r • a)).inter (convex_coordinateBox a), ?_⟩⟩
  apply closure_eventualAgreement_inter_coordinateBox
  intro n
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

/-- Lower hemicontinuity of the fibers only depends on the bound of the labels. -/
theorem lowerHemicontinuous_tailConvexFiber {X : Type*} [TopologicalSpace X]
    (a : ℓ¹(ℕ, ℝ)) {u : X → ℝ} (hu : ∀ x, ‖u x‖ ≤ 1) :
    LowerHemicontinuous (fun x ↦ tailConvexFiber a (u x)) := by
  obtain ⟨K, _, _, _, hK⟩ := exists_compact_convex_closure_tailConvexFiber a
  exact lowerHemicontinuous_of_constant_closure fun x ↦ (hK (u x) (hu x)).2

private theorem exists_continuous_coordinateBox {X : Type*} [TopologicalSpace X]
    (a : ℓ¹(ℕ, ℝ)) (w : ℕ → C(X, ℝ)) (hw : ∀ n x, ‖w n x‖ ≤ ‖a n‖) :
    ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x n, f x n = w n x := by
  let p (x : X) : ℓ¹(ℕ, ℝ) := ⟨fun n ↦ w n x, by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hw n x)
      (lp.hasSum_norm_one a).summable⟩
  let pBox (x : X) : coordinateBox a := ⟨p x, fun n ↦ hw n x⟩
  let e (z : coordinateBox a) : ℕ → ℝ := fun n ↦ z.val n
  let : CompactSpace (coordinateBox a) := isCompact_iff_compactSpace.mp (isCompact_coordinateBox a)
  have hec : Continuous e := continuous_pi fun n ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).continuous.comp continuous_subtype_val
  have he : IsEmbedding e := (hec.isClosedEmbedding fun _ _ h ↦
    Subtype.ext (lp.ext h)).isEmbedding
  have hpcont : Continuous pBox := he.continuous_iff.mpr <| continuous_pi fun n ↦ (w n).continuous
  exact ⟨⟨p, continuous_subtype_val.comp hpcont⟩, fun _ _ ↦ rfl⟩

private theorem exists_tailConvexSelection_extend_of_cover {X : Type*}
    [TopologicalSpace X] [NormalSpace X]
    {a : ℓ¹(ℕ, ℝ)} {u : X → ℝ} (hu : ∀ x, ‖u x‖ ≤ 1)
    {D : Set X} (hD : IsClosed D) {g : C(D, ℓ¹(ℕ, ℝ))}
    (hg : ∀ x : D, g x ∈ tailConvexFiber a (u x.1))
    {K : ℕ → Set X} (hKm : Monotone K) (hK : ∀ n, IsClosed (K n) ∧ ContinuousOn u (K n))
    (hcov : Dᶜ ⊆ ⋃ n, K n) (hKg : ∀ n (x : D), x.1 ∈ K n → g x n = u x.1 * a n) :
    ∃ f : C(X, ℓ¹(ℕ, ℝ)), (∀ x, f x ∈ tailConvexFiber a (u x)) ∧ f.restrict D = g := by
  classical
  let L (n : ℕ) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
  have hext (n : ℕ) : ∃ w : C(X, ℝ), (∀ x, ‖w x‖ ≤ ‖a n‖) ∧
      (∀ x ∈ K n, w x = u x * a n) ∧ ∀ x : D, w x.1 = g x n := by
    let p (x : X) := if hx : x ∈ D then g ⟨x, hx⟩ n else u x * a n
    have hpK : EqOn p (fun x ↦ u x * a n) (K n) := by
      intro x hx
      by_cases hxD : x ∈ D
      · simpa only [p, dite_eq_left hxD] using hKg n ⟨x, hxD⟩ hx
      · simp only [p, dite_eq_right hxD]
    have hpD (x : D) : p x.1 = g x n := dite_eq_left x.property
    have hpDc : ContinuousOn p D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((L n).continuous.comp g.continuous).congr (fun x ↦ (hpD x).symm)
    have hpKc : ContinuousOn p (K n) :=
      ((hK n).2.mul continuousOn_const).congr hpK
    let p₀ : C(↥(D ∪ K n), ℝ) := ⟨_, (continuousOn_iff_continuous_domRestrict.mp
      (hpDc.union_of_isClosed hpKc hD (hK n).1))⟩
    have hp₀ (x : ↥(D ∪ K n)) : p₀ x ∈ Icc (-‖a n‖) ‖a n‖ := by
      apply (abs_le (a := p₀ x) (b := ‖a n‖)).mp
      rw [← Real.norm_eq_abs]
      rcases x.2 with hx | hx
      · change ‖p x.1‖ ≤ _
        rw [hpD ⟨x.1, hx⟩]
        exact (hg ⟨x.1, hx⟩).2 n
      · change ‖p x.1‖ ≤ _
        rw [hpK hx, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hu _)
    obtain ⟨w, hw, hwp⟩ := p₀.exists_extension_forall_mem_of_isClosedEmbedding hp₀
      ⟨0, by simp⟩ (hD.union (hK n).1).isClosedEmbedding_subtypeVal
    refine ⟨w, ?_,
      fun x hx ↦ congrFun hwp ⟨x, Or.inr hx⟩ |>.trans (hpK hx),
      fun x ↦ congrFun hwp ⟨x.1, Or.inl x.2⟩ |>.trans (hpD x)⟩
    intro x
    rw [Real.norm_eq_abs, abs_le]
    exact hw x
  choose w hw hwK hwD using hext
  obtain ⟨f, hf⟩ := exists_continuous_coordinateBox a w hw
  refine ⟨f, fun x ↦ ⟨?_, fun n ↦ (hf x n).symm ▸ hw n x⟩,
    ContinuousMap.ext fun x ↦ lp.ext (funext fun n ↦ (hf x.1 n).trans (hwD n x))⟩
  by_cases hxD : x ∈ D
  · have heq : f x = g ⟨x, hxD⟩ := lp.ext
      (funext fun n ↦ (hf x n).trans (hwD n ⟨x, hxD⟩))
    rw [heq]
    exact (hg ⟨x, hxD⟩).1
  obtain ⟨n, hx⟩ := mem_iUnion.mp (hcov hxD)
  exact ⟨n, fun k hk ↦ (hf x k).trans (hwK k x (hKm hk hx))⟩

/-- A prescription on an arbitrary closed subset extends precisely when
there is an increasing closed cover on which the labels are continuous,
with the prescribed coordinates agreeing at each stage. -/
theorem exists_tailConvexSelection_extend_iff {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {a : ℓ¹(ℕ, ℝ)} (ha : ∀ n, a n ≠ 0) {u : X → ℝ} (hu : ∀ x, ‖u x‖ ≤ 1)
    {D : Set X} (hD : IsClosed D) {g : C(D, ℓ¹(ℕ, ℝ))}
    (hg : ∀ x : D, g x ∈ tailConvexFiber a (u x.1)) :
    (∃ f : C(X, ℓ¹(ℕ, ℝ)), (∀ x, f x ∈ tailConvexFiber a (u x)) ∧ f.restrict D = g) ↔
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsClosed (K n) ∧ ContinuousOn u (K n)) ∧
        (⋃ n, K n) = univ ∧ ∀ n (x : D), x.1 ∈ K n → g x n = u x.1 * a n := by
  classical
  let L (n : ℕ) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
  constructor
  · rintro ⟨f, hf, hfg⟩
    let v (n : ℕ) (x : X) := f x n / a n
    have hv (n : ℕ) : Continuous (v n) := ((L n).continuous.comp f.continuous).div_const _
    let K (n : ℕ) := ⋂ k ≥ n, {x | v k x = v n x}
    have hmem (x : X) (n : ℕ) : x ∈ K n ↔ ∀ k ≥ n, v k x = u x := by
      constructor
      · intro hx k hk
        obtain ⟨m, hm⟩ := (hf x).1
        have heq : v (max n m) x = u x := by
          dsimp [v]
          rw [hm _ (le_max_right n m), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            mul_div_cancel_right₀ _ (ha _)]
        exact (mem_iInter₂.mp hx k hk).trans
          ((mem_iInter₂.mp hx (max n m) (le_max_left n m)).symm.trans heq)
      · intro h
        exact mem_iInter₂.mpr fun k hk ↦ (h k hk).trans (h n le_rfl).symm
    refine ⟨K, fun n m hnm x hx ↦ (hmem x m).mpr fun k hk ↦ (hmem x n).mp hx k (hnm.trans hk),
      fun n ↦ ⟨isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_eq (hv k) (hv n),
        (hv n).continuousOn.congr fun x hx ↦ ((hmem x n).mp hx n le_rfl).symm⟩, ?_, ?_⟩
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨n, hn⟩ := (hf x).1
      refine mem_iUnion_of_mem n ((hmem x n).mpr fun k hk ↦ ?_)
      dsimp [v]
      rw [hn k hk, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ha k)]
    · intro n x hx
      have heq : f x.1 = g x := DFunLike.congr_fun hfg x
      have hv' := (hmem x.1 n).mp hx n le_rfl
      rw [← heq]
      exact (div_eq_iff (ha n)).mp hv'
  · rintro ⟨K, hKm, hK, hcov, hKg⟩
    exact exists_tailConvexSelection_extend_of_cover hu hD hg hKm hK (hcov ▸ subset_univ _) hKg

/-- For a prescription on a closed Gδ subset, a countable closed cover
on which the labels are continuous is sufficient and necessary. -/
theorem exists_tailConvexSelection_extend_isGDelta_iff
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {a : ℓ¹(ℕ, ℝ)}
    (ha : ∀ n, a n ≠ 0) {u : X → ℝ} (hu : ∀ x, ‖u x‖ ≤ 1)
    {D : Set X} (hD : IsClosed D) (hDG : IsGδ D) {g : C(D, ℓ¹(ℕ, ℝ))}
    (hg : ∀ x : D, g x ∈ tailConvexFiber a (u x.1)) :
    (∃ f : C(X, ℓ¹(ℕ, ℝ)), (∀ x, f x ∈ tailConvexFiber a (u x)) ∧ f.restrict D = g) ↔
      ∃ C : ℕ → Set X, (∀ n, IsClosed (C n) ∧ ContinuousOn u (C n)) ∧ ⋃ n, C n = univ := by
  constructor
  · intro h
    obtain ⟨K, _, hK, hcov, _⟩ := (exists_tailConvexSelection_extend_iff ha hu hD hg).mp h
    exact ⟨K, hK, hcov⟩
  · rintro ⟨C, hC, hcov⟩
    obtain ⟨V, hV, hVcov⟩ := isFσ_iff_eq_iUnion_nat.mp
      (PaperLib.TopologicalSpace.isFσ_compl_iff.mpr hDG)
    let K (n : ℕ) := (⋃ i ≤ n, C i) ∩ (⋃ j ≤ n, V j)
    have hKD (n : ℕ) : K n ⊆ Dᶜ :=
      inter_subset_right.trans (iUnion₂_subset fun j _ ↦ hVcov ▸ subset_iUnion V j)
    refine exists_tailConvexSelection_extend_of_cover hu hD hg
      (K := K) (fun n m hnm ↦ ?_) (fun n ↦ ?_) ?_
      (fun n x hx ↦ (hKD n hx x.property).elim)
    · rintro x ⟨hx, hy⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hy
      exact ⟨mem_iUnion₂.mpr ⟨i, hi.trans hnm, hxi⟩, mem_iUnion₂.mpr ⟨j, hj.trans hnm, hxj⟩⟩
    · refine ⟨((finite_le_nat n).isClosed_biUnion fun i _ ↦ (hC i).1).inter
        ((finite_le_nat n).isClosed_biUnion fun j _ ↦ hV j), ?_⟩
      exact (PaperLib.ContinuousOn.biUnion_of_isClosed (finite_le_nat n)
        (fun i _ ↦ (hC i).1) (fun i _ ↦ (hC i).2)).mono inter_subset_left
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hVcov ▸ hx)
      exact mem_iUnion_of_mem (max i j) ⟨mem_iUnion₂.mpr ⟨i, le_max_left _ _, hi⟩,
        mem_iUnion₂.mpr ⟨j, le_max_right _ _, hj⟩⟩

/-- For a countable partition encoded by real labels, extension from a
closed Gδ subset is equivalent to the Fσ condition on each label class. -/
theorem exists_tailConvexSelection_extend_countableRange_iff
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {a : ℓ¹(ℕ, ℝ)}
    (ha : ∀ n, a n ≠ 0) {u : X → ℝ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hcount : (range u).Countable) {D : Set X} (hD : IsClosed D) (hDG : IsGδ D)
    {g : C(D, ℓ¹(ℕ, ℝ))} (hg : ∀ x : D, g x ∈ tailConvexFiber a (u x.1)) :
    (∃ f : C(X, ℓ¹(ℕ, ℝ)), (∀ x, f x ∈ tailConvexFiber a (u x)) ∧ f.restrict D = g) ↔
      ∀ r : ℝ, IsFσ (u ⁻¹' {r}) := by
  rw [exists_tailConvexSelection_extend_isGDelta_iff ha hu hD hDG hg]
  constructor
  · rintro ⟨C, hC, hcov⟩ r
    refine isFσ_iff_eq_iUnion_nat.mpr ⟨fun n ↦ C n ∩ u ⁻¹' {r},
      fun n ↦ (hC n).2.preimage_isClosed_of_isClosed (hC n).1 isClosed_singleton, ?_⟩
    rw [← iUnion_inter, hcov, univ_inter]
  · intro h
    choose A hA hAcov using fun r : range u ↦ isFσ_iff_eq_iUnion_nat.mp (h r.1)
    let : Countable (range u) := hcount.to_subtype
    let family := insert (∅ : Set X) (range fun p : range u × ℕ ↦ A p.1 p.2)
    obtain ⟨C, hC⟩ := ((countable_range _).insert ∅ : family.Countable).exists_eq_range
      ⟨∅, mem_insert _ _⟩
    change family = range C at hC
    have hsub (r : range u) (n : ℕ) : A r n ⊆ u ⁻¹' {r.1} :=
      hAcov r ▸ subset_iUnion (A r) n
    refine ⟨C, fun n ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · have hn : C n ∈ family := hC.symm ▸ mem_range_self n
      rcases mem_insert_iff.mp hn with hn | ⟨⟨r, j⟩, hj⟩
      · rw [hn]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      · rw [← hj]
        exact ⟨hA r j, continuousOn_const.congr fun x hx ↦ hsub r j hx⟩
    · let r : range u := ⟨u x, mem_range_self x⟩
      have hxr : x ∈ u ⁻¹' {r.1} := mem_singleton (u x)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hAcov r ▸ hxr)
      have hj' : A r j ∈ family := mem_insert_of_mem _ ⟨(r, j), rfl⟩
      obtain ⟨n, hn⟩ := hC ▸ hj'
      exact mem_iUnion_of_mem n (hn.symm ▸ hj)

/-- Two convex values with a common compact closure can encode membership in
any subset of a normal space. A continuous selection prescribed on a closed
Gδ subset extends exactly when both parts of the partition are countable
unions of closed sets. Setting the prescribed subset to empty gives the
criterion for ordinary selection. -/
theorem exists_twoConvexValues_commonCompactClosure_extension_iff
    {X : Type*} [TopologicalSpace X] [NormalSpace X] (S : Set X) :
    ∃ (K : Set (ℓ¹(ℕ, ℝ))) (F : X → Set (ℓ¹(ℕ, ℝ))),
      IsCompact K ∧ K.Nonempty ∧ Convex ℝ K ∧ LowerHemicontinuous F ∧
      (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) ∧
      (∀ x y, (x ∈ S ↔ y ∈ S) → F x = F y) ∧
      ∀ {D : Set X}, IsClosed D → IsGδ D →
        ∀ g : C(D, ℓ¹(ℕ, ℝ)), (∀ x : D, g x ∈ F x.1) →
          ((∃ f : C(X, ℓ¹(ℕ, ℝ)), (∀ x, f x ∈ F x) ∧ f.restrict D = g) ↔
            IsFσ S ∧ IsFσ Sᶜ) := by
  classical
  obtain ⟨a, ha⟩ := exists_lp_one_all_coordinates_ne_zero
  let u (x : X) : ℝ := if x ∈ S then 1 else 0
  have hu (x : X) : ‖u x‖ ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [u, hx]
  have hcount : (range u).Countable :=
    ((finite_singleton (0 : ℝ)).insert 1).countable.mono <|
      range_subset_iff.mpr fun x ↦ by by_cases hx : x ∈ S <;> simp [u, hx]
  obtain ⟨K, hK, hne, hconv, hclose⟩ := exists_compact_convex_closure_tailConvexFiber a
  refine ⟨K, fun x ↦ tailConvexFiber a (u x), hK, hne, hconv, lowerHemicontinuous_tailConvexFiber a hu,
    fun x ↦ hclose (u x) (hu x), fun x y h ↦ ?_, ?_⟩
  · simp only [u, propext h]
  · intro D hD hDG g hg
    rw [exists_tailConvexSelection_extend_countableRange_iff ha hu hcount hD hDG hg]
    have h₁ : u ⁻¹' {1} = S := by
      ext x
      by_cases hx : x ∈ S <;> simp [u, hx]
    have h₀ : u ⁻¹' {0} = Sᶜ := by
      ext x
      by_cases hx : x ∈ S <;> simp [u, hx]
    constructor
    · exact fun h ↦ ⟨h₁ ▸ h 1, h₀ ▸ h 0⟩
    · rintro ⟨hS, hSc⟩ r
      by_cases h1 : r = 1
      · simpa only [h1, h₁] using hS
      by_cases h0 : r = 0
      · simpa only [h0, h₀] using hSc
      have hEmpty : u ⁻¹' {r} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        rcases (show u x = 1 ∨ u x = 0 by by_cases hxS : x ∈ S <;> simp [u, hxS]) with h | h
        · exact h1 ((mem_singleton_iff.mp hx).symm.trans h)
        · exact h0 ((mem_singleton_iff.mp hx).symm.trans h)
      exact hEmpty ▸ IsFσ.empty

/-- Even when every fiber is convex and has the same compact convex closure
in a separable Banach target, there need not be a selection on the unit
interval. This distinguishes ordinary from closed convex hulls in footnote 7. -/
theorem exists_convex_commonCompactClosure_no_selection_unitInterval :
    ∃ (K : Set (ℓ¹(ℕ, ℝ))) (F : unitInterval → Set (ℓ¹(ℕ, ℝ))),
      IsCompact K ∧ K.Nonempty ∧ Convex ℝ K ∧ LowerHemicontinuous F ∧
      (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) ∧
      ¬ ∃ f : C(unitInterval, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq unitInterval
  obtain ⟨K, F, hK, hne, hconv, hF, hclosure, _, hselect⟩ :=
    exists_twoConvexValues_commonCompactClosure_extension_iff (range s)
  refine ⟨K, F, hK, hne, hconv, hF, hclosure, fun ⟨f, hf⟩ ↦ ?_⟩
  have h := (hselect isClosed_empty isOpen_empty.isGδ (f.restrict ∅)
    (fun x ↦ hf x)).mp ⟨f, hf, rfl⟩
  exact not_isMeagre_of_isGδ_of_dense
    (PaperLib.TopologicalSpace.isFσ_compl_iff.mp h.2) hs (countable_range s).isMeagre

private theorem countable_of_isGδ_all {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    (h : ∀ S : Set X, IsGδ S) : Countable X := by
  by_contra hX
  obtain ⟨D, hD, hne, _⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (α := X) isClosed_univ (fun hc ↦ hX (countable_univ_iff.mp hc))
  let : IsCompletelyMetrizableSpace D := hD.closed.isCompletelyMetrizableSpace
  let : PerfectSpace D := TopologicalSpace.preperfect_iff_perfectSpace_subtype.mp hD.acc
  let : Nonempty D := hne.to_subtype
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq D
  have hG : IsGδ (range s) := by
    have hpre := (h (Subtype.val '' range s)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : D → X))
    rwa [preimage_image_eq _ Subtype.val_injective] at hpre
  exact not_isMeagre_of_isGδ_of_dense hG hs (countable_range s).isMeagre

/-- A Polish space is countable if and only if every lower hemicontinuous
correspondence into real ℓ¹ with convex values and one common nonempty compact
closure admits a continuous selection. The converse already follows from
correspondences taking just two convex values. -/
theorem countable_iff_convexSelections_commonCompactClosure_lp
    {X : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] :
    Countable X ↔ ∀ (K : Set (ℓ¹(ℕ, ℝ))) (F : X → Set (ℓ¹(ℕ, ℝ))),
      IsCompact K → K.Nonempty → LowerHemicontinuous F →
      (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) →
      ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro hX K F _ hK hF hclosure
    let : Countable X := hX
    have hne (x : X) : (F x).Nonempty := closure_nonempty_iff.mp ((hclosure x).2.symm ▸ hK)
    obtain ⟨f, hf, _⟩ := exists_convex_selection_extend_of_countable hF hne
      (fun x ↦ (hclosure x).1) (A := ∅) isClosed_empty (g := ContinuousMap.const _ 0)
      (fun x ↦ x.property.elim)
    exact ⟨f, hf⟩
  · intro select
    apply countable_of_isGδ_all
    intro S
    obtain ⟨K, F, hK, hne, _, hF, hclosure, _, hselect⟩ :=
      exists_twoConvexValues_commonCompactClosure_extension_iff S
    obtain ⟨f, hf⟩ := select K F hK hne hF hclosure
    exact PaperLib.TopologicalSpace.isFσ_compl_iff.mp
      ((hselect isClosed_empty isOpen_empty.isGδ (f.restrict ∅)
        (fun x ↦ hf x)).mp ⟨f, hf, rfl⟩).2

private theorem firstCountableTopology_of_isGDelta_singletons
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (h : ∀ x : X, IsGδ ({x} : Set X)) : FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hEq⟩ := isGδ_iff_eq_iInter_nat.mp (h x)
  have hx (n : ℕ) : x ∈ U n := mem_iInter.mp (hEq ▸ mem_singleton x) n
  choose V hV hVU using fun n ↦ (closed_nhds_basis x).mem_iff.mp ((hU n).mem_nhds (hx n))
  have hInter : (⋂ n, V n) = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
    · rw [hEq]
      exact iInter_mono hVU
    · exact mem_iInter.mpr fun n ↦ mem_of_mem_nhds (hV n).1
  have hBasis : (𝓝 x).HasBasis (fun _ : Finset ℕ ↦ True) (fun s ↦ ⋂ n ∈ s, V n) := by
    refine ⟨fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
    · obtain ⟨K, ⟨hK, hKc⟩, hKW⟩ := (nhds_basis_closeds x).mem_iff.mp hW
      obtain ⟨s, hs⟩ := hKc.isCompact.elim_finite_subfamily_closed V
        (fun n ↦ (hV n).2) (by rwa [hInter, disjoint_singleton_right])
      exact ⟨s, trivial, (subset_compl_iff_disjoint_left.mpr hs).trans hKW⟩
    · rintro ⟨s, -, hs⟩
      exact mem_of_superset ((biInter_finset_mem s).2 (fun n _ ↦ (hV n).1)) hs
  exact hBasis.isCountablyGenerated

private theorem exists_countable_preperfect_subset {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : Set X} (hS : Preperfect S) (hne : S.Nonempty) :
    ∃ D ⊆ S, D.Nonempty ∧ D.Countable ∧ Preperfect D := by
  classical
  choose B hB using fun x : S ↦ (𝓝 (x : X)).exists_antitone_basis
  have hstep (x : S) (n : ℕ) : ∃ y : S, (y : X) ∈ B x n ∧ (y : X) ≠ x := by
    obtain ⟨y, ⟨hyB, hyS⟩, hy⟩ := preperfect_iff_nhds.mp hS x x.property _
      ((hB x).toHasBasis.mem_of_mem trivial)
    exact ⟨⟨y, hyS⟩, hyB, hy⟩
  choose next hnext hne_next using hstep
  let visit (path : List ℕ) : S :=
    path.foldr (fun n x ↦ next x n) ⟨hne.choose, hne.choose_spec⟩
  let D := range (fun path ↦ (visit path : X))
  refine ⟨D, range_subset_iff.mpr fun path ↦ (visit path).property, range_nonempty _,
    countable_range _, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨path, rfl⟩ W hW
  obtain ⟨n, -, hn⟩ := (hB (visit path)).toHasBasis.mem_iff.mp hW
  exact ⟨visit (n :: path), ⟨hn (hnext _ _), mem_range_self (n :: path)⟩, hne_next _ _⟩

/-- In a compact Hausdorff space, countability already follows if every
countable subset is a Gδ. -/
theorem countable_iff_isGDelta_countable_of_compactSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Countable X ↔ ∀ S : Set X, S.Countable → IsGδ S := by
  constructor
  · intro hX S _
    let : Countable X := hX
    apply PaperLib.TopologicalSpace.isFσ_compl_iff.mp
    simpa only [biUnion_of_singleton] using
      IsFσ.biUnion_of_isClosed Sᶜ.to_countable (F := fun x ↦ {x}) (fun _ _ ↦ isClosed_singleton)
  · intro h
    let : FirstCountableTopology X :=
      firstCountableTopology_of_isGDelta_singletons fun x ↦ h {x} (countable_singleton x)
    apply IsScatteredSpace.countable_of_firstCountableTopology_of_compactSpace
    intro S hS
    by_contra! hno
    have hperf : Preperfect S := by
      rw [preperfect_iff_nhds]
      intro x hx W hW
      obtain ⟨U, ⟨hxU, hU⟩, hUW⟩ := (nhds_basis_opens x).mem_iff.mp hW
      by_contra! hW'
      apply hno x hx U hU
      exact Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hW' y ⟨hUW hy.1, hy.2⟩))
        (singleton_subset_iff.mpr ⟨hxU, hx⟩)
    obtain ⟨D, _, hDne, hDc, hDperf⟩ := exists_countable_preperfect_subset hperf hS
    let P := closure D
    have hP := hDperf.perfect_closure
    let : CompactSpace P := isCompact_iff_compactSpace.mp hP.closed.isCompact
    let : PerfectSpace P := TopologicalSpace.preperfect_iff_perfectSpace_subtype.mp hP.acc
    let : Nonempty P := (hDne.mono subset_closure).to_subtype
    let D' : Set P := Subtype.val ⁻¹' D
    have hD' : D'.Countable := hDc.preimage Subtype.val_injective
    have hDense : Dense D' := by
      rw [dense_iff_closure_eq, (IsInducing.subtypeVal.closure_eq_preimage_closure_image)]
      rw [show Subtype.val '' D' = D by
        change Subtype.val '' (Subtype.val ⁻¹' D : Set P) = D
        rw [image_preimage_eq_inter_range, Subtype.range_val,
          inter_eq_left.mpr (subset_closure : D ⊆ P)]]
      exact eq_univ_iff_forall.mpr fun x ↦ x.property
    exact not_isMeagre_of_isGδ_of_dense ((h D hDc).preimage continuous_subtype_val)
      hDense hD'.isMeagre

private theorem isGDelta_of_twoConvexValues_selection {X : Type*}
    [TopologicalSpace X] [NormalSpace X]
    (select : ∀ (K : Set (ℓ¹(ℕ, ℝ))) (F : X → Set (ℓ¹(ℕ, ℝ))),
      IsCompact K → K.Nonempty → LowerHemicontinuous F →
      (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) →
      (∀ x y z, F x = F y ∨ F x = F z ∨ F y = F z) →
      ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x)
    (S : Set X) : IsGδ S := by
  obtain ⟨K, F, hK, hne, _, hF, hclosure, htwo, hselect⟩ :=
    exists_twoConvexValues_commonCompactClosure_extension_iff S
  classical
  have hp (x y z : X) : F x = F y ∨ F x = F z ∨ F y = F z := by
    have h : (x ∈ S ↔ y ∈ S) ∨ (x ∈ S ↔ z ∈ S) ∨ (y ∈ S ↔ z ∈ S) := by tauto
    exact h.imp (htwo x y) (fun h ↦ h.imp (htwo x z) (htwo y z))
  obtain ⟨f, hf⟩ := select K F hK hne hF hclosure hp
  exact PaperLib.TopologicalSpace.isFσ_compl_iff.mp
    ((hselect isClosed_empty isOpen_empty.isGδ (f.restrict ∅)
      (fun x ↦ hf x)).mp ⟨f, hf, rfl⟩).2

/-- On a compact Hausdorff space, selections for all lower hemicontinuous
convex-valued correspondences with a common compact closure in ℓ¹ exist
exactly when the domain is countable. The converse needs only two values. -/
theorem countable_iff_convexSelections_commonCompactClosure_lp_of_compactSpace
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Countable X ↔ ∀ (K : Set (ℓ¹(ℕ, ℝ))) (F : X → Set (ℓ¹(ℕ, ℝ))),
      IsCompact K → K.Nonempty → LowerHemicontinuous F →
      (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) →
      (∀ x y z, F x = F y ∨ F x = F z ∨ F y = F z) →
      ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro hX K F _ hK hF hclosure _
    let : Countable X := hX
    have hne (x : X) : (F x).Nonempty := closure_nonempty_iff.mp ((hclosure x).2.symm ▸ hK)
    obtain ⟨f, hf, _⟩ := exists_convex_selection_extend_of_countable hF hne
      (fun x ↦ (hclosure x).1) (A := ∅) isClosed_empty (g := ContinuousMap.const _ 0)
      (fun x ↦ x.property.elim)
    exact ⟨f, hf⟩
  · intro select
    exact countable_iff_isGDelta_countable_of_compactSpace.mpr fun S _ ↦
      isGDelta_of_twoConvexValues_selection select S

/-- A locally compact paracompact Hausdorff space whose compact subsets are
countable is a countable union of closed discrete subsets. -/
theorem exists_closedDiscrete_cover_of_countable_compact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [ParacompactSpace X] [T2Space X]
    (h : ∀ K : Set X, IsCompact K → K.Countable) :
    ∃ L : ℕ → Set X, (∀ n, IsClosed (L n) ∧ IsDiscrete (L n)) ∧ ⋃ n, L n = univ := by
  obtain ⟨ι, C, _, hC, hCσ, hdisj, hcov⟩ :=
    exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact (X := X)
  have hcount (i : ι) : (C i).Countable := by
    obtain ⟨K, hK, hKi⟩ := hCσ i
    rw [← hKi]
    exact countable_iUnion fun n ↦ h (K n) (hK n)
  choose e he using fun i ↦ @Countable.exists_injective_nat (C i) (hcount i).to_subtype
  let L (n : ℕ) : Set X := ⋃ i, Subtype.val '' (e i ⁻¹' {n})
  refine ⟨L, fun n ↦ isClosed_and_discrete_iff.mpr fun x ↦ ?_, ?_⟩
  · obtain ⟨i, hxi⟩ := iUnion_eq_univ_iff.mp hcov x
    have hsub : (C i ∩ L n).Subsingleton := by
      have hpiece : C i ∩ L n ⊆ Subtype.val '' (e i ⁻¹' {n}) := by
        rintro y ⟨hy, hyL⟩
        obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hyL
        obtain rfl : i = j := by
          by_contra hij
          exact (disjoint_left.mp (hdisj hij) hy z.property)
        exact ⟨z, hz, rfl⟩
      have hi : (e i ⁻¹' {n}).Subsingleton := subsingleton_singleton.preimage (he i)
      exact fun _ hy _ hz ↦ hi.image Subtype.val (hpiece hy) (hpiece hz)
    rw [disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    by_cases hx : x ∈ L n
    · refine ⟨C i, (hC i).2.mem_nhds hxi, fun y hy hyL ↦ ?_⟩
      exact hy.2 (mem_singleton_iff.mpr (hsub ⟨hy.1, hyL⟩ ⟨hxi, hx⟩))
    · have hClosed : IsClosed (C i ∩ L n) := hsub.finite.isClosed
      refine ⟨C i \ (C i ∩ L n), ((hC i).2.sdiff hClosed).mem_nhds
        ⟨hxi, fun hx' ↦ hx hx'.2⟩, fun y hy hyL ↦ hy.1.2 ⟨hy.1.1, hyL⟩⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hxi⟩ := iUnion_eq_univ_iff.mp hcov x
    exact mem_iUnion_of_mem (e i ⟨x, hxi⟩) (mem_iUnion_of_mem i ⟨⟨x, hxi⟩, rfl, rfl⟩)

/-- Compact subsets of a locally compact paracompact Hausdorff domain are
all countable exactly when two-valued convex correspondences in separable
ℓ¹ with one common compact closure admit selections. -/
theorem countable_compact_iff_convexSelections_commonCompactClosure_lp
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [ParacompactSpace X] [T2Space X] :
    (∀ K : Set X, IsCompact K → K.Countable) ↔
      ∀ (K : Set (ℓ¹(ℕ, ℝ))) (F : X → Set (ℓ¹(ℕ, ℝ))),
        IsCompact K → K.Nonempty → LowerHemicontinuous F →
        (∀ x, Convex ℝ (F x) ∧ closure (F x) = K) →
        (∀ x y z, F x = F y ∨ F x = F z ∨ F y = F z) →
        ∃ f : C(X, ℓ¹(ℕ, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro h K F _ hK hF hclosure _
    obtain ⟨L, hL, hcover⟩ := exists_closedDiscrete_cover_of_countable_compact h
    exact exists_convex_selection_of_closedDiscrete_cover hL hcover hF
      (fun x ↦ closure_nonempty_iff.mp ((hclosure x).2.symm ▸ hK)) (fun x ↦ (hclosure x).1)
  · intro select K hK
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact countable_iff_isGDelta_countable_of_compactSpace.mpr fun S _ ↦ by
      have hG := (isGDelta_of_twoConvexValues_selection select (Subtype.val '' S)).preimage
        (continuous_subtype_val : Continuous (Subtype.val : K → X))
      rwa [preimage_image_eq _ Subtype.val_injective] at hG

/-- Even the fiber with a constant zero label and compact closure can
fail to admit a compatible complete metric. -/
theorem not_isCompletelyMetrizableSpace_tailConvexFiber_zero
    {a : ℓ¹(ℕ, ℝ)} (ha : ∀ n, a n ≠ 0) :
    ¬ IsCompletelyMetrizableSpace (tailConvexFiber a 0) := by
  intro h
  let Y := tailConvexFiber a 0
  let : IsCompletelyMetrizableSpace Y := h
  have hzero : (0 : ℓ¹(ℕ, ℝ)) ∈ Y := ⟨⟨0, fun n _ ↦ by simp⟩, fun n ↦ by simp⟩
  let : Nonempty Y := ⟨⟨0, hzero⟩⟩
  let L (n : ℕ) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
  let K (n : ℕ) : Set Y := {z | ∀ k ≥ n, z.val k = 0}
  have hKc (n : ℕ) : IsClosed (K n) := by
    rw [show K n = ⋂ k ≥ n, (fun z : Y ↦ z.val k) ⁻¹' {0} by ext z; simp [K]]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage ((L k).continuous.comp continuous_subtype_val)
  have hcov : ⋃ n, K n = univ := by
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨m, hm⟩ := z.property.1
    exact mem_iUnion_of_mem m (fun k hk ↦ by simpa using hm k hk)
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hKc hcov
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hsmall : ∀ᶠ k in atTop, ‖a k‖ < ε :=
    (lp.hasSum_norm_one a).summable.tendsto_atTop_zero (gt_mem_nhds hε)
  obtain ⟨m, hm⟩ := eventually_atTop.mp hsmall
  let k := max n m
  have hk : z.val k = 0 := (interior_subset hz : z ∈ K n) k (le_max_left _ _)
  let w := z.val + lp.single 1 k (a k)
  have hw_same (j : ℕ) (hj : j ≠ k) : w j = z.val j := by
    simp only [w, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_eq_of_ne hj, add_zero]
  have hw_k : w k = a k := by
    simp only [w, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_eq_same, hk, zero_add]
  have hw : w ∈ Y := by
    obtain ⟨j, hj⟩ := z.property.1
    refine ⟨⟨max j (k + 1), fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
    · have hik : i ≠ k := (lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_right _ _).trans hi)).ne'
      exact (hw_same i hik).trans (hj i ((le_max_left _ _).trans hi))
    · rcases eq_or_ne i k with rfl | hik
      · rw [hw_k]
      · exact (hw_same i hik).symm ▸ z.property.2 i
  have hdist : (⟨w, hw⟩ : Y) ∈ Metric.ball z ε := by
    change dist w z.val < ε
    rw [dist_eq_norm, show w - z.val = lp.single 1 k (a k) by
      exact add_sub_cancel_left _ _]
    rw [lp.norm_single zero_lt_one]
    exact hm k (le_max_right _ _)
  have hzero' := (hball hdist : (⟨w, hw⟩ : Y) ∈ K n) k (le_max_left _ _)
  exact ha k (hw_k.symm.trans hzero')

/-- A constant convex fiber dense in a compact convex subset of ℓ¹ can
obstruct extension of a prescribed selection to every neighborhood of the
closed prescribed subset. In particular, the compatibility requirement for
extension from arbitrary closed sets cannot be dropped. -/
theorem exists_tailConvexPrescription_no_neighborhood_extension
    {a : ℓ¹(ℕ, ℝ)} (ha : ∀ n, a n ≠ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ParacompactSpace X)
      (D : Set X) (_ : IsClosed D) (g : C(D, tailConvexFiber a 0)),
      ¬ ∃ (U : Set X) (_ : IsOpen U) (hDU : D ⊆ U) (f : C(U, tailConvexFiber a 0)),
        ∀ x : D, f ⟨x.1, hDU x.2⟩ = g x := by
  by_contra! h
  exact not_isCompletelyMetrizableSpace_tailConvexFiber_zero ha
    (isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension fun X _ _ _ D hD g ↦
      h X inferInstance inferInstance inferInstance D hD g)

/-- The normed subspace of ℓ¹ consisting of finitely supported sequences. -/
@[expose] def finitelySupportedL1 : Submodule ℝ (ℓ¹(ℕ, ℝ)) where
  carrier := {z | ∃ N : ℕ, ∀ n ≥ N, z n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun n hn ↦ by
      change x n + y n = 0
      rw [hM n ((le_max_left _ _).trans hn), hN n ((le_max_right _ _).trans hn), add_zero]⟩
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    change c * x n = 0
    rw [hN n hn, mul_zero]

/-- The finitely supported subspace is incomplete in the ℓ¹ norm. -/
theorem not_completeSpace_finitelySupportedL1 : ¬ CompleteSpace finitelySupportedL1 := by
  intro h
  have hclosed := (completeSpace_coe_iff_isComplete.mp h).isClosed
  have hdense : Dense (finitelySupportedL1 : Set (ℓ¹(ℕ, ℝ))) := dense_eventualAgreement 0
  obtain ⟨a, ha⟩ := exists_lp_one_all_coordinates_ne_zero
  have hm := hdense a
  rw [hclosed.closure_eq] at hm
  obtain ⟨N, hN⟩ := hm
  exact ha N (hN N le_rfl)

private noncomputable def coordinate (n : ℕ) : finitelySupportedL1 →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).comp finitelySupportedL1.subtypeL

private noncomputable def coordinateVector (n : ℕ) (a : ℝ) : finitelySupportedL1 := by
  classical
  refine ⟨lp.single 1 n a, ⟨n + 1, fun k hk ↦ ?_⟩⟩
  exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n a (by omega)

private theorem coordinate_coordinateVector (n : ℕ) (a : ℝ) :
    coordinate n (coordinateVector n a) = a := by
  classical
  exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n a

private theorem norm_coordinateVector (n : ℕ) (a : ℝ) :
    ‖coordinateVector n a‖ = ‖a‖ := by
  classical
  exact lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by norm_num) n a

private theorem coordinate_eventually_zero (z : finitelySupportedL1) :
    ∃ N : ℕ, ∀ n ≥ N, coordinate n z = 0 :=
  z.property

/-- The space of finitely supported ℓ¹ sequences admits no complete
metric inducing its topology. -/
theorem not_isCompletelyMetrizableSpace_finitelySupportedL1 :
    ¬ IsCompletelyMetrizableSpace finitelySupportedL1 := by
  intro h
  let : IsCompletelyMetrizableSpace finitelySupportedL1 := h
  let V (n : ℕ) : Submodule ℝ finitelySupportedL1 := ⨅ i : Set.Ici n, (coordinate i.val).ker
  have hV (n : ℕ) (x : finitelySupportedL1) :
      x ∈ V n ↔ ∀ i ≥ n, coordinate i x = 0 := by
    dsimp only [V]
    rw [Submodule.mem_iInf]
    exact ⟨fun hx i hi ↦ hx ⟨i, hi⟩, fun hx i ↦ hx i.val i.property⟩
  have hclosed (n : ℕ) : IsClosed (V n : Set finitelySupportedL1) := by
    rw [show (V n : Set finitelySupportedL1) =
        ⋂ i : Set.Ici n, (coordinate i.val) ⁻¹' {0} by ext x; simp [V]]
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (coordinate i.val).continuous
  have hcover : ⋃ n, (V n : Set finitelySupportedL1) = univ := by
    refine (eq_univ_iff_forall.mpr fun x ↦ ?_)
    obtain ⟨n, hn⟩ := coordinate_eventually_zero x
    exact mem_iUnion.mpr ⟨n, (hV n x).mpr hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have htop := (V n).eq_top_of_nonempty_interior' hn
  have hv : coordinateVector n 1 ∈ V n := htop ▸ Submodule.mem_top
  simpa only [coordinate_coordinateVector, one_ne_zero] using
    (hV n (coordinateVector n 1)).mp hv n le_rfl

/-- Completeness in the Banach-valued extension theorem cannot be dropped.
There is a paracompact Hausdorff space with a closed subset on which a
prescription into finitely supported ℓ¹ sequences has no extension to any
open neighborhood. -/
theorem exists_prescription_finitelySupportedL1_no_neighborhood_extension :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ParacompactSpace X)
      (A : Set X) (_ : IsClosed A) (g : C(A, finitelySupportedL1)),
      ¬ ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (f : C(U, finitelySupportedL1)),
        ∀ a : A, f ⟨a.val, hAU a.property⟩ = g a := by
  by_contra! h
  exact not_isCompletelyMetrizableSpace_finitelySupportedL1
    (isCompletelyMetrizableSpace_of_paracompact_neighborhood_extension fun X _ _ _ A hA g ↦
      h X inferInstance inferInstance inferInstance A hA g)

/-- Example 1.3* turns the obstruction to extension into a lower
hemicontinuous correspondence on a paracompact Hausdorff space with no
selection on any neighborhood of the prescribed closed subset. Every
fiber is a singleton or the entire incomplete normed space. -/
theorem exists_singletonOrUniv_finitelySupportedL1_no_neighborhood_selection :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ParacompactSpace X)
      (A : Set X) (_ : IsClosed A) (F : X → Set finitelySupportedL1),
      LowerHemicontinuous F ∧ (∀ x, (∃ y, F x = {y}) ∨ F x = univ) ∧
      ∀ U : Set X, IsOpen U → A ⊆ U → ¬ ∃ f : C(U, finitelySupportedL1),
        ∀ x : U, f x ∈ F x.val := by
  obtain ⟨X, hX, hHaus, hpara, A, hA, g, hno⟩ :=
    exists_prescription_finitelySupportedL1_no_neighborhood_extension
  let F := prescribeOn (fun _ : X ↦ (univ : Set finitelySupportedL1)) A g
  refine ⟨X, hX, hHaus, hpara, A, hA, F,
    lowerHemicontinuous_prescribeOn LowerHemicontinuous.const hA g.continuous (fun _ ↦ mem_univ _),
    ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · exact .inl ⟨g ⟨x, hx⟩, prescribeOn_of_mem hx⟩
    · exact .inr (prescribeOn_of_notMem hx)
  · rintro U hU hAU ⟨f, hf⟩
    apply hno
    refine ⟨U, hU, hAU, f, fun a ↦ ?_⟩
    simpa only [F, prescribeOn_of_mem a.property, mem_singleton_iff] using
      hf ⟨a.val, hAU a.property⟩

private noncomputable def decay (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem decay_pos (n : ℕ) : 0 < decay n :=
  pow_pos (by norm_num) _

private noncomputable def prescribedCoordinates {X : Type*} (d : ℕ → X) (x : X) :
    Set finitelySupportedL1 :=
  ⋂ n, ⋂ _ : d n = x, coordinate n ⁻¹' {decay n}

private theorem mem_prescribedCoordinates {X : Type*} {d : ℕ → X} {x : X}
    {z : finitelySupportedL1} :
    z ∈ prescribedCoordinates d x ↔ ∀ n, d n = x → coordinate n z = decay n := by
  simp only [prescribedCoordinates, mem_iInter, mem_preimage, mem_singleton_iff]

private theorem prescribedCoordinates_nonempty {X : Type*} {d : ℕ → X}
    (hd : Function.Injective d) (x : X) : (prescribedCoordinates d x).Nonempty := by
  by_cases hx : ∃ n, d n = x
  · obtain ⟨n, hn⟩ := hx
    refine ⟨coordinateVector n (decay n), mem_prescribedCoordinates.mpr fun k hk ↦ ?_⟩
    rw [hd (hk.trans hn.symm), coordinate_coordinateVector]
  · exact ⟨0, mem_prescribedCoordinates.mpr fun n hn ↦ (hx ⟨n, hn⟩).elim⟩

private theorem prescribedCoordinates_lowerHemicontinuous {X : Type*}
    [TopologicalSpace X] [T1Space X] {d : ℕ → X} (hd : Function.Injective d) :
    LowerHemicontinuous (prescribedCoordinates d) := by
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨z, hz, hzU⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hzU
  obtain ⟨M, hM⟩ := coordinate_eventually_zero z
  have hlim : Tendsto decay atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_lt_const hr)
  let N := max M K
  have hsmall (n : Fin N) : ∀ᶠ y in 𝓝 x, d n = y → d n = x := by
    by_cases h : d n = x
    · exact .of_forall fun _ _ ↦ h
    · filter_upwards [compl_singleton_mem_nhds (Ne.symm h)] with y hy heq
      exact (hy heq.symm).elim
  filter_upwards [Filter.eventually_all.mpr hsmall] with y hy
  by_cases hy' : ∃ n, d n = y
  · obtain ⟨n, hn⟩ := hy'
    by_cases hlt : n < N
    · refine ⟨z, mem_prescribedCoordinates.mpr fun k hk ↦ ?_, hzU⟩
      rw [hd (hk.trans hn.symm)]
      exact mem_prescribedCoordinates.mp hz _ (hy ⟨n, hlt⟩ hn)
    · have hN : N ≤ n := le_of_not_gt hlt
      let w := coordinateVector n (decay n)
      refine ⟨z + w, mem_prescribedCoordinates.mpr fun k hk ↦ ?_, hrU ?_⟩
      · rw [hd (hk.trans hn.symm), map_add, hM _ ((le_max_left _ _).trans hN),
          zero_add, coordinate_coordinateVector]
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_coordinateVector,
          Real.norm_of_nonneg (decay_pos n).le]
        exact hK n ((le_max_right _ _).trans hN)
  · exact ⟨z, mem_prescribedCoordinates.mpr fun n hn ↦ (hy' ⟨n, hn⟩).elim, hzU⟩

private theorem no_selection_prescribedCoordinates {X : Type*} [TopologicalSpace X]
    [BaireSpace X] [T1Space X] [Nonempty X] [∀ x : X, NeBot (𝓝[≠] x)]
    {d : ℕ → X} (hd : DenseRange d) :
    ¬ ∃ f : C(X, finitelySupportedL1), ∀ x, f x ∈ prescribedCoordinates d x := by
  rintro ⟨f, hf⟩
  let K (N : ℕ) := ⋂ n ≥ N, {x : X | coordinate n (f x) = 0}
  have hKc (N : ℕ) : IsClosed (K N) :=
    isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((coordinate n).continuous.comp f.continuous) continuous_const
  have hKm (N : ℕ) : IsMeagre (K N) := by
    have htail : Dense (d '' Ici N) := by
      refine (hd.sdiff_finite ((finite_lt_nat N).image d)).mono ?_
      rintro x ⟨⟨n, rfl⟩, hn⟩
      refine ⟨n, mem_Ici.mpr (le_of_not_gt fun h ↦ hn ?_), rfl⟩
      exact ⟨n, h, rfl⟩
    have hdisj : d '' Ici N ⊆ (K N)ᶜ := by
      rintro _ ⟨n, hn, rfl⟩ hmem
      have hzero : coordinate n (f (d n)) = 0 := mem_iInter₂.mp hmem n hn
      exact (decay_pos n).ne' ((mem_prescribedCoordinates.mp (hf (d n)) n rfl).symm.trans hzero)
    exact ((isClosed_isNowhereDense_iff_compl.mpr
      ⟨(hKc N).isOpen_compl, htail.mono hdisj⟩).2).isMeagre
  have hcover : univ ⊆ ⋃ N, K N := by
    intro x _
    obtain ⟨N, hN⟩ := coordinate_eventually_zero (f x)
    exact mem_iUnion_of_mem N (mem_iInter₂.mpr hN)
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty ((isMeagre_iUnion hKm).mono hcover)

/-- A compact interval and a normed target with nonempty closed convex fibers
do not suffice for Theorem 3.2″ without completeness of the target. -/
theorem exists_closedConvex_no_selection_incomplete_unitInterval :
    ∃ F : unitInterval → Set finitelySupportedL1, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x)) ∧
      ¬ ∃ f : C(unitInterval, finitelySupportedL1), ∀ x, f x ∈ F x := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq unitInterval
  let : Infinite unitInterval := infinite_coe_iff.mpr (Icc_infinite zero_lt_one)
  let : Countable (range a) := (countable_range a).to_subtype
  let : Infinite (range a) := infinite_coe_iff.mpr ha.infinite
  obtain ⟨e⟩ : Nonempty (ℕ ≃ range a) := nonempty_equiv_of_countable
  let d (n : ℕ) := (e n).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have hdd : DenseRange d := by
    refine ha.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨e.symm ⟨a n, mem_range_self n⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨a n, mem_range_self n⟩)⟩
  refine ⟨prescribedCoordinates d, prescribedCoordinates_lowerHemicontinuous hd,
    fun x ↦ ⟨prescribedCoordinates_nonempty hd x, ?_, ?_⟩,
    no_selection_prescribedCoordinates hdd⟩
  · exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (coordinate n).continuous
  · exact convex_iInter fun n ↦ convex_iInter fun _ ↦
      (convex_singleton (decay n)).linear_preimage (coordinate n).toLinearMap

/-- Replacing complete fibers by relatively closed fibers can destroy
surjectivity of the map on compact-open function spaces. Here the underlying
map is an open quotient with closed convex fibers in an incomplete normed
space. Its induced map from continuous paths in the total
space misses the identity of the base interval. -/
theorem exists_openQuotient_closedConvexFiber_not_surjective_postcomp :
    ∃ (S : Set (ℝ × finitelySupportedL1)) (p : C(S, unitInterval)), IsOpenQuotientMap p ∧
      (∀ z : unitInterval, IsClosed (Subtype.val '' (p ⁻¹' ({z} : Set unitInterval)))) ∧
      (∀ z : unitInterval, Convex ℝ (Subtype.val '' (p ⁻¹' ({z} : Set unitInterval)))) ∧
      ContinuousMap.id unitInterval ∉ range (p.comp : C(unitInterval, S) → C(unitInterval, unitInterval)) := by
  obtain ⟨F, hF, hval, hno⟩ := exists_closedConvex_no_selection_incomplete_unitInterval
  let S : Set (ℝ × finitelySupportedL1) := {q | ∃ t : unitInterval, q.1 = t.val ∧ q.2 ∈ F t}
  have hS (s : S) : s.val.1 ∈ (unitInterval : Set ℝ) := by
    obtain ⟨t, ht, _⟩ := s.property
    rw [ht]
    exact t.property
  let p : C(S, unitInterval) := ⟨fun s ↦ ⟨s.val.1, hS s⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hpF (s : S) : s.val.2 ∈ F (p s) := by
    obtain ⟨t, ht, htF⟩ := s.property
    exact (Subtype.ext ht : p s = t).symm ▸ htF
  let e : S ≃ₜ selectionGraph F :=
    { toFun s := ⟨(p s, s.val.2), hpF s⟩
      invFun q := ⟨(q.val.1.val, q.val.2), q.val.1, rfl, q.property⟩
      left_inv s := Subtype.ext rfl
      right_inv q := Subtype.ext rfl
      continuous_toFun := (p.continuous.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).comp
        continuous_subtype_val).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  have hop : IsOpenMap p := (lowerHemicontinuous_iff_isOpenMap_selectionGraph_fst.mp hF).comp e.isOpenMap
  have hsurj : Function.Surjective p := by
    intro t
    obtain ⟨y, hy⟩ := (hval t).1
    exact ⟨⟨(t.val, y), t, rfl, hy⟩, Subtype.ext rfl⟩
  have hFiber (t : unitInterval) :
      Subtype.val '' (p ⁻¹' ({t} : Set unitInterval)) = {t.val} ×ˢ F t := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      change p s = t at hs
      exact ⟨congrArg Subtype.val hs, hs ▸ hpF s⟩
    · rintro ⟨hz, hzF⟩
      exact ⟨⟨z, t, hz, hzF⟩, Subtype.ext hz, rfl⟩
  refine ⟨S, p, ⟨hsurj, p.continuous, hop⟩, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [hFiber]
    exact isClosed_singleton.prod (hval t).2.1
  · rw [hFiber]
    exact (convex_singleton _).prod (hval t).2.2
  · rintro ⟨f, hf⟩
    let g : C(unitInterval, finitelySupportedL1) := ⟨fun t ↦ (f t).val.2,
      (continuous_snd.comp continuous_subtype_val).comp f.continuous⟩
    apply hno ⟨g, fun t ↦ ?_⟩
    have ht : p (f t) = t := DFunLike.congr_fun hf t
    have hg : g t ∈ F (p (f t)) := hpF (f t)
    rwa [ht] at hg

/-- In the plane with the maximum norm, compact convex sets can vary
continuously in Hausdorff distance and all have distance one from the origin,
while admitting no continuous choice of a nearest point to the origin. -/
theorem exists_hausdorffCompactConvex_no_nearest_selection :
    ∃ F : C(ℝ, NonemptyCompacts (ℝ × ℝ)),
      LipschitzWith 2 F ∧
      (∀ x, Convex ℝ (F x : Set (ℝ × ℝ)) ∧ Metric.infDist 0 (F x : Set (ℝ × ℝ)) = 1) ∧
      ¬ ∃ f : C(ℝ, ℝ × ℝ), ∀ x, f x ∈ F x ∧ dist (f x) 0 ≤ 1 := by
  let q (x u : ℝ) : ℝ × ℝ := (u, 1 + |x| + x * u)
  let I := Icc (-1 : ℝ) 1
  have hI : I.Nonempty := ⟨0, by norm_num [I]⟩
  let F (x : ℝ) : NonemptyCompacts (ℝ × ℝ) :=
    ⟨⟨q x '' I, isCompact_Icc.image (continuous_id.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))⟩, hI.image (q x)⟩
  have hmem (x : ℝ) (p : ℝ × ℝ) : p ∈ F x ↔ p.1 ∈ I ∧ p.2 = 1 + |x| + x * p.1 := by
    change p ∈ q x '' I ↔ _
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, rfl⟩
    · intro hp
      exact ⟨p.1, hp.1, Prod.ext rfl hp.2.symm⟩
  have hdist (x y : ℝ) {u : ℝ} (hu : u ∈ I) :
      dist (q x u) (q y u) ≤ 2 * dist x y := by
    have habs : |u| ≤ 1 := abs_le.mpr hu
    have hdiff : |x| - |y| + (x - y) * u = (q x u).2 - (q y u).2 := by
      dsimp [q]
      ring
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← hdiff]
    simp only [q, sub_self, abs_zero, max_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ abs (|x| - |y|) + |(x - y) * u| := abs_add_le ..
      _ ≤ |x - y| + |x - y| := by
        rw [abs_mul]
        exact add_le_add (abs_abs_sub_abs_le_abs_sub _ _)
          (mul_le_of_le_one_right (abs_nonneg _) habs)
      _ = _ := (two_mul _).symm
  have hLip : LipschitzWith 2 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NonemptyCompacts.dist_eq]
    apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
    · rintro p ⟨u, hu, rfl⟩
      exact ⟨q y u, ⟨u, hu, rfl⟩, by simpa using hdist x y hu⟩
    · rintro p ⟨u, hu, rfl⟩
      exact ⟨q x u, ⟨u, hu, rfl⟩, by simpa [dist_comm y x] using hdist y x hu⟩
  have hconv (x : ℝ) : Convex ℝ (F x : Set (ℝ × ℝ)) := by
    intro u hu v hv a b ha hb hab
    rcases (hmem x u).mp hu with ⟨huI, huEq⟩
    rcases (hmem x v).mp hv with ⟨hvI, hvEq⟩
    apply (hmem x _).mpr
    refine ⟨convex_Icc _ _ huI hvI ha hb hab, ?_⟩
    change a * u.2 + b * v.2 = 1 + |x| + x * (a * u.1 + b * v.1)
    rw [huEq, hvEq]
    linear_combination (1 + |x|) * hab
  have hunit (x : ℝ) : ∃ p ∈ F x, dist p 0 ≤ 1 := by
    by_cases hx : 0 ≤ x
    · refine ⟨(-1, 1), (hmem x _).mpr ⟨by norm_num [I], ?_⟩, ?_⟩
      · simp [abs_of_nonneg hx]
      · norm_num [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    · refine ⟨(1, 1), (hmem x _).mpr ⟨by norm_num [I], ?_⟩, ?_⟩
      · simp [abs_of_neg (lt_of_not_ge hx)]
      · norm_num [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  have hdistF (x : ℝ) : Metric.infDist 0 (F x : Set (ℝ × ℝ)) = 1 := by
    obtain ⟨p, hp, hpdist⟩ := hunit x
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hp).trans (by rwa [dist_comm])) ?_
    apply (Metric.le_infDist (F x).nonempty).mpr
    intro v hv
    rcases (hmem x v).mp hv with ⟨hvI, hvEq⟩
    have habs : |v.1| ≤ 1 := abs_le.mpr hvI
    have hvprod : -(x * v.1) ≤ |x| := calc
      _ ≤ |x * v.1| := neg_le_abs _
      _ ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) habs
    rw [dist_comm, dist_zero_right]
    have hvge : 1 ≤ v.2 := by linarith
    exact hvge.trans ((le_abs_self _).trans (norm_snd_le v))
  refine ⟨⟨F, hLip.continuous⟩, hLip, fun x ↦ ⟨hconv x, hdistF x⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hcoord (x : ℝ) : (f x).1 ∈ I ∧ (f x).2 ≤ 1 := by
    have hb : ‖f x‖ ≤ 1 := by simpa only [dist_zero_right] using (hf x).2
    exact ⟨((hmem x (f x)).mp (hf x).1).1,
      (le_abs_self _).trans ((norm_snd_le (f x)).trans hb)⟩
  have hpos (x : ℝ) (hx : 0 < x) : (f x).1 = -1 := by
    have heq := ((hmem x (f x)).mp (hf x).1).2
    rw [abs_of_pos hx] at heq
    have hprod : x * ((f x).1 + 1) ≤ 0 := by linarith [(hcoord x).2]
    exact le_antisymm (by linarith [nonpos_of_mul_nonpos_right hprod hx]) (hcoord x).1.1
  have hneg (x : ℝ) (hx : x < 0) : (f x).1 = 1 := by
    have heq := ((hmem x (f x)).mp (hf x).1).2
    rw [abs_of_neg hx] at heq
    have hprod : (-x) * (1 - (f x).1) ≤ 0 := by linarith [(hcoord x).2]
    exact le_antisymm (hcoord x).1.2
      (by linarith [nonpos_of_mul_nonpos_right hprod (neg_pos.mpr hx)])
  have hcont : Continuous (fun x : ℝ ↦ (f x).1) := continuous_fst.comp f.continuous
  have hright : (f 0).1 = -1 :=
    closure_minimal (fun x hx ↦ hpos x hx) (isClosed_singleton.preimage hcont)
      (by rw [closure_Ioi]; exact le_rfl)
  have hleft : (f 0).1 = 1 :=
    closure_minimal (fun x hx ↦ hneg x hx) (isClosed_singleton.preimage hcont)
      (by rw [closure_Iio]; exact le_rfl)
  linarith

/-- Closed-ball feasibility alone does not ensure a selection within the ball. -/
theorem exists_closedConvex_meets_closedUnitBall_no_bounded_selection :
    ∃ F : ℝ → Set (ℝ × ℝ), LowerHemicontinuous F ∧
      (∀ x, IsClosed (F x) ∧ Convex ℝ (F x) ∧
        (F x ∩ Metric.closedBall 0 1).Nonempty) ∧
      ¬ ∃ f : C(ℝ, ℝ × ℝ), ∀ x, f x ∈ F x ∩ Metric.closedBall 0 1 := by
  obtain ⟨F, _, hF, hno⟩ := exists_hausdorffCompactConvex_no_nearest_selection
  refine ⟨fun x ↦ (F x : Set (ℝ × ℝ)),
    lowerHemicontinuous_coe_closeds.comp
      (NonemptyCompacts.isometry_toCloseds.continuous.comp F.continuous),
    fun x ↦ ⟨(F x).isCompact.isClosed, (hF x).1, ?_⟩, hno⟩
  obtain ⟨p, hp, hdist⟩ := (F x).isCompact.exists_infDist_eq_dist (F x).nonempty (0 : ℝ × ℝ)
  exact ⟨p, hp, Metric.mem_closedBall.mpr (by rw [dist_comm, ← hdist, (hF x).2])⟩

end UWCommons.MichaelSelections
