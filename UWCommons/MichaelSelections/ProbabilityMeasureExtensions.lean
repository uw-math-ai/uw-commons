module

public import UWCommons.MichaelSelections.CompactMetrizableSelections
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import PaperLib.MeasureTheory.Function.LusinDugundji

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import PaperLib.Topology.FixedPoint.WuFixedPoint
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Probability measures and linear extensions of continuous functions

An application of the normal-space compact-convex selection theorem and
footnote 3 in Ernest Michael, *Continuous Selections. I*, Annals of
Mathematics **63** (1956), 361–382, <https://doi.org/10.2307/1969615>.

Let $A$ be closed in a normal space $X$, and let $Y$ be a nonempty compact
metrizable space. Every weakly continuous family of Borel probability
measures on $Y$ parametrized by $A$ extends to such a family on $X$.
In particular, if $A$ itself is nonempty compact metrizable, extend
the family of Dirac measures on $A$. Integration against the extended
family gives a linear isometry from continuous Banach-valued functions on $A$
to bounded continuous functions on $X$, right inverse to restriction.
Each extended function takes values in the closed convex hull of the original
range. For real functions this preserves positivity and constants.

Proposition 2.6 and the normal-space compact-convex selection theorem
also apply to a lower semicontinuous correspondence from a normal space
to a compact metric space with nonempty closed values. It admits a
weakly continuous probability measure concentrated on each fiber, even
when the fibers themselves are nonconvex. Any continuous family of such
probability measures on a closed subset extends. The compact convex
fiber in the space of evaluations is the closed convex hull of the
Dirac measures in the original fiber.

Perfect normality permits a single probability family whose support at
each point is the entire fiber. Conversely, the full-support property
for correspondences into the unit interval implies perfect normality.
Testing singleton and two-point fibers gives a continuous mean which
vanishes exactly on any given closed subset.
-/

public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction

namespace UWCommons.MichaelSelections

section Probability

variable {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y]
  [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Weakly continuous families of probability measures on a compact metrizable
space extend from closed subsets of normal spaces. -/
theorem exists_probabilityMeasure_extension {A : Set X} (hA : IsClosed A)
    (g : C(A, ProbabilityMeasure Y)) :
    ∃ f : C(X, ProbabilityMeasure Y), f.restrict A = g := by
  let e := isEmbedding_probabilityMeasureWeakEmbedding (Y := Y)
  let K := range (probabilityMeasureWeakEmbedding (Y := Y))
  have hK : IsCompact K := isCompact_range e.continuous
  have hconv : Convex ℝ K := convex_range_probabilityMeasureWeakEmbedding
  have hne : K.Nonempty := ⟨_, mem_range_self (diracProba (Classical.arbitrary Y))⟩
  let : MetrizableSpace K := e.toHomeomorph.symm.isEmbedding.metrizableSpace
  let ge : C(A, (Y →ᵇ ℝ) → ℝ) :=
    ⟨probabilityMeasureWeakEmbedding ∘ g, e.continuous.comp g.continuous⟩
  obtain ⟨s, hs, hsg⟩ := exists_selection_extend_of_isCompact_metrizable
    hK (F := fun _ ↦ K) LowerHemicontinuous.const (fun _ ↦ hne)
    (fun _ ↦ hK.isClosed) (fun _ ↦ hconv) (fun _ ↦ Subset.rfl) hA (g := ge)
    (fun x ↦ mem_range_self (g x))
  let sK : C(X, K) := ⟨fun x ↦ ⟨s x, hs x⟩, s.continuous.subtype_mk _⟩
  let f : C(X, ProbabilityMeasure Y) :=
    ⟨e.toHomeomorph.symm ∘ sK, e.toHomeomorph.symm.continuous.comp sK.continuous⟩
  refine ⟨f, ContinuousMap.ext fun x ↦ ?_⟩
  have hx : sK x = e.toHomeomorph (g x) :=
    Subtype.ext (DFunLike.congr_fun hsg x)
  change e.toHomeomorph.symm (sK x) = g x
  rw [hx, Homeomorph.symm_apply_apply]

end Probability

section Concentration

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- On a nonempty closed subset of a compact metric space, probability
measures are exactly the closed convex hull of Dirac measures when
represented by their evaluations on bounded continuous functions. -/
theorem probabilityMeasureWeakEmbedding_mem_closedConvexHull_dirac_iff
    {S : Set Y} (hS : IsClosed S) (hne : S.Nonempty) (μ : ProbabilityMeasure Y) :
    probabilityMeasureWeakEmbedding μ ∈
      closure (convexHull ℝ ((probabilityMeasureWeakEmbedding ∘ diracProba) '' S)) ↔
      ∀ᵐ y ∂(μ : Measure Y), y ∈ S := by
  let D := (probabilityMeasureWeakEmbedding (Y := Y) ∘ diracProba) '' S
  have := μ.prop
  constructor
  · intro h
    let d : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun y ↦ Metric.infDist y S, Metric.continuous_infDist_pt S⟩
    have hd (y : Y) : d y = Metric.infDist y S := rfl
    have hD : D ⊆ {v : (Y →ᵇ ℝ) → ℝ | v d = 0} := by
      rintro _ ⟨y, hy, rfl⟩
      change probabilityMeasureWeakEmbedding (diracProba y) d = 0
      rw [probabilityMeasureWeakEmbedding_apply, show (diracProba y : Measure Y) = Measure.dirac y from rfl,
        integral_dirac d y, hd, Metric.infDist_zero_of_mem hy]
    have hzero (v : (Y →ᵇ ℝ) → ℝ) : v ∈ closure (convexHull ℝ D) → v d = 0 := by
      apply closure_minimal _ (isClosed_eq (continuous_apply d) continuous_const)
      exact convexHull_min hD (convex_hyperplane (LinearMap.proj d).isLinear 0)
    have hint : Integrable d (μ : Measure Y) :=
      d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d)
    have hAE := (integral_eq_zero_iff_of_nonneg
      (fun y ↦ show 0 ≤ d y by rw [hd]; exact Metric.infDist_nonneg) hint).mp
      (by simpa only [probabilityMeasureWeakEmbedding_apply] using hzero _ h)
    filter_upwards [hAE] with y hy
    exact (IsClosed.mem_iff_infDist_zero hS hne).mpr (hd y ▸ hy)
  · intro hμ
    apply mem_closure_iff_nhds.mpr
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, W, hW, hWU⟩ := hU
    let πI : ((Y →ᵇ ℝ) → ℝ) →ₗ[ℝ] (I → ℝ) :=
      LinearMap.pi fun i ↦ LinearMap.proj i.val
    let v (y : Y) (i : I) : ℝ := i.val y
    have hv : Continuous v := continuous_pi fun i ↦ i.val.continuous
    have hcomp : IsCompact (v '' S) := (hS.isCompact).image hv
    have hvint : Integrable v (μ : Measure Y) :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
    have hproj : πI (probabilityMeasureWeakEmbedding μ) = ∫ y, v y ∂(μ : Measure Y) := by
      funext i
      change probabilityMeasureWeakEmbedding μ i.val = (∫ y, v y ∂(μ : Measure Y)) i
      rw [probabilityMeasureWeakEmbedding_apply]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).integral_comp_comm hvint
    have himage : πI '' D = v '' S := by
      rw [image_image]
      apply image_congr
      intro y _
      funext i
      change probabilityMeasureWeakEmbedding (diracProba y) i.val = i.val y
      rw [probabilityMeasureWeakEmbedding_apply]
      exact integral_dirac i.val y
    have hmem : πI (probabilityMeasureWeakEmbedding μ) ∈ πI '' convexHull ℝ D := by
      rw [πI.image_convexHull D, himage, hproj]
      exact (convex_convexHull ℝ _).integral_mem (hcomp.convexHull.isClosed)
        (hμ.mono fun y hy ↦ subset_convexHull ℝ _ (mem_image_of_mem v hy)) hvint
    obtain ⟨w, hw, hweq⟩ := hmem
    refine ⟨w, hWU (fun i hi ↦ ?_), hw⟩
    have heq : w i = probabilityMeasureWeakEmbedding μ i := congrFun hweq ⟨i, hi⟩
    exact heq.symm ▸ mem_of_mem_nhds (hW i)

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- A lower hemicontinuous correspondence with nonempty closed values
in a compact metric space admits a continuous probability measure
concentrated on each fiber, with prescription on a closed subset. -/
theorem exists_probabilityMeasure_concentrated_extend {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) {A : Set X} (hA : IsClosed A)
    {g : C(A, ProbabilityMeasure Y)} (hg : ∀ a : A, ∀ᵐ y ∂(g a : Measure Y), y ∈ F a.val) :
    ∃ f : C(X, ProbabilityMeasure Y),
      (∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ F x) ∧ f.restrict A = g := by
  let e := isEmbedding_probabilityMeasureWeakEmbedding (Y := Y)
  let K := range (probabilityMeasureWeakEmbedding (Y := Y))
  have hK : IsCompact K := isCompact_range e.continuous
  let : MetrizableSpace K := e.toHomeomorph.symm.isEmbedding.metrizableSpace
  let d := probabilityMeasureWeakEmbedding (Y := Y) ∘ diracProba
  have hd : Continuous d := e.continuous.comp continuous_diracProba
  let D (x : X) := d '' F x
  have hD : LowerHemicontinuous D := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    convert lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ (hU.preimage hd) using 1
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hdy⟩
      exact ⟨y, hy, hdy⟩
    · rintro ⟨y, hy, hdy⟩
      exact ⟨d y, mem_image_of_mem d hy, hdy⟩
  let H (x : X) := closure (convexHull ℝ (D x))
  have hHK (x : X) : H x ⊆ K := closure_minimal
    (convexHull_min (by rintro _ ⟨y, _, rfl⟩; exact mem_range_self (diracProba y))
      convex_range_probabilityMeasureWeakEmbedding) hK.isClosed
  let ge : C(A, (Y →ᵇ ℝ) → ℝ) :=
    ⟨probabilityMeasureWeakEmbedding ∘ g, e.continuous.comp g.continuous⟩
  obtain ⟨s, hs, hsg⟩ := exists_selection_extend_of_isCompact_metrizable hK hD.convexHull.closure
    (fun x ↦ ((hne x).image d).convexHull.mono subset_closure) (fun _ ↦ isClosed_closure)
    (fun _ ↦ (convex_convexHull ℝ _).closure) hHK hA (g := ge) (fun a ↦
      (probabilityMeasureWeakEmbedding_mem_closedConvexHull_dirac_iff
        (hclosed a.val) (hne a.val) (g a)).mpr (hg a))
  let sK : C(X, K) := ⟨fun x ↦ ⟨s x, hHK x (hs x)⟩, s.continuous.subtype_mk _⟩
  let f : C(X, ProbabilityMeasure Y) :=
    ⟨e.toHomeomorph.symm ∘ sK, e.toHomeomorph.symm.continuous.comp sK.continuous⟩
  have hf (x : X) : e.toHomeomorph (f x) = sK x := e.toHomeomorph.apply_symm_apply _
  refine ⟨f, fun x ↦ (probabilityMeasureWeakEmbedding_mem_closedConvexHull_dirac_iff
    (hclosed x) (hne x) (f x)).mp ?_, ContinuousMap.ext fun a ↦ ?_⟩
  · rw [show probabilityMeasureWeakEmbedding (f x) = s x from congrArg Subtype.val (hf x)]
    exact hs x
  · apply e.toHomeomorph.injective
    exact (hf a.val).trans (Subtype.ext (DFunLike.congr_fun hsg a))

/-- A continuous family of probability measures concentrated on the
fibers exists without a prescription. -/
theorem exists_probabilityMeasure_concentrated {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsClosed (F x)) :
    ∃ f : C(X, ProbabilityMeasure Y), ∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ F x := by
  let g : C((∅ : Set X), ProbabilityMeasure Y) :=
    ⟨fun x ↦ x.property.elim, continuous_of_discreteTopology⟩
  obtain ⟨f, hf, _⟩ := exists_probabilityMeasure_concentrated_extend
    hF hne hc isClosed_empty (g := g) (fun x ↦ x.property.elim)
  exact ⟨f, hf⟩

end Concentration

section Mixture

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

open scoped ENNReal

/-- The geometric mixture of countably many weakly continuous probability
families is continuous and charges every measurable set charged by any of
the individual measures. It stays concentrated on a measurable set when
all the constituent measures are concentrated there. -/
theorem exists_continuous_probability_mixture (P : ℕ → C(X, ProbabilityMeasure Y)) :
    ∃ p : C(X, ProbabilityMeasure Y),
      (∀ x n S, 0 < (P n x : Measure Y) S → 0 < (p x : Measure Y) S) ∧
      ∀ x S, MeasurableSet S → (∀ n, ∀ᵐ y ∂(P n x : Measure Y), y ∈ S) →
        ∀ᵐ y ∂(p x : Measure Y), y ∈ S := by
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hws : Summable w := summable_geometric_two' 1
  let M (x : X) (n : ℕ) : Measure Y := ENNReal.ofReal (w n) • (P n x : Measure Y)
  have hprob (x : X) : IsProbabilityMeasure (Measure.sum (M x)) := by
    constructor
    have hu (n : ℕ) : (M x n) univ = ENNReal.ofReal (w n) := by
      have := (P n x).prop
      simp [M]
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_congr hu,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hw n).le) hws]
    rw [show (∑' n, w n) = 1 from tsum_geometric_two' 1, ENNReal.ofReal_one]
  let p (x : X) : ProbabilityMeasure Y := ⟨Measure.sum (M x), hprob x⟩
  have hcont : Continuous p := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro g
    have heq (x : X) :
        (∫ y, g y ∂(p x : Measure Y)) = ∑' n, w n * ∫ y, g y ∂(P n x : Measure Y) := by
      change (∫ y, g y ∂Measure.sum (M x)) = _
      have := hprob x
      rw [integral_sum_measure (g.integrable (Measure.sum (M x)))]
      apply tsum_congr
      intro n
      simp [M, integral_smul_measure, ENNReal.toReal_ofReal (hw n).le]
    simp only [heq]
    refine continuous_tsum (u := fun n ↦ w n * ‖g‖) (fun n ↦ ?_) (hws.mul_right ‖g‖) (fun n x ↦ ?_)
    · exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
        (P n).continuous).const_mul _
    · have := (P n x).prop
      rw [norm_mul, Real.norm_of_nonneg (hw n).le]
      apply mul_le_mul_of_nonneg_left _ (hw n).le
      simpa using norm_integral_le_of_norm_le_const (μ := (P n x : Measure Y)) (f := g)
        (ae_of_all _ g.norm_coe_le_norm)
  refine ⟨⟨p, hcont⟩, ?_, ?_⟩
  · intro x n S hpos
    have hm : 0 < (M x n) S := by
      simpa only [M, smul_apply, smul_eq_mul] using
        (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (hw n)).ne' hpos.ne'))
    exact hm.trans_le (Measure.le_sum (M x) n S)
  · intro x S hS h
    rw [ae_iff]
    change Measure.sum (M x) Sᶜ = 0
    rw [Measure.sum_apply _ hS.compl]
    simp [M, show ∀ n, (P n x : Measure Y) Sᶜ = 0 from fun n ↦ ae_iff.mp (h n)]

end Mixture

section FullSupport

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

open scoped ENNReal

/-- On a perfectly normal space, the existence of continuous probabilities
concentrated on closed lower hemicontinuous fibers implies the existence
of continuous probabilities whose supports equal those fibers. -/
theorem exists_probabilityMeasure_support_eq_of_concentration [PerfectlyNormalSpace X]
    (select : ∀ G : X → Set Y, LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, IsClosed (G x)) →
      ∃ f : C(X, ProbabilityMeasure Y), ∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ G x)
    {F : X → Set Y}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsClosed (F x)) :
    ∃ p : C(X, ProbabilityMeasure Y), ∀ x, (p x : Measure Y).support = F x := by
  classical
  let B := ↥(countableBasis Y)
  let D (b : B) (x : X) := closure (F x ∩ b.val)
  let U (b : B) := {x | (F x ∩ b.val).Nonempty}
  have hBo (b : B) : IsOpen b.val := isOpen_of_mem_countableBasis b.property
  have hU (b : B) : IsOpen (U b) :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ (hBo b)
  choose A hAc hAU using fun b ↦ exists_closed_nat_cover_of_isOpen (hU b)
  have hselect (b : B) (n : ℕ) : ∃ f : C(X, ProbabilityMeasure Y),
      (∀ x, ∀ᵐ y ∂(f x : Measure Y), y ∈ F x) ∧
      ∀ x ∈ A b n, ∀ᵐ y ∂(f x : Measure Y), y ∈ closure b.val := by
    have hsub (x : X) : D b x ⊆ F x := closure_minimal inter_subset_left (hc x)
    have hD : LowerHemicontinuous (D b) := (hF.inter_hasOpenCGraph (.const (hBo b))).closure
    let G (x : X) := if x ∈ A b n then D b x else F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_replaceOn_closed hF (hAc b n)
        (hD.comp continuous_subtype_val) (fun a ↦ hsub a.val)
    have hneG (x : X) : (G x).Nonempty := by
      by_cases hx : x ∈ A b n
      · have hhit : x ∈ U b := hAU b ▸ mem_iUnion_of_mem n hx
        simpa only [G, ite_eq_left hx] using
          (show (F x ∩ b.val).Nonempty from hhit).mono subset_closure
      · simpa only [G, ite_eq_right hx] using hne x
    have hcG (x : X) : IsClosed (G x) := by
      by_cases hx : x ∈ A b n
      · simp only [G, ite_eq_left hx, D, isClosed_closure]
      · simpa only [G, ite_eq_right hx] using hc x
    obtain ⟨f, hf⟩ := select G hG hneG hcG
    refine ⟨f, fun x ↦ (hf x).mono fun _ hy ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hx : x ∈ A b n
      · exact hsub x (by simpa only [G, ite_eq_left hx] using hy)
      · simpa only [G, ite_eq_right hx] using hy
    · exact (hf x).mono fun _ hy ↦ closure_mono inter_subset_right
        (by simpa only [G, ite_eq_left hx] using hy)
  choose f hf hfb using hselect
  obtain ⟨g, hg⟩ := select F hF hne hc
  let P : Option (B × ℕ) → C(X, ProbabilityMeasure Y)
    | none => g
    | some (b, n) => f b n
  have : Countable B := (countable_countableBasis Y).to_subtype
  obtain ⟨index, hindex⟩ := exists_surjective_nat (Option (B × ℕ))
  obtain ⟨p, hpos, hp⟩ := exists_continuous_probability_mixture (P ∘ index)
  have hpF (x : X) : ∀ᵐ y ∂(p x : Measure Y), y ∈ F x := by
    apply hp x (F x) (hc x).measurableSet
    intro n
    cases h : index n with
    | none => simpa only [Function.comp_apply, h, P] using hg x
    | some i => simpa only [Function.comp_apply, h, P] using hf i.1 i.2 x
  refine ⟨p, fun x ↦ le_antisymm (Measure.support_subset_of_isClosed (hc x) (hpF x)) ?_⟩
  intro y hy
  rw [Measure.support_eq_forall_isOpen]
  intro V hyV hV
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV y hyV
  obtain ⟨W, hW, hyW, hWsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
    (Metric.mem_ball_self (half_pos hr)) Metric.isOpen_ball
  let b : B := ⟨W, hW⟩
  have hcloseV : closure b.val ⊆ V :=
    (closure_mono hWsub).trans (Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrV))
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hAU b ▸ (show x ∈ U b from ⟨y, hy, hyW⟩))
  obtain ⟨n, hn⟩ := hindex (some (b, m))
  apply hpos x n V
  simp only [Function.comp_apply, hn, P]
  have hfull : ∀ᵐ z ∂(f b m x : Measure Y), z ∈ V :=
    (hfb b m x hm).mono fun _ hz ↦ hcloseV hz
  have := (f b m x).prop
  rw [(mem_ae_iff_prob_eq_one hV.measurableSet).mp hfull]
  exact zero_lt_one

end FullSupport

open scoped ENNReal in
/-- On a second-countable metric Borel space, the supports of a weakly continuous
probability family form a lower hemicontinuous correspondence. For each
open test set, hitting the support is equivalent to having positive mass. -/
theorem lowerHemicontinuous_probabilityMeasure_support {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (p : C(X, ProbabilityMeasure Y)) :
    LowerHemicontinuous (fun x ↦ (p x : Measure Y).support) := by
  classical
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  have hhit (x : X) : ((p x : Measure Y).support ∩ U).Nonempty ↔
      0 < (p x : Measure Y) U := by
    constructor
    · rintro ⟨y, hy, hyU⟩
      exact (Measure.mem_support_iff_forall y).mp hy U (hU.mem_nhds hyU)
    · intro hpos
      by_contra hempty
      have hsub : U ⊆ (p x : Measure Y).supportᶜ := fun y hyU hy ↦ hempty ⟨y, hy, hyU⟩
      exact hpos.ne' (measure_mono_null hsub Measure.measure_compl_support)
  have hmass : LowerSemicontinuous (fun x ↦ (p x : Measure Y) U) := by
    have h := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
      (hU.lowerSemicontinuous_indicator (y := (1 : ℝ≥0∞)) zero_le_one)).comp p.continuous
    simpa only [lintegral_indicator hU.measurableSet, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Function.comp_def] using h
  have htest : IsOpen {x | 0 < (p x : Measure Y) U} := hmass.isOpen_preimage 0
  simpa only [hhit] using htest

/-- On a perfectly normal space, a lower hemicontinuous correspondence with
nonempty closed values in a compact metric space admits a weakly continuous
probability family whose supports are the full fibers. -/
theorem exists_probabilityMeasure_support_eq {X Y : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : X → Set Y} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hc : ∀ x, IsClosed (F x)) :
    ∃ p : C(X, ProbabilityMeasure Y), ∀ x, (p x : Measure Y).support = F x :=
  exists_probabilityMeasure_support_eq_of_concentration
    (fun _ ↦ exists_probabilityMeasure_concentrated) hF hne hc

open unitInterval in
/-- The full-support selection property characterizes perfect normality.
It suffices to test the compact unit interval with fibers `{0}` and
`{0, 1}`. The mean of the selected probability is a continuous
unit-interval-valued function whose zeros form the prescribed closed set. -/
theorem perfectlyNormalSpace_iff_hasProbabilityMeasure_support_eq
    {X : Type*} [TopologicalSpace X] :
    PerfectlyNormalSpace X ↔
      ∀ F : X → Set I, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, IsClosed (F x)) → ∃ p : C(X, ProbabilityMeasure I),
          ∀ x, (p x : Measure I).support = F x := by
  refine ⟨fun _ _ ↦ exists_probabilityMeasure_support_eq, fun h ↦ ?_⟩
  classical
  rw [perfectlyNormalSpace_iff_forall_isClosed_preimage_zero]
  intro A hA
  let F (x : X) : Set I := {y | y = 0 ∨ (x ∉ A ∧ y = 1)}
  have hFclosed (x : X) : IsClosed (F x) := by
    by_cases hx : x ∈ A
    · simp [F, hx]
    · have heq : F x = ({0} : Set I) ∪ {1} := Set.ext fun _ ↦ by simp [F, hx, or_comm]
      rw [heq]
      exact isClosed_singleton.union isClosed_singleton
  have hF : LowerHemicontinuous F := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U _
    have heq : {x | (F x ∩ U).Nonempty} =
        (if (0 : I) ∈ U then univ else if (1 : I) ∈ U then Aᶜ else ∅) := by
      ext x
      change (F x ∩ U).Nonempty ↔ _
      have hh : (F x ∩ U).Nonempty ↔ (0 : I) ∈ U ∨ (x ∉ A ∧ (1 : I) ∈ U) := by
        constructor
        · rintro ⟨y, hy, hyU⟩
          rcases hy with rfl | ⟨hx, rfl⟩
          · exact Or.inl hyU
          · exact Or.inr ⟨hx, hyU⟩
        · rintro (hu | ⟨hx, hu⟩)
          · exact ⟨0, Or.inl rfl, hu⟩
          · exact ⟨1, Or.inr ⟨hx, rfl⟩, hu⟩
      rw [hh]
      by_cases h0 : (0 : I) ∈ U <;> by_cases h1 : (1 : I) ∈ U <;>
        simp [h0, h1]
    rw [heq]
    split
    · exact isOpen_univ
    · split
      · exact hA.isOpen_compl
      · exact isOpen_empty
  obtain ⟨p, hp⟩ := h F hF (fun _ ↦ ⟨0, Or.inl rfl⟩) hFclosed
  let v : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(X, ℝ) := ⟨fun x ↦ ∫ y, v y ∂(p x : Measure I),
    (ProbabilityMeasure.continuous_integral_continuousMap v).comp p.continuous⟩
  have hf (x : X) : f x = 0 ↔ ∀ᵐ (y : I) ∂(p x : Measure I), (y : ℝ) = 0 := by
    exact integral_eq_zero_iff_of_nonneg (fun y ↦ y.property.1)
      (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v))
  refine ⟨f, ?_, fun x ↦ ⟨integral_nonneg (fun y ↦ y.property.1), ?_⟩⟩
  · ext x
    change x ∈ A ↔ f x = 0
    rw [hf]
    constructor
    · intro hx
      have hae : ∀ᵐ y ∂(p x : Measure I), y ∈ F x := by
        rw [← hp x]
        exact Measure.support_mem_ae
      filter_upwards [hae] with y hy
      have hy0 : y = 0 := by simpa [F, hx] using hy
      simp [hy0]
    · intro hzero
      have hsub : (p x : Measure I).support ⊆ {y : I | (y : ℝ) = 0} :=
        Measure.support_subset_of_isClosed (isClosed_eq continuous_subtype_val continuous_const) hzero
      by_contra hx
      have h1 : (1 : I) ∈ (p x : Measure I).support := by rw [hp]; exact Or.inr ⟨hx, rfl⟩
      exact one_ne_zero (hsub h1)
  · have := (p x).prop
    have hle := integral_mono (μ := (p x : Measure I)) (v.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace v)) (integrable_const (1 : ℝ))
      (fun y : I ↦ y.property.2)
    simpa [f] using hle

section Integration

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a compact space, the integral of a continuous Banach-valued function
depends norm-continuously on a probability measure in the weak topology.
The values lie in a norm-compact convex set, where the weak and norm
topologies agree. -/
theorem continuous_integral_probabilityMeasure_of_compact (g : C(Y, E)) :
    Continuous (fun μ : ProbabilityMeasure Y ↦ ∫ y, g y ∂(μ : Measure Y)) := by
  let J (μ : ProbabilityMeasure Y) : E := ∫ y, g y ∂(μ : Measure Y)
  let D := closure (convexHull ℝ (range g))
  have hD : IsCompact D := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(isCompact_range g.continuous).totallyBounded.convexHull.closure,
      isClosed_closure.isComplete⟩
  have hJD (μ : ProbabilityMeasure Y) : J μ ∈ D := by
    have := μ.prop
    exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      (ae_of_all _ fun y ↦ subset_closure (subset_convexHull ℝ _ (mem_range_self y)))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let w (z : D) : WeakSpace ℝ E := toWeakSpace ℝ E z.val
  have hw : IsEmbedding w :=
    (((toWeakSpaceCLM ℝ E).continuous.comp continuous_subtype_val).isClosedEmbedding
      ((toWeakSpace ℝ E).injective.comp Subtype.val_injective)).isEmbedding
  have hweak : Continuous (fun μ : ProbabilityMeasure Y ↦ toWeakSpace ℝ E (J μ)) := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ E).flip fun l ↦ ?_
    let lg : C(Y, ℝ) := ⟨fun y ↦ l (g y), l.continuous.comp g.continuous⟩
    have heq (μ : ProbabilityMeasure Y) :
        (topDualPairing ℝ E).flip (toWeakSpace ℝ E (J μ)) l =
          ∫ y, lg y ∂(μ : Measure Y) :=
      (l.integral_comp_comm
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))).symm
    simpa only [heq] using ProbabilityMeasure.continuous_integral_continuousMap lg
  exact continuous_subtype_val.comp
    ((hw.continuous_iff (f := fun μ ↦ ⟨J μ, hJD μ⟩)).mpr hweak)

end Integration

section Functions

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Averaging

variable [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_continuousMap_probability (g : C(Y, E)) (μ : ProbabilityMeasure Y) :
    Integrable g (μ : Measure Y) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- A weakly continuous probability family on a compact space gives a
norm-nonincreasing linear averaging operator on Banach-valued functions. -/
noncomputable def probabilityAverage (p : C(X, ProbabilityMeasure Y)) :
    C(Y, E) →L[ℝ] (X →ᵇ E) := by
  let avg (g : C(Y, E)) (x : X) := ∫ y, g y ∂(p x : Measure Y)
  have hbound (g : C(Y, E)) (x : X) : ‖avg g x‖ ≤ ‖g‖ := by
    have := (p x).prop
    simpa using norm_integral_le_of_norm_le_const (μ := (p x : Measure Y)) (f := g)
      (ae_of_all _ (ContinuousMap.norm_coe_le_norm g))
  let S (g : C(Y, E)) : X →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (avg g) ((continuous_integral_probabilityMeasure_of_compact g).comp p.continuous)
      ‖g‖ (hbound g)
  let T : C(Y, E) →ₗ[ℝ] (X →ᵇ E) :=
    { toFun := S
      map_add' := fun g h ↦ by
        ext x
        exact integral_add (integrable_continuousMap_probability g (p x))
          (integrable_continuousMap_probability h (p x))
      map_smul' := fun c g ↦ by
        ext x
        exact integral_smul c g }
  exact T.mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr (hbound g)

theorem probabilityAverage_apply (p : C(X, ProbabilityMeasure Y)) (g : C(Y, E)) (x : X) :
    probabilityAverage p g x = ∫ y, g y ∂(p x : Measure Y) := by
  unfold probabilityAverage
  rfl

theorem probabilityAverage_norm_le (p : C(X, ProbabilityMeasure Y)) (g : C(Y, E)) :
    ‖probabilityAverage p g‖ ≤ ‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
  intro x
  have := (p x).prop
  rw [probabilityAverage_apply]
  simpa using norm_integral_le_of_norm_le_const (μ := (p x : Measure Y)) (f := g)
    (ae_of_all _ (ContinuousMap.norm_coe_le_norm g))

/-- The average lies in the closed convex hull of the function's values
on any set on which the measure is concentrated. -/
theorem probabilityAverage_mem_closedConvexHull (p : C(X, ProbabilityMeasure Y)) (g : C(Y, E))
    (x : X) {S : Set Y} (hS : ∀ᵐ y ∂(p x : Measure Y), y ∈ S) :
    probabilityAverage p g x ∈ closure (convexHull ℝ (g '' S)) := by
  have := (p x).prop
  rw [probabilityAverage_apply]
  exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
    (hS.mono fun y hy ↦ subset_closure (subset_convexHull ℝ _ (mem_image_of_mem g hy)))
    (integrable_continuousMap_probability g (p x))

end Averaging

/-- An open continuous surjection from a compact metric space onto a normal
Hausdorff space admits a linear averaging operator, left inverse to
pullback, with values in the closed convex hull on each fiber. -/
theorem exists_linear_averaging_of_isOpenMap [NormalSpace X] [T2Space X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : C(Y, X)) (hopen : IsOpenMap q) (hsurj : Function.Surjective q) :
    ∃ T : C(Y, E) →L[ℝ] (X →ᵇ E),
      (∀ g, ‖T g‖ ≤ ‖g‖) ∧
      (∀ f : X →ᵇ E, T (f.toContinuousMap.comp q) = f) ∧
      ∀ (g : C(Y, E)) x, T g x ∈ closure (convexHull ℝ (g '' (q ⁻¹' {x}))) := by
  obtain ⟨p, hp⟩ := exists_probabilityMeasure_concentrated
    (isOpenMap_iff_lowerHemicontinuous.mp hopen) hsurj
    (fun _ ↦ isClosed_singleton.preimage q.continuous)
  refine ⟨probabilityAverage p, probabilityAverage_norm_le p, fun f ↦ ?_,
    fun g x ↦ probabilityAverage_mem_closedConvexHull p g x (hp x)⟩
  ext x
  rw [probabilityAverage_apply]
  have := (p x).prop
  calc
    (∫ y, (f.toContinuousMap.comp q) y ∂(p x : Measure Y)) =
        ∫ _, f x ∂(p x : Measure Y) :=
      integral_congr_ae ((hp x).mono fun y hy ↦ congrArg f (mem_singleton_iff.mp hy))
    _ = f x := by simp

/-- Restriction to a nonempty compact metrizable closed subset of a normal space
has a linear isometric right inverse for real Banach-valued functions.
The range of every extended function lies in the closed convex hull of its
prescribed range. -/
theorem exists_linearIsometry_bounded_extension_of_isCompact_metrizable
    [NormalSpace X]
    {A : Set X} [MetrizableSpace A] (hA : IsClosed A) (hAc : IsCompact A)
    (hne : A.Nonempty) :
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
    ∃ T : C(A, E) →ₗᵢ[ℝ] (X →ᵇ E),
      (∀ (g : C(A, E)) (a : A), T g a = g a) ∧
      (∀ g, range (T g) ⊆ closure (convexHull ℝ (range g))) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let : Nonempty A := hne.to_subtype
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let δ : C(A, ProbabilityMeasure A) := ⟨diracProba, continuous_diracProba⟩
  obtain ⟨p, hp⟩ := exists_probabilityMeasure_extension hA δ
  let S : C(A, E) →L[ℝ] (X →ᵇ E) := probabilityAverage p
  have hS (g : C(A, E)) (a : A) : S g a = g a := by
    have hpa : p a = diracProba a := DFunLike.congr_fun hp a
    rw [show S g a = _ from probabilityAverage_apply p g a, hpa]
    exact integral_dirac g a
  let T : C(A, E) →ₗᵢ[ℝ] (X →ᵇ E) :=
    { S.toLinearMap with
      norm_map' := fun g ↦ le_antisymm (probabilityAverage_norm_le p g)
        ((ContinuousMap.norm_le g (norm_nonneg _)).mpr fun a ↦ by
        rw [← hS g a]
        exact BoundedContinuousFunction.norm_coe_le_norm _ _) }
  refine ⟨T, hS, fun g ↦ range_subset_iff.mpr fun x ↦ ?_⟩
  rw [← image_univ]
  exact probabilityAverage_mem_closedConvexHull p g x (ae_of_all _ (mem_univ))

end Functions

end UWCommons.MichaelSelections
