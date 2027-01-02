module

public import UWCommons.MichaelSelections.FiniteDimensionalSelections
import UWCommons.MichaelSelections.OrdinalTails
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Real interval selections and perfect normality

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, §3, <https://doi.org/10.2307/1969615>.

A space is perfectly normal if and only if every lower semicontinuous map to
nonempty convex subsets of the real line has a continuous selection. For the
necessity of perfect normality, use the singleton zero on a closed set and
the interval $(0,1]$ off that set. For sufficiency, begin with a selection in
the closed fibers and apply the finite-dimensional relative-interior selection
theorem.

For arbitrary real Banach targets, the mixed closed-or-finite-dimensional
selection property is equivalent to perfect normality and paracompactness
on a T₁ domain. The converse uses the ℓ¹ cover test of Theorem 3.2″, with
the interval test embedded into the same target along a single coordinate.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped lp

namespace UWCommons.MichaelSelections

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Selection for all nonempty real intervals, with arbitrary endpoint inclusion. -/
@[expose] def HasRealIntervalSelections (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : X → Set ℝ, LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
    (∀ x, Convex ℝ (F x)) → ∃ f : C(X, ℝ), ∀ x, f x ∈ F x

open Classical in
/-- This correspondence makes any continuous selection a zero-set function
for the prescribed closed set. -/
private theorem lowerHemicontinuous_zero_or_pos {A : Set X} (hA : IsClosed A) :
    LowerHemicontinuous (fun x ↦ if x ∈ A then {(0 : ℝ)} else Ioc 0 1) := by
  classical
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  by_cases h0 : (0 : ℝ) ∈ U
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 h0
    have hmeet : (Ioc (0 : ℝ) 1 ∩ U).Nonempty := by
      let v := min (ε / 2) 1
      have hv : 0 < v := lt_min (half_pos hε) zero_lt_one
      refine ⟨v, ⟨hv, min_le_right _ _⟩, hεU ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    convert isOpen_univ using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, h0, hmeet]
  · by_cases hmeet : (Ioc (0 : ℝ) 1 ∩ U).Nonempty
    · convert hA.isOpen_compl using 1
      ext x
      by_cases hx : x ∈ A <;> simp [hx, h0, hmeet]
    · convert isOpen_empty using 1
      ext x
      by_cases hx : x ∈ A <;> simp [hx, h0, hmeet]

open Classical in
omit [TopologicalSpace X] in
private theorem zeroOrPos_properties (A : Set X) (x : X) :
    let S : Set ℝ := if x ∈ A then {0} else Ioc 0 1
    S.Nonempty ∧ Convex ℝ S ∧ S ⊆ Icc 0 1 := by
  dsimp only
  split
  · exact ⟨singleton_nonempty _, convex_singleton _, by simp⟩
  · exact ⟨⟨1, zero_lt_one, le_rfl⟩, convex_Ioc _ _, Ioc_subset_Icc_self⟩

open Classical in
private theorem perfectlyNormalSpace_of_zeroOrPosSelections
    (h : ∀ A : Set X, IsClosed A →
      ∃ f : C(X, ℝ), ∀ x, f x ∈ (if x ∈ A then {0} else Ioc 0 1 : Set ℝ)) :
    PerfectlyNormalSpace X := by
  rw [perfectlyNormalSpace_iff_forall_isClosed_preimage_zero]
  classical
  intro A hA
  obtain ⟨f, hf⟩ := h A hA
  have hleft (x : X) (hx : x ∈ A) : f x = 0 := by
    simpa [hx] using hf x
  have hright (x : X) (hx : x ∉ A) : 0 < f x ∧ f x ≤ 1 := by
    simpa [hx] using hf x
  refine ⟨f, ?_, ?_⟩
  · ext x
    exact ⟨hleft x, fun hx ↦ by_contra fun hnot ↦ (hright x hnot).1.ne' hx⟩
  · intro x
    by_cases hx : x ∈ A
    · rw [hleft x hx]
      exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(hright x hx).1.le, (hright x hx).2⟩

open Classical in
/-- If lower semicontinuous interval correspondences have continuous selections,
every closed subset is a zero set. -/
theorem perfectlyNormalSpace_of_hasRealIntervalSelections (h : HasRealIntervalSelections X) :
    PerfectlyNormalSpace X := by
  apply perfectlyNormalSpace_of_zeroOrPosSelections
  intro A hA
  let F (x : X) : Set ℝ := if x ∈ A then {0} else Ioc 0 1
  exact h F (lowerHemicontinuous_zero_or_pos hA) (fun x ↦ (zeroOrPos_properties A x).1)
    (fun x ↦ (zeroOrPos_properties A x).2.1)

/-- The real case of the finite-dimensional selection theorem. -/
theorem hasRealIntervalSelections_of_perfectlyNormal [PerfectlyNormalSpace X] :
    HasRealIntervalSelections X := by
  intro F hF hne hconv
  obtain ⟨f, hf⟩ := exists_relativeInterior_selection_of_finiteDimensional hF hne hconv
  exact ⟨f, fun x ↦ intrinsicInterior_subset (hf x)⟩

/-- Perfect normality is equivalent to the real interval selection property. -/
theorem perfectlyNormalSpace_iff_hasRealIntervalSelections :
    PerfectlyNormalSpace X ↔ HasRealIntervalSelections X :=
  ⟨fun h ↦ have : PerfectlyNormalSpace X := h
    hasRealIntervalSelections_of_perfectlyNormal, perfectlyNormalSpace_of_hasRealIntervalSelections⟩

open Classical in
private theorem isGDelta_of_zeroOrPos_selection {A : Set X} :
    (∃ f : C(X, ℝ), ∀ x, f x ∈ (if x ∈ A then {0} else Ioc 0 1 : Set ℝ)) → IsGδ A := by
  rintro ⟨f, hf⟩
  have heq : A = f ⁻¹' {0} := by
    ext x
    change x ∈ A ↔ f x = 0
    by_cases hx : x ∈ A
    · have hz : f x = 0 := by simpa [hx] using hf x
      simp [hx, hz]
    · have hp : 0 < f x :=
        (show f x ∈ Ioc (0 : ℝ) 1 from by simpa [hx] using hf x).1
      simp [hx, hp.ne']
  exact heq ▸ (isClosed_singleton (x := (0 : ℝ))).isGδ.preimage f.continuous

open Classical in
/-- The two-valued interval test of §3 has a continuous selection exactly
when its closed zero fiber occurs on a Gδ set. Its first positive
affine-dimension stratum is precisely the complement of that set. -/
theorem exists_zeroOrPos_selection_iff_isGDelta [NormalSpace X] [CountablyParacompactSpace X]
    {A : Set X} (hA : IsClosed A) :
    (∃ f : C(X, ℝ), ∀ x, f x ∈ (if x ∈ A then {0} else Ioc 0 1 : Set ℝ)) ↔ IsGδ A := by
  refine ⟨isGDelta_of_zeroOrPos_selection, fun hG ↦ ?_⟩
  let F (x : X) : Set ℝ := if x ∈ A then {0} else Ioc 0 1
  have hne (x : X) : (F x).Nonempty := (zeroOrPos_properties A x).1
  have h₁ : affineDimensionAtLeast F 1 = Aᶜ := by
    ext x
    by_cases hx : x ∈ A
    · refine ⟨?_, fun h ↦ (h hx).elim⟩
      rintro ⟨p, hp, hpF⟩
      have hz (i : Fin 2) : p i = 0 := by simpa [F, hx] using hpF (mem_range_self i)
      exact fun _ ↦ Fin.zero_ne_one (hp.injective ((hz 0).trans (hz 1).symm))
    · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
      refine ⟨![(1 / 2 : ℝ), 1], affineIndependent_of_ne ℝ (by norm_num), ?_⟩
      refine range_subset_iff.mpr fun i ↦ ?_
      fin_cases i <;> norm_num [F, hx]
  have hstrata (n : ℕ) : PaperLib.TopologicalSpace.IsFσ (affineDimensionAtLeast F (n + 1)) := by
    cases n with
    | zero =>
      rw [show 0 + 1 = 1 by rfl, h₁]
      exact PaperLib.TopologicalSpace.isFσ_compl_iff.mpr hG
    | succ n =>
      have hEmpty : affineDimensionAtLeast F (n + 1 + 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hbound := (mem_affineDimensionAtLeast_iff_le_finrank (hne x)).mp hx
        have hdim := Submodule.finrank_mono (show (affineSpan ℝ (F x)).direction ≤ ⊤ from le_top)
        rw [finrank_top, Module.finrank_self] at hdim
        omega
      rw [hEmpty]
      exact PaperLib.TopologicalSpace.IsFσ.empty
  obtain ⟨f, hf, _⟩ :=
    exists_relativeInterior_selection_of_fsigma_strata_of_separableSpace
      (lowerHemicontinuous_zero_or_pos hA) hne (fun x ↦ (zeroOrPos_properties A x).2.1)
      (fun _ ↦ Or.inr inferInstance) hstrata
  exact ⟨f, hf⟩

/-- A closed set that is not Gδ yields a lower hemicontinuous
correspondence with bounded nonempty intervals and no selection. -/
theorem exists_boundedRealInterval_no_selection_of_not_isGDelta {A : Set X}
    (hA : IsClosed A) (hG : ¬ IsGδ A) :
    ∃ F : X → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ Icc 0 1) ∧
      ¬ ∃ f : C(X, ℝ), ∀ x, f x ∈ F x := by
  classical
  let F (x : X) : Set ℝ := if x ∈ A then {0} else Ioc 0 1
  exact ⟨F, lowerHemicontinuous_zero_or_pos hA, zeroOrPos_properties A,
    hG ∘ isGDelta_of_zeroOrPos_selection⟩

/-- Two constant selections can affinely span all the compact interval
fibers while a countable fiberwise dense family fails to exist. Take an
interval of length one on a closed set that is not Gδ and of length two
elsewhere. A dense family would detect the change in length by hitting
the open ray above one. -/
theorem exists_compactRealInterval_affineSpanning_no_denseSelections {A : Set X}
    (hA : IsClosed A) (hG : ¬ IsGδ A) :
    ∃ F : X → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, IsCompact (F x) ∧ Convex ℝ (F x) ∧ Icc 0 1 ⊆ F x ∧ F x ⊆ Icc 0 2) ∧
      (∃ g : Fin 2 → C(X, ℝ), (∀ i x, g i x ∈ F x) ∧
        ∀ x, affineSpan ℝ (range fun i ↦ g i x) = affineSpan ℝ (F x)) ∧
      ¬ ∃ f : ℕ → C(X, ℝ), ∀ x, closure (range fun n ↦ f n x) = F x := by
  classical
  let F (x : X) : Set ℝ := if x ∈ A then Icc 0 1 else Icc 0 2
  have h12 : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc_right (by norm_num)
  have hconst {T : Type u} [TopologicalSpace T] (s : Set ℝ) :
      LowerHemicontinuous (fun _ : T ↦ s) := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U _
    by_cases h : (s ∩ U).Nonempty <;> simp [h]
  have hF : LowerHemicontinuous F := by
    have hreplace : replaceOn (fun _ : X ↦ Icc 0 2) A (fun _ ↦ Icc 0 1) = F := by
      funext x
      by_cases hx : x ∈ A <;> simp [replaceOn, F, hx]
    rw [← hreplace]
    exact lowerHemicontinuous_replaceOn_closed
      (hconst (Icc 0 2)) hA (hconst (Icc 0 1)) (fun _ ↦ h12)
  have hval (x : X) : IsCompact (F x) ∧ Convex ℝ (F x) ∧ Icc 0 1 ⊆ F x ∧ F x ⊆ Icc 0 2 := by
    by_cases hx : x ∈ A
    · simpa only [F, ite_eq_left hx] using ⟨isCompact_Icc, convex_Icc _ _, Subset.rfl, h12⟩
    · simpa only [F, ite_eq_right hx] using ⟨isCompact_Icc, convex_Icc _ _, h12, Subset.rfl⟩
  let p : Fin 2 → ℝ := ![0, 1]
  have hps : affineSpan ℝ (range p) = ⊤ :=
    ((affineIndependent_of_ne ℝ zero_ne_one).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by rw [Module.finrank_self, Fintype.card_fin])
  have hp (i : Fin 2) (x : X) : p i ∈ F x := by
    apply (hval x).2.2.1
    fin_cases i <;> norm_num [p]
  refine ⟨F, hF, hval, ⟨fun i ↦ ContinuousMap.const X (p i), hp, fun x ↦ ?_⟩, ?_⟩
  · change affineSpan ℝ (range p) = affineSpan ℝ (F x)
    rw [hps]
    rw [eq_comm, eq_top_iff]
    exact hps ▸ affineSpan_mono ℝ (range_subset_iff.mpr fun i ↦ hp i x)
  · rintro ⟨f, hf⟩
    have heq : ({x | (F x ∩ Ioi 1).Nonempty}ᶜ : Set X) = A := by
      ext x
      change ¬ (F x ∩ Ioi 1).Nonempty ↔ x ∈ A
      by_cases hx : x ∈ A
      · simp only [hx, iff_true, F, ite_eq_left]
        rintro ⟨y, hy, hy'⟩
        exact not_lt_of_ge hy.2 hy'
      · simp only [hx, iff_false, not_not, F]
        exact ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    exact hG (heq ▸ isGDelta_compl_hit_of_seq_dense_selections hf isOpen_Ioi)

/-- Bing's Example G is normal and countably paracompact, but the
perfect-normal selection test of §3 fails even for intervals in `[0, 1]`.
At a distinguished point prescribe zero and elsewhere require positivity. -/
theorem exists_boundedRealInterval_no_selection_bingExample {D : Type*} [Uncountable D]
    (d : D) :
    ∃ F : BingExample D → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ Icc 0 1) ∧
      ¬ ∃ f : C(BingExample D, ℝ), ∀ x, f x ∈ F x :=
  exists_boundedRealInterval_no_selection_of_not_isGDelta isClosed_singleton
    (BingExample.not_isGDelta_singleton_marked d)

/-- The compact Hausdorff ordinal interval `[0, ω₁]` has the Banach-valued
closed convex selection property. It also carries a lower hemicontinuous
correspondence of bounded real intervals with no selection. -/
theorem selection_properties_Iic_omegaOne :
    HasClosedConvexSelections.{1, 1} (Iic (Ordinal.omega 1 : Ordinal.{0})) ∧
    ∃ F : Iic (Ordinal.omega 1 : Ordinal.{0}) → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ Icc 0 1) ∧
      ¬ ∃ f : C(Iic (Ordinal.omega 1 : Ordinal.{0}), ℝ), ∀ x, f x ∈ F x := by
  let Q := Iic (Ordinal.omega 1 : Ordinal.{0})
  have : CompactSpace Q := by
    apply isCompact_iff_compactSpace.mp
    have hEq : (Iic (Ordinal.omega 1 : Ordinal.{0})) = Icc 0 (Ordinal.omega 1) := by
      ext x
      exact ⟨fun hx ↦ ⟨zero_le, hx⟩, And.right⟩
    change IsCompact (Iic (Ordinal.omega 1 : Ordinal.{0}))
    rw [hEq]
    exact isCompact_Icc
  refine ⟨paracompactHausdorff_iff_hasClosedConvexSelections.mp ⟨inferInstance, inferInstance⟩, ?_⟩
  exact exists_boundedRealInterval_no_selection_of_not_isGDelta isClosed_singleton
    not_isGDelta_singleton_top_Iic_omegaOne

/-- The closed ordinal interval illustrates the scope of the Fσ-stratum
selection theorem. Every eligible finite-dimensional correspondence
admits a relative-interior selection, while general interval selection
fails on the same domain. -/
theorem fsigmaStrata_and_realInterval_selection_properties_Iic_omegaOne :
    (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (F : Iic (Ordinal.omega 1 : Ordinal.{0}) → Set W),
      LowerHemicontinuous F → (∀ x, (F x).Nonempty) → (∀ x, Convex ℝ (F x)) →
      (∀ n, PaperLib.TopologicalSpace.IsFσ (affineDimensionAtLeast F (n + 1))) →
      ∃ f : C(Iic (Ordinal.omega 1 : Ordinal.{0}), W), ∀ x, f x ∈ intrinsicInterior ℝ (F x)) ∧
      ¬ HasRealIntervalSelections (Iic (Ordinal.omega 1 : Ordinal.{0})) := by
  let Q := Iic (Ordinal.omega 1 : Ordinal.{0})
  obtain ⟨hclosed, F, hF, hval, hfail⟩ := selection_properties_Iic_omegaOne
  obtain ⟨hP, hT⟩ := (paracompactHausdorff_iff_hasClosedConvexSelections (X := Q)).mpr hclosed
  refine ⟨(countablyParacompactNormal_iff_hasFiniteDimensionalFsigmaStrataSelections Q).mp
    ⟨inferInstance, inferInstance⟩, fun h ↦ ?_⟩
  exact hfail (h F hF (fun x ↦ (hval x).1) (fun x ↦ (hval x).2.1))

/-- A mixed closed-or-finite-dimensional selection consequence of the
perfect-normality theorem. This is the closed-or-finite-dimensional subcase
of Michael's §3 theorem, recorded separately from the paper's larger class of
convex values containing the interior of their closures. -/
theorem perfectlyNormalSpace_iff_hasSeparableClosedOrFiniteDimensionalSelections :
    PerfectlyNormalSpace X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [TopologicalSpace.SeparableSpace E] (F : X → Set E),
        LowerHemicontinuous F → (∀ x, (F x).Nonempty) → (∀ x, Convex ℝ (F x)) →
        (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · intro hX E _ _ _ _ F hF hne hconv hval
    let : PerfectlyNormalSpace X := hX
    obtain ⟨f, hf, _⟩ := exists_selection_of_closed_or_finiteDimensional hF hne hconv hval
    exact ⟨f, hf⟩
  · intro h
    apply perfectlyNormalSpace_of_hasRealIntervalSelections
    intro F hF hne hconv
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let G : X → Set (ULift.{v} ℝ) := fun x ↦ e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hdim (x : X) :
        FiniteDimensional ℝ (affineSpan ℝ (G x)).direction := by
      let : FiniteDimensional ℝ (ULift.{v} ℝ) := e.symm.toLinearEquiv.finiteDimensional
      infer_instance
    obtain ⟨g, hg⟩ := h (ULift.{v} ℝ) G hG
      (fun x ↦ (hne x).image _) (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
      (fun x ↦ Or.inr (hdim x))
    refine ⟨⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hey⟩ := hg x
    change e (g x) ∈ F x
    rw [← hey, e.apply_symm_apply]
    exact hy

/-- A derived perfectly-normal characterization for separable Banach-valued
convex fibers with closed affine span and nonempty relative interior. This is
the relative-interior criterion used by the finite-dimensional applications.
The broader class `D(Y)` in Michael's Theorem 3.1⁗ is recorded as an omitted
source result in the completion record because its ambient-interior condition
is different. -/
theorem perfectlyNormalSpace_iff_hasSeparableClosedOrIntrinsicInteriorSelections :
    PerfectlyNormalSpace X ↔
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [TopologicalSpace.SeparableSpace E] (F : X → Set E),
        LowerHemicontinuous F → (∀ x, (F x).Nonempty) → (∀ x, Convex ℝ (F x)) →
        (∀ x, IsClosed (F x) ∨
          (IsClosed (affineSpan ℝ (F x) : Set E) ∧
            (intrinsicInterior ℝ (F x)).Nonempty)) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · intro hX E _ _ _ _ F hF hne hconv hvalues
    let : PerfectlyNormalSpace X := hX
    obtain ⟨f, hf, _⟩ := exists_selection_of_closed_or_intrinsicInterior
      hF hne hconv hvalues
    exact ⟨f, hf⟩
  · intro h
    apply perfectlyNormalSpace_of_hasRealIntervalSelections
    intro F hF hne hconv
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let G : X → Set (ULift.{v} ℝ) := fun x ↦ e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous hF
    have hvalues (x : X) : IsClosed (affineSpan ℝ (G x) : Set (ULift.{v} ℝ)) ∧
        (intrinsicInterior ℝ (G x)).Nonempty := by
      let : FiniteDimensional ℝ (ULift.{v} ℝ) := e.symm.toLinearEquiv.finiteDimensional
      exact ⟨(affineSpan ℝ (G x)).isClosed_direction_iff.mp
          (affineSpan ℝ (G x)).direction.isClosed_of_finiteDimensional,
        ((hne x).image e.symm).intrinsicInterior
          ((hconv x).linear_image e.symm.toLinearMap)⟩
    obtain ⟨g, hg⟩ := h (ULift.{v} ℝ) G hG
      (fun x ↦ (hne x).image _) (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
      (fun x ↦ Or.inr (hvalues x))
    refine ⟨⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hey⟩ := hg x
    change e (g x) ∈ F x
    rw [← hey, e.apply_symm_apply]
    exact hy

/-- The single-coordinate interval test forces perfect normality even
with separable finite-dimensional fibers in the unit ball. -/
private theorem perfectlyNormalSpace_of_unitBall_lp_finiteDimensionalSelections
    (select : ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F →
      (∀ x, (F x).Nonempty) → (∀ x, Convex ℝ (F x)) → (∀ x, IsSeparable (F x)) →
      (∀ x, FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
      (∀ x, F x ⊆ Metric.closedBall 0 1) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x) :
    PerfectlyNormalSpace X := by
  apply perfectlyNormalSpace_of_zeroOrPosSelections
  classical
  intro A hA
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨ContinuousMap.const X 0, isEmptyElim⟩
  obtain ⟨x₀⟩ := hX
  let e : ℝ →L[ℝ] ℓ¹(X, ℝ) :=
    lp.singleContinuousLinearMap ℝ (fun _ : X ↦ ℝ) 1 x₀
  let F (x : X) : Set ℝ := if x ∈ A then {0} else Ioc 0 1
  have hdim (x : X) : FiniteDimensional ℝ (affineSpan ℝ (e '' F x)).direction := by
    change FiniteDimensional ℝ (affineSpan ℝ (e.toLinearMap.toAffineMap '' F x)).direction
    rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
    infer_instance
  have hbound (x : X) : e '' F x ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := (zeroOrPos_properties A x).2.2 hy
    rw [Metric.mem_closedBall, dist_zero_right, lp.singleContinuousLinearMap_apply,
      lp.norm_single (by norm_num), Real.norm_of_nonneg hy'.1]
    exact hy'.2
  obtain ⟨f, hf⟩ := select (fun x ↦ e '' F x)
    (lowerHemicontinuous_image_of_continuous e.continuous (lowerHemicontinuous_zero_or_pos hA))
    (fun x ↦ (zeroOrPos_properties A x).1.image e)
    (fun x ↦ (zeroOrPos_properties A x).2.1.linear_image e.toLinearMap)
    (fun x ↦ (IsSeparable.of_separableSpace (F x)).image e.continuous) hdim hbound
  have hev : Continuous (fun z : ℓ¹(X, ℝ) ↦ z x₀) :=
    (lp.evalCLM ℝ (fun _ : X ↦ ℝ) 1 x₀).continuous
  refine ⟨⟨fun x ↦ f x x₀, hev.comp f.continuous⟩, fun x ↦ ?_⟩
  obtain ⟨y, hy, hey⟩ := hf x
  change f x x₀ ∈ F x
  rw [← hey, lp.singleContinuousLinearMap_apply, lp.single_apply_self]
  exact hy

/-- For a T₁ space, perfect normality and paracompactness are equivalent to
continuous selection for lower hemicontinuous correspondences into arbitrary
real Banach spaces, with nonempty convex values each either closed or
finite-dimensional. A single target, ℓ¹ indexed by the domain, suffices even
if all the values lie in the closed unit ball. -/
theorem paracompactPerfectlyNormal_iff_hasClosedOrFiniteDimensionalSelections_unitBall_lp
    [T1Space X] :
    PerfectlyNormalSpace X ∧ ParacompactSpace X ↔
      ∀ (F : X → Set (ℓ¹(X, ℝ))), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) →
        (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hP⟩ F hF hne hconv hvalues _
    let : PerfectlyNormalSpace X := hN
    let : ParacompactSpace X := hP
    obtain ⟨f, hf, _⟩ :=
      exists_selection_of_closed_or_finiteDimensional_of_paracompactSpace hF hne hconv hvalues
    exact ⟨f, hf⟩
  · intro select
    have hP := (paracompactHausdorff_iff_hasClosedConvexSelections_unitBall_lp.mpr
      fun F hF hne hclosed hconv hbound ↦
        select F hF hne hconv (fun x ↦ Or.inl (hclosed x)) hbound).2
    exact ⟨perfectlyNormalSpace_of_unitBall_lp_finiteDimensionalSelections
      (fun F hF hne hconv _ hdim hbound ↦ select F hF hne hconv (fun x ↦ Or.inr (hdim x)) hbound),
      hP⟩

/-- The mixed closed-or-finite-dimensional selection characterization in
arbitrary Banach targets, with the reverse implication tested in ℓ¹. -/
theorem paracompactPerfectlyNormal_iff_hasClosedOrFiniteDimensionalSelections [T1Space X] :
    PerfectlyNormalSpace X ∧ ParacompactSpace X ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) →
        (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hN, hP⟩ E _ _ _ F hF hne hconv hvalues
    let : PerfectlyNormalSpace X := hN
    let : ParacompactSpace X := hP
    obtain ⟨f, hf, _⟩ :=
      exists_selection_of_closed_or_finiteDimensional_of_paracompactSpace hF hne hconv hvalues
    exact ⟨f, hf⟩
  · intro h
    exact paracompactPerfectlyNormal_iff_hasClosedOrFiniteDimensionalSelections_unitBall_lp.mpr
      (fun F hF hne hconv hvalues _ ↦ h _ F hF hne hconv hvalues)

/-- For nonempty convex fibers with compact closure, each closed or of finite
affine dimension, the selection property in arbitrary Banach targets
characterizes perfect normality and locally finite refinability of
point-finite open covers. Compact closed fibers suffice to test the cover
condition, and intervals in a real line suffice to test perfect normality. -/
theorem perfectlyNormal_and_pointFiniteCoverRefinements_iff_hasCompactClosureSelections :
    PerfectlyNormalSpace X ∧ HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} X ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, IsCompact (closure (F x))) →
        (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
        ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  constructor
  · rintro ⟨hNormal, hRefine⟩ E _ _ _ F hF hne hconv hcompact hvalues
    let : PerfectlyNormalSpace X := hNormal
    obtain ⟨f, hf, _⟩ :=
      exists_selection_of_compactClosures_of_closed_or_finiteDimensional hRefine hF hne hconv
        hcompact hvalues
    exact ⟨f, hf⟩
  · intro select
    have hcompact : HasCompactConvexSelections.{u, u} X :=
      fun E _ _ _ F hF hne hconv hK ↦ select E F hF hne hconv (fun x ↦ (hK x).closure)
        (fun x ↦ Or.inl (hK x).isClosed)
    refine ⟨perfectlyNormalSpace_of_zeroOrPosSelections ?_,
      (normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mpr hcompact).2⟩
    classical
    intro A hA
    let e : ULift.{u} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    let F (x : X) : Set ℝ := if x ∈ A then {0} else Ioc 0 1
    let G (x : X) : Set (ULift.{u} ℝ) := e.symm '' F x
    have hG : LowerHemicontinuous G :=
      lowerHemicontinuous_image_of_continuous e.symm.continuous (lowerHemicontinuous_zero_or_pos hA)
    have hbound (x : X) : IsCompact (closure (G x)) := by
      have hI : IsCompact (e.symm '' Icc (0 : ℝ) 1) := isCompact_Icc.image e.symm.continuous
      exact hI.of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono (zeroOrPos_properties A x).2.2) hI.isClosed)
    have hdim (x : X) : FiniteDimensional ℝ (affineSpan ℝ (G x)).direction := by
      let : FiniteDimensional ℝ (ULift.{u} ℝ) := e.symm.toLinearEquiv.finiteDimensional
      infer_instance
    obtain ⟨g, hg⟩ := select _ G hG (fun x ↦ (zeroOrPos_properties A x).1.image _)
      (fun x ↦ (zeroOrPos_properties A x).2.1.linear_image e.symm.toLinearMap)
      hbound (fun x ↦ Or.inr (hdim x))
    refine ⟨⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hey⟩ := hg x
    change e (g x) ∈ F x
    rw [← hey, e.apply_symm_apply]
    exact hy

/-- Selection for nonempty convex separable fibers that are closed or have
finite-dimensional affine span, with arbitrary real Banach targets. -/
@[expose] def HasSeparableFiberClosedOrFiniteDimensionalSelections
    (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
    (∀ x, Convex ℝ (F x)) → (∀ x, IsSeparable (F x)) →
    (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
    ∃ f : C(X, E), ∀ x, f x ∈ F x

/-- The mixed-fiber selection property for separable fibers characterizes
perfect normality and locally finite refinability of point-countable open
covers. Closed separable fibers test the cover condition, and intervals in
a real line test perfect normality. -/
theorem perfectlyNormal_and_pointCountableCoverRefinements_iff_hasSeparableFiberMixedSelections :
    PerfectlyNormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, v} X ↔
      HasSeparableFiberClosedOrFiniteDimensionalSelections.{u, v} X := by
  constructor
  · rintro ⟨hNormal, hRefine⟩ E _ _ _ F hF hne hconv hsep hvalues
    let : PerfectlyNormalSpace X := hNormal
    obtain ⟨f, hf, _⟩ := exists_selection_of_separableFibers_of_closed_or_finiteDimensional
      hRefine hF hne hconv hsep hvalues
    exact ⟨f, hf⟩
  · intro select
    have hclosed : HasFiberwiseSeparableClosedConvexSelections.{u, v} X :=
      fun E _ _ _ F hF hne hcl hconv hsep ↦ select E F hF hne hconv hsep (fun x ↦ Or.inl (hcl x))
    refine ⟨perfectlyNormalSpace_of_hasRealIntervalSelections ?_,
      (normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections.mpr hclosed).2⟩
    intro F hF hne hconv
    let e : ULift.{v} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
    have hdim (x : X) : FiniteDimensional ℝ (affineSpan ℝ (e.symm '' F x)).direction := by
      let : FiniteDimensional ℝ (ULift.{v} ℝ) := e.symm.toLinearEquiv.finiteDimensional
      infer_instance
    obtain ⟨g, hg⟩ := select _ (fun x ↦ e.symm '' F x)
      (lowerHemicontinuous_image_of_continuous e.symm.continuous hF)
      (fun x ↦ (hne x).image _) (fun x ↦ (hconv x).linear_image e.symm.toLinearMap)
      (fun x ↦ (IsSeparable.of_separableSpace (F x)).image e.symm.continuous)
      (fun x ↦ Or.inr (hdim x))
    refine ⟨⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hey⟩ := hg x
    change e (g x) ∈ F x
    simpa [← hey] using hy

/-- The separable-fiber mixed selection test needs only the closed unit ball
of `ℓ¹(X)`. Cover simplices test point-countable refinability and intervals
in one coordinate test perfect normality. -/
theorem perfectlyNormal_and_pointCountableCoverRefinements_iff_hasSeparableFiberMixedSelections_unitBall_lp :
    PerfectlyNormalSpace X ∧ HasLocallyFiniteRefinementsOfPointCountableCovers.{u, u} X ↔
      ∀ F : X → Set (ℓ¹(X, ℝ)), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
        (∀ x, Convex ℝ (F x)) → (∀ x, IsSeparable (F x)) →
        (∀ x, IsClosed (F x) ∨ FiniteDimensional ℝ (affineSpan ℝ (F x)).direction) →
        (∀ x, F x ⊆ Metric.closedBall 0 1) → ∃ f : C(X, ℓ¹(X, ℝ)), ∀ x, f x ∈ F x := by
  constructor
  · intro h F hF hne hconv hsep hvalues _
    exact perfectlyNormal_and_pointCountableCoverRefinements_iff_hasSeparableFiberMixedSelections.mp
      h _ F hF hne hconv hsep hvalues
  · intro select
    have hRefine := (normalSpace_and_pointCountableCoverRefinements_iff_hasSeparableFiberSelections_unitBall_lp.mpr
      fun F hF hne hclosed hconv hsep hbound ↦
        select F hF hne hconv hsep (fun x ↦ Or.inl (hclosed x)) hbound).2
    exact ⟨perfectlyNormalSpace_of_unitBall_lp_finiteDimensionalSelections
      (fun F hF hne hconv hsep hdim hbound ↦
        select F hF hne hconv hsep (fun x ↦ Or.inr (hdim x)) hbound), hRefine⟩

/-- Bing's perfectly normal example admits mixed selections for separable
fibers in arbitrary Banach targets. Its discrete family of singletons rules
out compact-or-whole selection in arbitrary Banach targets. -/
theorem separableFiberMixedSelections_bingPerfectExample {D : Type u} [Uncountable D] :
    HasSeparableFiberClosedOrFiniteDimensionalSelections.{u, v} (BingPerfectExample D) ∧
      ¬ HasCompactOrWholeConvexSelections.{u, u} (BingPerfectExample D) := by
  refine ⟨perfectlyNormal_and_pointCountableCoverRefinements_iff_hasSeparableFiberMixedSelections.mp
    ⟨inferInstance, fun _ ↦ BingPerfectExample.exists_locallyFinite_open_refinement_of_pointCountable⟩,
    (separableFiberSelections_bingPerfectExample.{u, v} (D := D)).2.2⟩

section OnePointExample

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]

/-- A real continuous function on the one-point compactification of a discrete
space differs from its value at infinity at only countably many points. -/
theorem countable_ne_value_at_infty (f : C(OnePoint D, ℝ)) :
    {d : D | f d ≠ f OnePoint.infty}.Countable := by
  have hlim := (OnePoint.continuous_iff_from_discrete f).mp f.continuous
  let A (n : ℕ) := {d : D | 1 / (n + 1 : ℝ) ≤ dist (f d) (f OnePoint.infty)}
  have hA (n : ℕ) : (A n).Finite := by
    have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
    simpa [A, not_lt] using eventually_cofinite.mp
      (Metric.tendsto_nhds.mp hlim (1 / (n + 1 : ℝ)) hpos)
  refine (countable_iUnion fun n ↦ (hA n).countable).mono ?_
  intro d hd
  have hpos : 0 < dist (f d) (f OnePoint.infty) := dist_pos.mpr hd
  obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hpos).exists
  exact mem_iUnion_of_mem n hn.le

/-- A compact Hausdorff domain can fail the real interval selection property
when nonclosed convex fibers are allowed. -/
theorem not_hasRealIntervalSelections_onePoint [Uncountable D] :
    ¬ HasRealIntervalSelections (OnePoint D) := by
  intro h
  obtain ⟨f, hf, _⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (perfectlyNormalSpace_of_hasRealIntervalSelections h) {OnePoint.infty} OnePoint.isClosed_infty
  have hf0 : f OnePoint.infty = 0 := by
    have hmem : OnePoint.infty ∈ f ⁻¹' ({0} : Set ℝ) := hf ▸ mem_singleton _
    exact hmem
  apply not_countable_univ (α := D)
  apply (countable_ne_value_at_infty f).mono
  intro d _ heq
  have hmem : (d : OnePoint D) ∈ f ⁻¹' ({0} : Set ℝ) := heq.trans hf0
  have hd : (d : OnePoint D) ∈ {OnePoint.infty} := hf.symm ▸ hmem
  exact OnePoint.coe_ne_infty d (mem_singleton_iff.mp hd)

/-- For an uncountable discrete space, its one-point compactification admits a
closed convex correspondence whose fibers cannot be recovered by any countable
family of continuous selections. -/
theorem exists_closedConvex_no_seq_dense_selections_onePoint [Uncountable D] :
    ∃ F : OnePoint D → Set ℝ, LowerHemicontinuous F ∧
      (∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x)) ∧
      ¬ ∃ f : ℕ → C(OnePoint D, ℝ), (∀ n x, f n x ∈ F x) ∧
        ∀ x, closure (range fun n ↦ f n x) = F x := by
  classical
  let F (x : OnePoint D) : Set ℝ := if x = OnePoint.infty then {0} else Icc 0 1
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    by_cases h0 : (0 : ℝ) ∈ U
    · have hmeet : (Icc (0 : ℝ) 1 ∩ U).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
      convert isOpen_univ using 1
      ext x
      by_cases hx : x = OnePoint.infty <;> simp [F, hx, h0, hmeet]
    · by_cases hm : (Icc (0 : ℝ) 1 ∩ U).Nonempty
      · convert OnePoint.isClosed_infty.isOpen_compl using 1
        ext x
        by_cases hx : x = OnePoint.infty <;> simp [F, hx, h0, hm]
      · convert isOpen_empty using 1
        ext x
        by_cases hx : x = OnePoint.infty <;> simp [F, hx, h0, hm]
  · intro x
    dsimp only [F]
    split
    · exact ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
    · exact ⟨nonempty_Icc.mpr zero_le_one, isClosed_Icc, convex_Icc _ _⟩
  · rintro ⟨f, hf, hdense⟩
    have hf0 (n : ℕ) : f n OnePoint.infty = 0 := by simpa [F] using hf n OnePoint.infty
    let A (n : ℕ) := {d : D | f n d ≠ f n OnePoint.infty}
    have hAc : (⋃ n, A n).Countable := countable_iUnion (fun n ↦ countable_ne_value_at_infty (f n))
    have hd : ∃ d, d ∉ ⋃ n, A n := by
      by_contra! hn
      exact not_countable_univ (α := D) (hAc.mono fun d _ ↦ hn d)
    obtain ⟨d, hd⟩ := hd
    have hall (n : ℕ) : f n d = 0 :=
      (not_not.mp (fun heq ↦ hd (mem_iUnion_of_mem n heq))).trans (hf0 n)
    have hF : F d ⊆ {(0 : ℝ)} := by
      rw [← hdense d]
      exact closure_minimal (range_subset_iff.mpr hall) isClosed_singleton
    have h1 : (1 : ℝ) ∈ F d := by simp [F, OnePoint.coe_ne_infty, zero_le_one]
    exact one_ne_zero (hF h1)

end OnePointExample

end UWCommons.MichaelSelections
