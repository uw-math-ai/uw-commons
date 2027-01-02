module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

public import UWCommons.MichaelSelections.FrechetQuotients
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PaperLib.Analysis.Calculus.BorelLemma
import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear

/-!
# Continuous sections of the Schwartz jet map

Ernest Michael's *Continuous Selections. I*, Annals of Mathematics **63**
(1956), 361–382, <https://doi.org/10.2307/1969615>, Proposition 7.2, gives a
continuous homogeneous right inverse for a continuous linear surjection
between Banach spaces. Theorem 3.2″ applied to the fibers of an open linear
surjection gives a continuous right inverse between real Fréchet spaces.

For the real Schwartz space on the line, the map taking a function to all
its derivatives at zero is a continuous linear surjection onto the space of
real sequences with its product topology. This map has a continuous right
inverse. Its positively homogeneous right inverses are all discontinuous at
zero.
Indeed, any continuous seminorm on the Schwartz space composed with such a
right inverse must vanish on the vectors that are zero on a finite set of
coordinates. The supremum norm is a continuous seminorm with trivial kernel,
so this would contradict injectivity of the right inverse. Surjectivity uses
Émile Borel's jet realization theorem, as formalized in PaperLib, and a
smooth cutoff equal to one near zero.
-/

public section

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace UWCommons.MichaelSelections

/-- A positively homogeneous map from an infinite product of real lines to a
space with a continuous norm cannot be both injective and continuous at zero.
The topology on the target may be strictly finer than that of the norm. -/
theorem not_injective_of_continuousAt_zero_posHomogeneous {ι E : Type*} [Infinite ι]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (p : Seminorm ℝ E) (hp : Continuous p) (hker : ∀ x, p x = 0 → x = 0)
    {s : (ι → ℝ) → E} (hs : ContinuousAt s 0)
    (hsmul : ∀ (a : ℝ), 0 < a → ∀ x, s (a • x) = a • s x) :
    ¬ Function.Injective s := by
  classical
  intro hinj
  have hzero : s 0 = 0 := by
    have h := hsmul 2 (by norm_num) 0
    rw [smul_zero, two_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero (s 0)).symm)
  have hU : {x | p (s x) < 1} ∈ 𝓝 (0 : ι → ℝ) := by
    change (p ∘ s) ⁻¹' Iio (1 : ℝ) ∈ 𝓝 0
    apply (hp.continuousAt.comp hs).preimage_mem_nhds
    exact Iio_mem_nhds (by simp [hzero])
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, U, hU, hsub⟩ := hU
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  let x : ι → ℝ := Pi.single i 1
  have hx : x ≠ 0 := by
    intro heq
    have := congrFun heq i
    simp [x] at this
  have hpx : 0 < p (s x) := by
    refine lt_of_le_of_ne (apply_nonneg p _) fun heq ↦ hx (hinj ?_)
    rw [hzero]
    exact hker _ heq.symm
  let a : ℝ := (p (s x))⁻¹
  have ha : 0 < a := inv_pos.mpr hpx
  have hmem : a • x ∈ (I : Set ι).pi U := by
    intro j hj
    have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
    simpa [x, Pi.smul_apply, Pi.single_eq_of_ne hji] using mem_of_mem_nhds (hU j)
  have hlt : p (s (a • x)) < 1 := hsub hmem
  rw [hsmul a ha, map_smul_eq_mul, Real.norm_of_nonneg ha.le] at hlt
  simp [a, hpx.ne'] at hlt

private noncomputable def schwartzJetCoordinate (n : ℕ) : 𝓢(ℝ, ℝ) →L[ℝ] ℝ := by
  let L : 𝓢(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ iteratedDeriv n f 0
      map_add' := fun f g ↦ iteratedDeriv_add (f.smooth n).contDiffAt (g.smooth n).contDiffAt
      map_smul' := fun a f ↦ iteratedDeriv_const_smul (f.smooth n).contDiffAt a }
  refine ⟨L, (schwartz_withSeminorms ℝ ℝ ℝ).continuous_normedSpace_rng ℝ L ?_⟩
  refine ⟨{(0, n)}, 1, fun f ↦ ?_⟩
  change ‖iteratedDeriv n f 0‖ ≤ _
  simpa using SchwartzMap.le_seminorm' ℝ 0 n f 0

/-- The Taylor jet at zero, expressed by unnormalized derivatives. -/
noncomputable def schwartzJetAtZero : 𝓢(ℝ, ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi schwartzJetCoordinate

@[simp]
theorem schwartzJetAtZero_apply (f : 𝓢(ℝ, ℝ)) (n : ℕ) :
    schwartzJetAtZero f n = iteratedDeriv n f 0 := by
  rw [schwartzJetAtZero, ContinuousLinearMap.pi_apply]
  rfl

/-- Borel realization of every sequence by the jet of a real Schwartz function
with compact support. The cutoff leaves the jet unchanged. -/
theorem exists_compactlySupported_schwartzJetAtZero (a : ℕ → ℝ) :
    ∃ f : 𝓢(ℝ, ℝ), HasCompactSupport f ∧ schwartzJetAtZero f = a := by
  obtain ⟨g, hg, hjet⟩ := ContDiff.exists_contDiff_real_iteratedDeriv_eq a 0
  let b : ContDiffBump (0 : ℝ) := default
  let f : ℝ → ℝ := fun x ↦ b x * g x
  have hf : HasCompactSupport f := b.hasCompactSupport.mul_right
  refine ⟨hf.toSchwartzMap (b.contDiff.mul hg), hf, funext fun n ↦ ?_⟩
  rw [schwartzJetAtZero_apply]
  change iteratedDeriv n f 0 = a n
  rw [← hjet n]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [b.eventuallyEq_one] with x hx
  simp [f, show b x = 1 from hx]

/-- The Schwartz jet map is a continuous linear surjection with a continuous
section. Every positively homogeneous section is discontinuous at zero. -/
theorem schwartzJetAtZero_has_continuous_section_no_posHomogeneous :
    Function.Surjective schwartzJetAtZero ∧
      (∃ s : C(ℕ → ℝ, 𝓢(ℝ, ℝ)), Function.RightInverse s schwartzJetAtZero ∧ s 0 = 0) ∧
      ¬ ∃ s : (ℕ → ℝ) → 𝓢(ℝ, ℝ), Function.RightInverse s schwartzJetAtZero ∧
        ContinuousAt s 0 ∧ ∀ (a : ℝ), 0 < a → ∀ x, s (a • x) = a • s x := by
  have hsurj : Function.Surjective schwartzJetAtZero := fun a ↦
    (exists_compactlySupported_schwartzJetAtZero a).imp fun _ hf ↦ hf.2
  refine ⟨hsurj, ?_, ?_⟩
  · let : IsFrechetSpace ℝ 𝓢(ℝ, ℝ) := SchwartzMap.isFrechetSpace
    let : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    let : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi
    let g := ContinuousMap.const ({0} : Set (ℕ → ℝ)) (0 : 𝓢(ℝ, ℝ))
    have hg (a : ({0} : Set (ℕ → ℝ))) : schwartzJetAtZero (g a) = a.val := by
      rw [mem_singleton_iff.mp a.property]
      exact schwartzJetAtZero.map_zero
    obtain ⟨s, hs, hsg⟩ := exists_continuous_section_extend_frechet
      schwartzJetAtZero hsurj isClosed_singleton hg
    have hzero : s 0 = (0 : 𝓢(ℝ, ℝ)) := by
      simpa only [g, ContinuousMap.restrict_apply, ContinuousMap.const_apply]
        using DFunLike.congr_fun hsg ⟨0, mem_singleton _⟩
    exact ⟨s, hs, hzero⟩
  · rintro ⟨s, hsec, hs, hhom⟩
    let p := SchwartzMap.seminorm ℝ (E := ℝ) (F := ℝ) 0 0
    have hp : Continuous p := (schwartz_withSeminorms ℝ ℝ ℝ).continuous_seminorm (0, 0)
    have hker (f : 𝓢(ℝ, ℝ)) (hf : p f = 0) : f = 0 := by
      ext x
      have hx : ‖f x‖ ≤ p f := SchwartzMap.norm_le_seminorm ℝ f x
      rw [hf] at hx
      exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
    exact not_injective_of_continuousAt_zero_posHomogeneous p hp hker hs hhom hsec.injective

end UWCommons.MichaelSelections
