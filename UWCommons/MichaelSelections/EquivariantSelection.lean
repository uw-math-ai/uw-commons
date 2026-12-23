module

public import UWCommons.MichaelSelections.SelectionApplications
public import TauCeti.RepresentationTheory.Compact.Averaging

import Mathlib.Analysis.Convex.Integral

/-!
# Equivariant prescribed selections

Let a compact group act continuously on a paracompact Hausdorff space and
by continuous linear operators on a real Banach space. A lower semicontinuous
correspondence with nonempty closed convex fibers that respects the actions
admits an equivariant continuous selection. Any equivariant selection given
on a closed invariant subset extends equivariantly.

Apply Michael's Theorem 3.2″ and the closed-set prescription from Example 1.3*
first. Average the resulting selection over the group, transporting each
value back to the original fiber. Convexity and closedness keep the average
in that fiber. Where an equivariant selection was prescribed, the integrand
is constant.

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63**
(1956), 361–382, <https://doi.org/10.2307/1969615>.
-/

public section

open Set MeasureTheory

namespace UWCommons.MichaelSelections

section Averaging

variable {G X E : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [DistribMulAction G E] [SMulCommClass G ℝ E] [ContinuousSMul G E]

private def transportedSelection (f : C(X, E)) (x : X) : C(G, E) :=
  ⟨fun a ↦ a⁻¹ • f (a • x),
    continuous_inv.smul (f.continuous.comp (continuous_id.smul continuous_const))⟩

/-- Average a continuous map after transporting its values along each orbit. -/
noncomputable def compactActionAverage (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G X] [ContinuousSMul G X]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [ContinuousSMul G E]
    (f : C(X, E)) : C(X, E) :=
  ⟨fun x ↦ TauCeti.haarAverage G (𝕜 := ℝ) (transportedSelection f x), by
    refine (TauCeti.haarAverage G (𝕜 := ℝ) (V := E)).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry (transportedSelection f) ?_)
    exact continuous_snd.inv.smul (f.continuous.comp (continuous_snd.smul continuous_fst))⟩

omit [CompleteSpace E] in
theorem compactActionAverage_apply (f : C(X, E)) (x : X) :
    compactActionAverage G f x = ∫ a : G, a⁻¹ • f (a • x) ∂TauCeti.haarProb G := by
  change TauCeti.haarAverage G (𝕜 := ℝ) (transportedSelection f x) = _
  rw [TauCeti.haarAverage_apply]
  rfl

/-- Right translation in Haar measure makes the averaged map equivariant,
including for noncommutative acting groups. -/
theorem compactActionAverage_smul (f : C(X, E)) (a : G) (x : X) :
    compactActionAverage G f (a • x) = a • compactActionAverage G f x := by
  let L : E →L[ℝ] E :=
    ⟨DistribSMul.toLinearMap ℝ E a, continuous_const.smul continuous_id⟩
  have htranslate : transportedSelection f (a • x) =
      (L : C(E, E)).comp ((transportedSelection f x).comp (ContinuousMap.mulRight a)) := by
    ext b
    change b⁻¹ • f (b • a • x) = a • ((b * a)⁻¹ • f ((b * a) • x))
    simp only [mul_inv_rev, mul_smul, smul_inv_smul]
  change TauCeti.haarAverage G (𝕜 := ℝ) (transportedSelection f (a • x)) =
    L (TauCeti.haarAverage G (𝕜 := ℝ) (transportedSelection f x))
  rw [htranslate, L.haarAverage_comp_comm G, TauCeti.haarAverage_comp_mulRight G]

/-- The average remains in any closed convex set containing the transported
values over the orbit. -/
theorem compactActionAverage_mem (f : C(X, E)) (x : X) {D : Set E}
    (hDc : IsClosed D) (hDv : Convex ℝ D) (hf : ∀ a : G, a⁻¹ • f (a • x) ∈ D) :
    compactActionAverage G f x ∈ D := by
  rw [compactActionAverage_apply]
  exact hDv.integral_mem hDc (Filter.Eventually.of_forall hf)
    (TauCeti.integrable_continuousMap G (transportedSelection f x))

/-- Averaging agrees with the original map at a point where the map respects
the group action over the whole orbit. -/
theorem compactActionAverage_eq_of_equivariant_at (f : C(X, E)) (x : X)
    (hf : ∀ a : G, f (a • x) = a • f x) : compactActionAverage G f x = f x := by
  apply mem_singleton_iff.mp
  exact compactActionAverage_mem f x isClosed_singleton (convex_singleton _)
    (fun a ↦ by rw [hf, inv_smul_smul]; exact mem_singleton _)

omit [CompleteSpace E] in
/-- A scalar multiplication commuting with both actions is preserved by
averaging if the original map respects that multiplication. -/
theorem compactActionAverage_real_smul
    [SMul ℝ X] [SMulCommClass G ℝ X] (f : C(X, E)) (r : ℝ) (x : X)
    (hf : ∀ y : X, f (r • y) = r • f y) :
    compactActionAverage G f (r • x) = r • compactActionAverage G f x := by
  simp only [compactActionAverage_apply, ← integral_smul]
  congr 1
  funext a
  rw [smul_comm a r x, hf, smul_comm a⁻¹ r (f (a • x))]

/-- The equivariant prescribed-selection application of Theorem 3.2″.
Invariance of the fibers is stated as transport of membership, which
applied also to the inverse gives equality of transported fibers. -/
theorem exists_equivariant_selection_extend [ParacompactSpace X] [T2Space X]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hact : ∀ (a : G) ⦃x : X⦄ ⦃y : E⦄, y ∈ F x → a • y ∈ F (a • x))
    {A : Set X} (hA : IsClosed A) (hAact : ∀ (a : G) ⦃x : X⦄, x ∈ A → a • x ∈ A)
    {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val)
    (hgact : ∀ (a : G) (x : A), g ⟨a • x.val, hAact a x.property⟩ = a • g x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ (∀ (a : G) (x : X), f (a • x) = a • f x) ∧
      f.restrict A = g := by
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend_frechet hF hne hclosed hconv hA hg
  refine ⟨compactActionAverage G f, fun x ↦ ?_, compactActionAverage_smul f, ?_⟩
  · refine compactActionAverage_mem f x (hclosed x) (hconv x) fun a ↦ ?_
    simpa only [inv_smul_smul] using hact a⁻¹ (hf (a • x))
  · have hagree (x : A) : f x.val = g x := DFunLike.congr_fun hfg x
    apply ContinuousMap.ext
    intro x
    change compactActionAverage G f x.val = g x
    rw [compactActionAverage_eq_of_equivariant_at f x.val, hagree x]
    intro a
    rw [hagree ⟨a • x.val, hAact a x.property⟩, hgact, hagree x]

end Averaging

end UWCommons.MichaelSelections
