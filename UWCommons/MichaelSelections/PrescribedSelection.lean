module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Geometry.Metric.DiscreteFamily.MetricSeparation

/-!
# Extending a prescribed continuous selection

Milestone 1, “Extend a continuous selection prescribed on a closed subset,” is the
closed-subset extension corollary of Ernest Michael's continuous selection theorem in
*Continuous Selections. I*, Annals of Mathematics 63 (1956), 361–382, Theorem 3.2″.
<https://doi.org/10.2307/1969615>

PaperLib's `SetValued.michael_selection_extension` proves this by replacing the values on
the closed subset by the prescribed singletons. We state the result with Mathlib's
`LowerHemicontinuous` predicate and equality of restricted continuous maps.
-/

public section

namespace UWCommons.MichaelSelections

/-- A continuous selection of a lower hemicontinuous correspondence on a closed subset of a
paracompact Hausdorff space extends to a continuous selection on the whole space, provided
the correspondence takes nonempty closed convex values in a real Banach space. -/
theorem exists_continuous_selection_extend
    {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F)
    (hF_nonempty : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    {s : Set X} (hs : IsClosed s) {g : C(s, E)} (hg : ∀ x : s, g x ∈ F x.1) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict s = g := by
  obtain ⟨f, hfg, hf⟩ := SetValued.michael_selection_extension hs
    (PaperLib.SetValued.isLowerSemicontinuous_iff_lowerHemicontinuous.mpr hF)
    (fun x ↦ ⟨hF_nonempty x, hF_closed x, hF_convex x⟩) g.continuous hg
  refine ⟨f, hf, ContinuousMap.ext fun x ↦ ?_⟩
  simpa only [ContinuousMap.restrict_apply] using hfg x

end UWCommons.MichaelSelections
