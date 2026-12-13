module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import UWCommons.KleeMinty.DeformedCube
import UWCommons.KleeMinty.Hull

/-! # The deformed cube as a real polytope -/

public section

namespace UWCommons.KleeMinty.DeformedCube

/-- The real feasible region is the convex hull of finitely many endpoint points. -/
theorem isPolytope_feasibleSet {n : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Convex.IsPolytope (feasibleSet ε n) := by
  classical
  let h := Set.finite_range (endpointPointOver ε (n := n))
  refine ⟨h.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, feasibleSet_eq_convexHull_endpointPoints hε₀ hε.le]

end UWCommons.KleeMinty.DeformedCube
