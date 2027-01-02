module

public import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan

/-! Public compatibility import for polyhedron affine-span lemmas.
The declarations are provided by `UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan`. -/

public section

namespace UWCommons.KleeMinty

open Set
open DeformedCube

/-- Compatibility alias for full affine span of the normalized feasible set. -/
theorem affineSpan_feasibleSet_eq_top_compat {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ε : K} {n : ℕ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    affineSpan K (feasibleSet ε n) = ⊤ :=
  UWCommons.ConvexGeometry.affineSpan_feasibleSet_eq_top hε₀ hε

end UWCommons.KleeMinty
