module

public import UWCommons.KleeMinty.ConvexGeometry.RealFacet

/-! # Simple real polytopes -/

public section

namespace UWCommons.ConvexGeometry

/-- A full-dimensional polytope with `m` facets is simple when the number
of facets incident to each vertex equals the ambient dimension. This gives
the class `(Module.finrank ℝ E, m)` of Klee and Minty, §2, p. 160. -/
structure SimpleRealPolytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Set E) (m : ℕ) : Prop where
  polytope : Convex.IsPolytope P
  full_dimensional : affineSpan ℝ P = ⊤
  facets : Nat.card {F : Set E // Convex.IsFacet P F} = m
  simple : ∀ x ∈ P.extremePoints ℝ,
    Nat.card {F : Set E // Convex.IsFacet P F ∧ x ∈ F} = Module.finrank ℝ E

end UWCommons.ConvexGeometry
