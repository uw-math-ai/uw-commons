module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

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
  paperlib : Convex.IsSimplePolytope P

/-! The class used by Klee and Minty is the full-dimensional, facet-counted
version of PaperLib's reusable `Convex.IsSimplePolytope` predicate. -/

theorem SimpleRealPolytope.isSimplePolytope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {m : ℕ} (h : SimpleRealPolytope P m) : Convex.IsSimplePolytope P := by
  exact h.paperlib

/-- Full dimensionality turns PaperLib's intrinsic facet count into the ambient count used by
Klee and Minty's class `(d, m)`. -/
theorem SimpleRealPolytope.vertexFacetCount {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {m : ℕ} (h : SimpleRealPolytope P m) {x : E}
    (hx : x ∈ P.extremePoints ℝ) :
    Nat.card {F : Set E // Convex.IsFacet P F ∧ x ∈ F} = Module.finrank ℝ E := by
  have hspan : vectorSpan ℝ P = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E h.full_dimensional
  have hfinrank : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [hspan, finrank_top]
  simpa only [Set.ncard_ofPred, hfinrank] using h.paperlib.2 x hx

/-- Compatibility accessor for the ambient vertex-facet count in the original class API. -/
theorem SimpleRealPolytope.simple {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {m : ℕ} (h : SimpleRealPolytope P m) (x : E)
    (hx : x ∈ P.extremePoints ℝ) :
    Nat.card {F : Set E // Convex.IsFacet P F ∧ x ∈ F} = Module.finrank ℝ E :=
  h.vertexFacetCount hx

theorem SimpleRealPolytope.isSimplePolytope_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {m : ℕ} :
    SimpleRealPolytope P m ↔
      Convex.IsSimplePolytope P ∧ affineSpan ℝ P = ⊤ ∧
        Nat.card {F : Set E // Convex.IsFacet P F} = m := by
  constructor
  · intro h
    exact ⟨h.paperlib, h.full_dimensional, h.facets⟩
  · rintro ⟨hsimple, hfull, hfacets⟩
    exact ⟨hsimple.isPolytope, hfull, hfacets, hsimple⟩

end UWCommons.ConvexGeometry
