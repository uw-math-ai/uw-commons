module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.ConvexGeometry.Facet
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import UWCommons.KleeMinty.PathLength

/-!
# Geometric simplex paths

The gradient of a directed edge is its objective gain divided by the
change in the unique facet variable that becomes positive. A strict
simplex step takes the unique positive maximum of these gradients.

`HamiltonianSimplexPath` records the dimensional and simplicity hypotheses
and the affine facet presentation. Its `step` field compares neighbors whose
segments are faces. For an edge from `x` to `y` the index `u` has value zero
at `x` and positive value at `y`, so the denominator is the change
`facetVar u y`. The strict comparison certifies a unique Dantzig choice.
The `visits` theorem derives coverage of the full vertex set from the convex
hull presentation and vertex membership.
-/

public section

open Set UWCommons.KleeMinty.ConvexGeometry

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {length : ℕ} {P : Set E} {objective : E →ᵃ[K] K}
variable {facetVar : ι → E →ᵃ[K] K} {path : Fin (length + 1) → E} {x z : E}

/-- A move to a neighbor exposes exactly one previously vanishing facet variable.
The objective gain is measured per unit of this variable at the neighbor. -/
@[expose] def IsStrictSimplexStep (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K) (x z : E) : Prop :=
  let neighbor := SegmentAdjacent K P x
  let entering u y := facetVar u x = 0 ∧ 0 < facetVar u y
  let gradient u y := (objective y - objective x) / facetVar u y
  (∀ y, neighbor y → ∃! u, entering u y) ∧
    ∃ s, facetVar s x = 0 ∧ neighbor z ∧ 0 < facetVar s z ∧ 0 < gradient s z ∧
      ∀ y, neighbor y → y ≠ z → ∀ u, entering u y → gradient u y < gradient s z

/-- The objective strictly increases on a strict simplex step. -/
theorem IsStrictSimplexStep.objective_lt (h : IsStrictSimplexStep P objective facetVar x z) :
    objective x < objective z := by
  obtain ⟨_, s, _, _, hpositive, hgradient, _⟩ := h
  exact sub_pos.mp ((div_pos_iff_of_pos_right hpositive).mp hgradient)

/-- A strict simplex step determines the next vertex for the given objective
and facet variables. Both gradient comparisons use positive denominators. -/
theorem IsStrictSimplexStep.next_eq {y : E}
    (hz : IsStrictSimplexStep P objective facetVar x z)
    (hy : IsStrictSimplexStep P objective facetVar x y) : y = z := by
  obtain ⟨_, s, hs, hzad, hsz, _, hzmax⟩ := hz
  obtain ⟨_, u, hu, hyad, huy, _, hymax⟩ := hy
  by_contra hne
  exact lt_asymm (hzmax y hyad hne u ⟨hu, huy⟩) (hymax z hzad (Ne.symm hne) s ⟨hs, hsz⟩)

/-- A sequence of geometric pivots. The length counts edges, so there are
`length + 1` visits. -/
structure GeometricSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop where
  vertices : ∀ i, path i ∈ P.extremePoints K
  step : ∀ i : Fin length, IsStrictSimplexStep P objective facetVar (path i.castSucc) (path i.succ)

/-- The objective increases along the entire path. -/
theorem GeometricSimplexPath.increasing (h : GeometricSimplexPath P objective facetVar path) :
    StrictMono (objective ∘ path) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (h.step i).objective_lt

/-- A strict simplex path through a polytope with finitely many vertices
uses at most one fewer edge than there are vertices. -/
theorem GeometricSimplexPath.length_lt_ncard (h : GeometricSimplexPath P objective facetVar path)
    (hfinite : (P.extremePoints K).Finite) :
    length < (P.extremePoints K).ncard :=
  PathLength.path_length_lt_ncard hfinite h.vertices h.increasing

/-- A path covering the vertices of a full-dimensional simple polytope, with
one affine variable for each facet of its inequality presentation. -/
structure HamiltonianSimplexPath {d m length : ℕ} (P : Set (Fin d → K))
    (objective : (Fin d → K) →ᵃ[K] K) (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
    (path : Fin (length + 1) → Fin d → K) : Prop extends
    GeometricSimplexPath P objective facetVar path where
  full_dimensional : affineSpan K P = ⊤
  polytope : P = convexHull K (range path)
  facets : Nat.card {F : Set (Fin d → K) // IsFacetOf K P F} = m
  simple : ∀ x ∈ P.extremePoints K,
    Nat.card {F : Set (Fin d → K) // IsFacetOf K P F ∧ x ∈ F} = d
  presentation : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x
  facet_variables : ∀ F, IsFacetOf K P F ↔ ∃! u, F = {x ∈ P | facetVar u x = 0}

/-- Every extreme point belongs to the trajectory, since the visited points
generate the polytope and are themselves extreme. -/
theorem HamiltonianSimplexPath.visits {d m length : ℕ} {P : Set (Fin d → K)}
    {objective : (Fin d → K) →ᵃ[K] K} {facetVar : Fin m → (Fin d → K) →ᵃ[K] K}
    {path : Fin (length + 1) → Fin d → K} (h : HamiltonianSimplexPath P objective facetVar path) :
    range path = P.extremePoints K := by
  refine Subset.antisymm (range_subset_iff.mpr h.vertices) ?_
  rw [h.polytope]
  exact extremePoints_convexHull_subset

end UWCommons.KleeMinty
