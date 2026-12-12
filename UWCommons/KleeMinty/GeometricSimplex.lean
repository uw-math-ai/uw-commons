module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.SetTheory.Cardinal.Finite
public import UWCommons.KleeMinty.ConvexFace
import UWCommons.KleeMinty.PathLength

/-!
# Geometric simplex paths

Klee and Minty, *How Good Is the Simplex Algorithm?*, §7, pp. 171–172,
measure the gradient of an edge by dividing its objective gain by the
change in the unique facet variable that becomes positive. A strict
simplex step takes the unique positive maximum of these gradients.

`HamiltonianSimplexPath` records the dimensional and simplicity hypotheses
and the affine facet presentation. Its `step` field compares neighbors whose
segments are faces. For an edge from `x` to `y` the index `u` has value zero
at `x` and positive value at `y`, so the denominator is the change
`facetVar u y`. The strict comparison certifies a unique Dantzig choice.
The `visits` field says the trajectory covers the full vertex set.
-/

public section

open Set

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d m length : ℕ} {P : Set (Fin d → K)}
variable {objective : (Fin d → K) →ᵃ[K] K}
variable {facetVar : Fin m → (Fin d → K) →ᵃ[K] K}
variable {path : Fin (length + 1) → Fin d → K} {x z : Fin d → K}

/-- The strictly maximizing version of the geometric rule in §7. A move to a
neighbor exposes exactly one previously vanishing facet variable. The objective
gain is measured per unit of this variable at the neighbor. -/
@[expose] def IsStrictSimplexStep {d m : ℕ} (P : Set (Fin d → K))
    (objective : (Fin d → K) →ᵃ[K] K) (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
    (x z : Fin d → K) : Prop :=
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

/-- A sequence of geometric pivots. The length counts edges, so there are
`length + 1` visits. -/
structure GeometricSimplexPath {d m length : ℕ} (P : Set (Fin d → K))
    (objective : (Fin d → K) →ᵃ[K] K) (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
    (path : Fin (length + 1) → Fin d → K) : Prop where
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
    length < (P.extremePoints K).ncard := by
  let : Finite (P.extremePoints K) := hfinite
  let visit (i : Fin (length + 1)) : P.extremePoints K := ⟨path i, h.vertices i⟩
  have hmono : StrictMono ((fun q : P.extremePoints K => objective q.val) ∘ visit) := h.increasing
  simpa only [Nat.card_coe_set_eq] using path_length_lt_card hmono

/-- A path covering the vertices of a full-dimensional simple polytope, with
one affine variable for each facet of its inequality presentation. -/
structure HamiltonianSimplexPath {d m length : ℕ} (P : Set (Fin d → K))
    (objective : (Fin d → K) →ᵃ[K] K) (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
    (path : Fin (length + 1) → Fin d → K) : Prop extends
    GeometricSimplexPath P objective facetVar path where
  full_dimensional : affineSpan K P = ⊤
  polytope : P = convexHull K (range path)
  facets : Nat.card {F : Set (Fin d → K) // IsFacetOf (K := K) P F} = m
  simple : ∀ x ∈ P.extremePoints K,
    Nat.card {F : Set (Fin d → K) // IsFacetOf (K := K) P F ∧ x ∈ F} = d
  presentation : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x
  facet_variables : ∀ F, IsFacetOf (K := K) P F ↔ ∃! u, F = {x ∈ P | facetVar u x = 0}
  visits : range path = P.extremePoints K

end UWCommons.KleeMinty
