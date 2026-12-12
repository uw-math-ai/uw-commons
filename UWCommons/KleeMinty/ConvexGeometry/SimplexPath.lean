module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import UWCommons.KleeMinty.ConvexGeometry.PathLength

/-!
# Simplex edge steps and paths

The gradient of a directed edge is its objective gain per unit of the
entering variable. Klee and Minty, *How Good Is the Simplex Algorithm?*,
§7, pp. 171–172, define the simplex rule by a maximum positive gradient
and the unambiguous rule by a strict maximum. Symmetry uses the same facet
variables in reverse, with the opposite objective.

PaperLib's `GeomHPolytope.IsSimplexStep`, in
`PaperLib.Optimization.NonlinearProgramming.ActiveSet.SimplexEquiv`,
models a transition using any improving edge direction. The predicates
below compare all edge directions in the units of the given facet variables,
as required for the height `Ξ`.
-/

public section

open Set

namespace UWCommons.ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {length : ℕ} {P : Set E} {objective : E →ᵃ[K] K}
variable {facetVar : ι → E →ᵃ[K] K} {path : Fin (length + 1) → E} {x z : E}

/-- An improving edge with a unique entering variable at each neighbor, evaluated
by a comparison of its nonbasic gradient against those of the other edges. -/
@[expose] def IsSimplexStepWith (compare : K → K → Prop) (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K) (x z : E) : Prop :=
  let neighbor := SegmentAdjacent K P x
  let entering u y := facetVar u x = 0 ∧ 0 < facetVar u y
  let gradient u y := (objective y - objective x) / facetVar u y
  (∀ y, neighbor y → ∃! u, entering u y) ∧
    ∃ s, facetVar s x = 0 ∧ neighbor z ∧ 0 < facetVar s z ∧ 0 < gradient s z ∧
      ∀ y, neighbor y → y ≠ z → ∀ u, entering u y → compare (gradient u y) (gradient s z)

/-- An improving move to a neighbor of maximal nonbasic gradient.
Other neighbors may attain the same gradient. -/
abbrev IsSimplexStep (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K) (x z : E) : Prop :=
  IsSimplexStepWith (· ≤ ·) P objective facetVar x z

/-- A simplex step increases the objective even if the maximum gradient is tied. -/
theorem IsSimplexStep.objective_lt (h : IsSimplexStep P objective facetVar x z) :
    objective x < objective z := by
  obtain ⟨_, s, _, _, hpositive, hgradient, _⟩ := h
  exact sub_pos.mp ((div_pos_iff_of_pos_right hpositive).mp hgradient)

/-- An improving move to the unique neighbor of maximal nonbasic gradient. -/
abbrev IsStrictSimplexStep (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K) (x z : E) : Prop :=
  IsSimplexStepWith (· < ·) P objective facetVar x z

/-- The unique maximum also qualifies under the rule permitting ties. -/
theorem IsStrictSimplexStep.toIsSimplexStep (h : IsStrictSimplexStep P objective facetVar x z) :
    IsSimplexStep P objective facetVar x z := by
  obtain ⟨huniq, s, hs, hz, hpos, hgradient, hmax⟩ := h
  exact ⟨huniq, s, hs, hz, hpos, hgradient, fun y hy hne u hu => (hmax y hy hne u hu).le⟩

/-- The objective strictly increases on a strict simplex step. -/
theorem IsStrictSimplexStep.objective_lt (h : IsStrictSimplexStep P objective facetVar x z) :
    objective x < objective z := h.toIsSimplexStep.objective_lt

/-- A strict simplex step determines the next vertex for the given objective
and facet variables. Both gradient comparisons use positive denominators. -/
theorem IsStrictSimplexStep.next_eq {y : E}
    (hz : IsStrictSimplexStep P objective facetVar x z)
    (hy : IsSimplexStep P objective facetVar x y) : y = z := by
  obtain ⟨_, s, hs, hzad, hsz, _, hzmax⟩ := hz
  obtain ⟨_, u, hu, hyad, huy, _, hymax⟩ := hy
  by_contra hne
  exact (not_le_of_gt (hzmax y hyad hne u ⟨hu, huy⟩)) (hymax z hzad (Ne.symm hne) s ⟨hs, hsz⟩)

/-- A simplex path in the sense of Klee and Minty, allowing ties at each pivot. -/
structure SimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop where
  vertices : ∀ i, path i ∈ P.extremePoints K
  step : ∀ i : Fin length, IsSimplexStep P objective facetVar (path i.castSucc) (path i.succ)

/-- The objective increases along the entire simplex path. -/
theorem SimplexPath.increasing (h : SimplexPath P objective facetVar path) :
    StrictMono (objective ∘ path) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (h.step i).objective_lt

/-- The number of edges of any simplex path is strictly below the vertex count. -/
theorem SimplexPath.length_lt_ncard (h : SimplexPath P objective facetVar path)
    (hfinite : (P.extremePoints K).Finite) :
    length < (P.extremePoints K).ncard :=
  PathLength.path_length_lt_ncard hfinite h.vertices h.increasing

/-- A sequence of geometric pivots. The length counts edges, so there are
`length + 1` visits. -/
structure GeometricSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop where
  vertices : ∀ i, path i ∈ P.extremePoints K
  step : ∀ i : Fin length, IsStrictSimplexStep P objective facetVar (path i.castSucc) (path i.succ)

/-- A strict simplex path satisfies the rule permitting ties. -/
theorem GeometricSimplexPath.toSimplexPath (h : GeometricSimplexPath P objective facetVar path) :
    SimplexPath P objective facetVar path :=
  ⟨h.vertices, fun i => (h.step i).toIsSimplexStep⟩

/-- The objective increases along the entire path. -/
theorem GeometricSimplexPath.increasing (h : GeometricSimplexPath P objective facetVar path) :
    StrictMono (objective ∘ path) := h.toSimplexPath.increasing

/-- A strict simplex path through a polytope with finitely many vertices
uses at most one fewer edge than there are vertices. -/
theorem GeometricSimplexPath.length_lt_ncard (h : GeometricSimplexPath P objective facetVar path)
    (hfinite : (P.extremePoints K).Finite) :
    length < (P.extremePoints K).ncard :=
  h.toSimplexPath.length_lt_ncard hfinite

/-- Klee and Minty's symmetric simplex path (§7, p. 172). The same facet
variables make the forward path strict for the objective and the reverse
path strict for its negation. -/
structure SymmetricSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop extends GeometricSimplexPath P objective facetVar path where
  reverse_step : ∀ i : Fin length,
    IsStrictSimplexStep P (-objective) facetVar (path i.succ) (path i.castSucc)

/-- The pointwise reverse-step condition says exactly that the reversed list
of vertices is an unambiguous simplex path for the negated objective. -/
theorem symmetricSimplexPath_iff :
    SymmetricSimplexPath P objective facetVar path ↔
      GeometricSimplexPath P objective facetVar path ∧
        GeometricSimplexPath P (-objective) facetVar (path ∘ Fin.rev) := by
  constructor
  · intro h
    refine ⟨h.toGeometricSimplexPath, ⟨fun i => h.vertices i.rev, fun i => ?_⟩⟩
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ] using h.reverse_step i.rev
  · rintro ⟨h, hrev⟩
    refine ⟨h, fun i => ?_⟩
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using hrev.step i.rev

end UWCommons.ConvexGeometry
