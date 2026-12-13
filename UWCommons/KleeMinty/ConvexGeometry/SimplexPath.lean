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
variable {compare : K → K → Prop}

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

/-- The positive gradient of a simplex step makes the objective increase. -/
theorem IsSimplexStepWith.objective_lt (h : IsSimplexStepWith compare P objective facetVar x z) :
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

/-- A strict simplex step determines the next vertex for the given objective
and facet variables. Both gradient comparisons use positive denominators. -/
theorem IsStrictSimplexStep.next_eq {y : E}
    (hz : IsStrictSimplexStep P objective facetVar x z)
    (hy : IsSimplexStep P objective facetVar x y) : y = z := by
  obtain ⟨_, s, hs, hzad, hsz, _, hzmax⟩ := hz
  obtain ⟨_, u, hu, hyad, huy, _, hymax⟩ := hy
  by_contra hne
  exact (not_le_of_gt (hzmax y hyad hne u ⟨hu, huy⟩)) (hymax z hzad (Ne.symm hne) s ⟨hs, hsz⟩)

/-- A sequence of simplex steps with a specified gradient comparison.
The length counts edges, so there are `length + 1` visits. -/
structure SimplexPathWith {length : ℕ} (compare : K → K → Prop) (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop where
  vertices : ∀ i, path i ∈ P.extremePoints K
  step : ∀ i : Fin length, IsSimplexStepWith compare P objective facetVar (path i.castSucc) (path i.succ)

/-- A simplex path in the sense of Klee and Minty, allowing ties at each pivot. -/
abbrev SimplexPath (P : Set E) (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop := SimplexPathWith (· ≤ ·) P objective facetVar path

/-- A path of unambiguous simplex pivots, with a strict maximum at each step. -/
abbrev GeometricSimplexPath (P : Set E) (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop := SimplexPathWith (· < ·) P objective facetVar path

/-- The objective increases along the entire simplex path. -/
theorem SimplexPathWith.increasing (h : SimplexPathWith compare P objective facetVar path) :
    StrictMono (objective ∘ path) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (h.step i).objective_lt

/-- The number of edges of any simplex path is strictly below the vertex count. -/
theorem SimplexPathWith.length_lt_ncard (h : SimplexPathWith compare P objective facetVar path)
    (hfinite : (P.extremePoints K).Finite) :
    length < (P.extremePoints K).ncard :=
  PathLength.path_length_lt_ncard hfinite h.vertices h.increasing

/-- A strict simplex path satisfies the rule permitting ties. -/
theorem GeometricSimplexPath.toSimplexPath (h : GeometricSimplexPath P objective facetVar path) :
    SimplexPath P objective facetVar path :=
  ⟨h.vertices, fun i => IsStrictSimplexStep.toIsSimplexStep (h.step i)⟩

/-- Once a simplex path meets a strict path ending at an objective maximum,
its remaining visits are consecutive visits of that strict path. -/
theorem GeometricSimplexPath.eq_interval (h : GeometricSimplexPath P objective facetVar path)
    (hmax : ∀ ⦃z⦄, z ∈ P → objective z ≤ objective (path (Fin.last length)))
    {m : ℕ} {q : Fin (m + 1) → E} (hq : SimplexPath P objective facetVar q)
    (start : Fin (length + 1)) (hstart : q 0 = path start) :
    ∀ i, ∃ j : Fin (length + 1), j.val = start.val + i.val ∧ q i = path j := by
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨start, by simp, hstart⟩
  | succ i ih =>
    obtain ⟨j, hj, heq⟩ := ih
    have hlt : j.val < length := by
      by_contra! hge
      have hjlast : j = Fin.last length := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hge)
      have hstep := (hq.step i).objective_lt
      rw [heq, hjlast] at hstep
      exact hstep.not_ge (hmax (hq.vertices i.succ).1)
    let k : Fin length := ⟨j, hlt⟩
    refine ⟨k.succ, ?_, ?_⟩
    · change j.val = start.val + i.val at hj
      change j.val + 1 = start.val + (i.val + 1)
      rw [hj, Nat.add_assoc]
    · have hcast : k.castSucc = j := Fin.ext rfl
      apply IsStrictSimplexStep.next_eq (h.step k)
      rw [hcast, ← heq]
      exact hq.step i

/-- Klee and Minty's symmetric simplex path (§7, p. 172). The same facet
variables make the forward path strict for the objective and the reverse
path strict for its negation. -/
structure SymmetricSimplexPath {length : ℕ} (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K)
    (path : Fin (length + 1) → E) : Prop extends
    toGeometricSimplexPath : GeometricSimplexPath P objective facetVar path where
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
