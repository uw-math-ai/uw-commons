module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import UWCommons.KleeMinty.ConvexGeometry.Facet
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import Mathlib.Data.Fintype.Powerset
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronFace
import UWCommons.KleeMinty.PathLength

/-!
# Geometric simplex paths

The gradient of a directed edge is its objective gain divided by the
change in the unique facet variable that becomes positive. A simplex step
takes a positive maximum of these gradients. A strict step requires this
maximum to be unique. These are the simplex and unambiguous simplex rules
of Klee and Minty, *How Good Is the Simplex Algorithm?*, §7, pp. 171–172.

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

/-- An improving move to a neighbor of maximal nonbasic gradient.
Other neighbors may attain the same gradient. -/
@[expose] def IsSimplexStep (P : Set E)
    (objective : E →ᵃ[K] K) (facetVar : ι → E →ᵃ[K] K) (x z : E) : Prop :=
  let neighbor := SegmentAdjacent K P x
  let entering u y := facetVar u x = 0 ∧ 0 < facetVar u y
  let gradient u y := (objective y - objective x) / facetVar u y
  (∀ y, neighbor y → ∃! u, entering u y) ∧
    ∃ s, facetVar s x = 0 ∧ neighbor z ∧ 0 < facetVar s z ∧ 0 < gradient s z ∧
      ∀ y, neighbor y → y ≠ z → ∀ u, entering u y → gradient u y ≤ gradient s z

/-- A simplex step increases the objective even if the maximum gradient is tied. -/
theorem IsSimplexStep.objective_lt (h : IsSimplexStep P objective facetVar x z) :
    objective x < objective z := by
  obtain ⟨_, s, _, _, hpositive, hgradient, _⟩ := h
  exact sub_pos.mp ((div_pos_iff_of_pos_right hpositive).mp hgradient)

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
    (hy : IsStrictSimplexStep P objective facetVar x y) : y = z := by
  obtain ⟨_, s, hs, hzad, hsz, _, hzmax⟩ := hz
  obtain ⟨_, u, hu, hyad, huy, _, hymax⟩ := hy
  by_contra hne
  exact lt_asymm (hzmax y hyad hne u ⟨hu, huy⟩) (hymax z hzad (Ne.symm hne) s ⟨hs, hsz⟩)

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

/-- A full-dimensional simple region with one affine inequality for each facet.
The presentation can be specified independently of an objective or path. -/
structure SimplexPresentation {d m : ℕ} (P : Set (Fin d → K))
    (facetVar : Fin m → (Fin d → K) →ᵃ[K] K) : Prop where
  full_dimensional : affineSpan K P = ⊤
  facets : Nat.card {F : Set (Fin d → K) // IsFacetOf K P F} = m
  simple : ∀ x ∈ P.extremePoints K,
    Nat.card {F : Set (Fin d → K) // IsFacetOf K P F ∧ x ∈ F} = d
  presentation : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x
  variable_isFacet : ∀ u, IsFacetOf K P {x ∈ P | facetVar u x = 0}
  facet_variables : ∀ F, IsFacetOf K P F ↔ ∃! u, F = {x ∈ P | facetVar u x = 0}

/-- The vanishing inequalities at a vertex determine that vertex. If another
feasible point satisfies the same equalities, a short extrapolation would put
the vertex strictly between two feasible points. -/
theorem eq_of_extreme_of_vanishing_subset [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {x y : E} (hx : x ∈ P.extremePoints K) (hy : y ∈ P)
    (hxy : ∀ u, facetVar u x = 0 → facetVar u y = 0) : y = x := by
  let normal (u : ι) := (facetVar u).linear
  let threshold (u : ι) := -facetVar u 0
  have hnormal (u : ι) (z : E) : normal u z = facetVar u z - facetVar u 0 := by
    simpa only [vsub_eq_sub, sub_zero] using (facetVar u).linear_apply_vsub z 0
  have hregion : P = TauCeti.polyhedron normal threshold := by
    ext z
    rw [hP, TauCeti.mem_polyhedron]
    refine forall_congr' fun u => ?_
    rw [hnormal, le_sub_iff_add_le]
    change (0 ≤ facetVar u z) ↔ -facetVar u 0 + facetVar u 0 ≤ facetVar u z
    rw [neg_add_cancel]
  have hzero (u : ι) (z : E) :
      u ∈ TauCeti.activeSet normal threshold z ↔ facetVar u z = 0 := by
    rw [TauCeti.mem_activeSet, hnormal, sub_eq_iff_eq_add]
    change (facetVar u z = -facetVar u 0 + facetVar u 0) ↔ _
    rw [neg_add_cancel]
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_activeSet_subset
    (hregion ▸ hx.1) (fun u hu => (hzero u y).mpr (hxy u ((hzero u x).mp hu)))
  exact hx.2 hy (hregion.symm ▸ hz) hseg

/-- A simplex path in a region with `m` affine inequalities visits at most
`2 ^ m` vertices, since their vanishing-inequality sets are distinct. -/
theorem SimplexPath.length_succ_le_two_pow
    {m : ℕ} {facetVar : Fin m → E →ᵃ[K] K}
    (h : SimplexPath P objective facetVar path) (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    length + 1 ≤ 2 ^ m := by
  classical
  let active (i : Fin (length + 1)) : Set (Fin m) := {u | facetVar u (path i) = 0}
  have hinj : Function.Injective path := Function.Injective.of_comp h.increasing.injective
  have hactive : Function.Injective active := by
    intro i j hij
    apply hinj
    symm
    apply eq_of_extreme_of_vanishing_subset hP (h.vertices i) (h.vertices j).1
    intro u hu
    change u ∈ active i at hu
    change u ∈ active j
    rwa [← hij]
  simpa only [Fintype.card_fin, Fintype.card_set] using Fintype.card_le_of_injective active hactive

/-- A path covering the vertices of a full-dimensional simple polytope, with
one affine variable for each facet of its inequality presentation. -/
structure HamiltonianSimplexPath {d m length : ℕ} (P : Set (Fin d → K))
    (objective : (Fin d → K) →ᵃ[K] K) (facetVar : Fin m → (Fin d → K) →ᵃ[K] K)
    (path : Fin (length + 1) → Fin d → K) : Prop extends
    GeometricSimplexPath P objective facetVar path, SimplexPresentation P facetVar where
  polytope : P = convexHull K (range path)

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
