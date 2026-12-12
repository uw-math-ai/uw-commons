module

public import UWCommons.KleeMinty.SimplexPresentation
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

/-- A simplex path cannot repeat the same set of vanishing variables. -/
theorem SimplexPath.injective_vanishingSets [Finite ι]
    (h : SimplexPath P objective facetVar path) (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    Function.Injective (fun i : Fin (length + 1) => {u | facetVar u (path i) = 0}) := by
  intro i j hij
  apply Function.Injective.of_comp h.increasing.injective
  symm
  apply eq_of_extreme_of_vanishing_subset hP (h.vertices i) (h.vertices j).1
  intro u hu
  change {u | facetVar u (path i) = 0} = {u | facetVar u (path j) = 0} at hij
  change u ∈ {u | facetVar u (path i) = 0} at hu
  change u ∈ {u | facetVar u (path j) = 0}
  rwa [← hij]

/-- A simplex path in a region with `m` affine inequalities visits at most
`2 ^ m` vertices, since their vanishing-inequality sets are distinct. -/
theorem SimplexPath.length_succ_le_two_pow
    {m : ℕ} {facetVar : Fin m → E →ᵃ[K] K}
    (h : SimplexPath P objective facetVar path) (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    length + 1 ≤ 2 ^ m := by
  classical
  simpa only [Fintype.card_fin, Fintype.card_set] using
    Fintype.card_le_of_injective _ (h.injective_vanishingSets hP)

/-- With one variable per facet of a simple region, exactly `d` variables
vanish at each vertex. A simplex path thus visits at most `m.choose d` points. -/
theorem SimplexPath.length_succ_le_choose {d m : ℕ} {Q : Set (Fin d → K)}
    {objective : (Fin d → K) →ᵃ[K] K} {v : Fin m → (Fin d → K) →ᵃ[K] K}
    {p : Fin (length + 1) → Fin d → K} (h : SimplexPath Q objective v p)
    (hQ : SimplexPresentation Q v) : length + 1 ≤ m.choose d := by
  obtain ⟨hfinite, hcard⟩ := hQ.finite_extremePoints_and_ncard_le_choose
  exact (h.length_lt_ncard hfinite).trans_le hcard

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
