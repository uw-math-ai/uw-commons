module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
public import UWCommons.KleeMinty.ConvexGeometry.Facet
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan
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

private theorem mem_affine_polyhedron_iff (z : E) :
    z ∈ TauCeti.polyhedron (fun u => (facetVar u).linear) (fun u => -facetVar u 0) ↔
      ∀ u, 0 ≤ facetVar u z := by
  rw [TauCeti.mem_polyhedron]
  refine forall_congr' fun u => ?_
  rw [show (facetVar u).linear z = facetVar u z - facetVar u 0 by
    simpa only [vsub_eq_sub, sub_zero] using (facetVar u).linear_apply_vsub z 0,
    le_sub_iff_add_le, neg_add_cancel]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mem_affine_activeSet_iff {z : E} {u : ι} :
    u ∈ TauCeti.activeSet (fun u => (facetVar u).linear) (fun u => -facetVar u 0) z ↔
      facetVar u z = 0 := by
  rw [TauCeti.mem_activeSet, show (facetVar u).linear z = facetVar u z - facetVar u 0 by
    simpa only [vsub_eq_sub, sub_zero] using (facetVar u).linear_apply_vsub z 0,
    sub_eq_iff_eq_add, neg_add_cancel]

/-- The vanishing inequalities at a vertex determine that vertex. If another
feasible point satisfies the same equalities, a short extrapolation would put
the vertex strictly between two feasible points. -/
theorem eq_of_extreme_of_vanishing_subset [Finite ι]
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x)
    {x y : E} (hx : x ∈ P.extremePoints K) (hy : y ∈ P)
    (hxy : ∀ u, facetVar u x = 0 → facetVar u y = 0) : y = x := by
  have hregion : P = TauCeti.polyhedron (fun u => (facetVar u).linear) (fun u => -facetVar u 0) :=
    Set.ext fun z => (hP z).trans (mem_affine_polyhedron_iff z).symm
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_activeSet_subset
    (hregion ▸ hx.1) (fun u hu => mem_affine_activeSet_iff.mpr (hxy u (mem_affine_activeSet_iff.mp hu)))
  exact hx.2 hy (hregion.symm ▸ hz) hseg

section SimplePresentation

variable {d m : ℕ} {Q : Set (Fin d → K)} {v : Fin m → (Fin d → K) →ᵃ[K] K}

/-- Each vertex of a simple presentation has exactly `d` vanishing variables. -/
theorem SimplexPresentation.ncard_vanishing (hQ : SimplexPresentation Q v)
    {a : Fin d → K} (ha : a ∈ Q.extremePoints K) :
    {u : Fin m | v u a = 0}.ncard = d := by
  classical
  let facet (u : Fin m) : Set (Fin d → K) := {p ∈ Q | v u p = 0}
  let e : Fin m ≃ {F : Set (Fin d → K) // IsFacetOf K Q F} :=
    Equiv.ofBijective (fun u => ⟨facet u, hQ.variable_isFacet u⟩) (by
      constructor
      · intro i j hij
        obtain ⟨k, _, hk⟩ := (hQ.facet_variables (facet i)).mp (hQ.variable_isFacet i)
        exact (hk i rfl).trans (hk j (congrArg Subtype.val hij)).symm
      · intro F
        obtain ⟨u, hu, _⟩ := (hQ.facet_variables F).mp F.2
        exact ⟨u, Subtype.ext hu.symm⟩)
  have hmem (u : Fin m) : v u a = 0 ↔ a ∈ (e u).val := ⟨fun hu => ⟨ha.1, hu⟩, And.right⟩
  let e' : {u : Fin m // v u a = 0} ≃ {F : Set (Fin d → K) // IsFacetOf K Q F ∧ a ∈ F} :=
    (e.subtypeEquiv (q := fun F => a ∈ F.val) hmem).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsFacetOf K Q) (fun F => a ∈ F))
  change Nat.card {u : Fin m // v u a = 0} = d
  exact (Nat.card_congr e').trans (hQ.simple a ha)

/-- At a simple vertex the linear parts of its vanishing facet variables give
linear coordinates on the ambient space. -/
theorem SimplexPresentation.activeLinear_bijective (hQ : SimplexPresentation Q v)
    {a : Fin d → K} (ha : a ∈ Q.extremePoints K) :
    Function.Bijective (LinearMap.pi fun u : {u : Fin m | v u a = 0} => (v u).linear) := by
  classical
  let A := {u : Fin m | v u a = 0}
  let L : (Fin d → K) →ₗ[K] (A → K) := LinearMap.pi fun u => (v u).linear
  have hregion : Q = TauCeti.polyhedron (fun u => (v u).linear) (fun u => -v u 0) :=
    Set.ext fun z => (hQ.presentation z).trans (mem_affine_polyhedron_iff z).symm
  have hvert := TauCeti.mem_extremePoints_polyhedron_iff.mp (hregion ▸ ha)
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro w hw
    exact hvert.2 w fun u hu => congr_fun (LinearMap.mem_ker.mp hw)
      ⟨u, mem_affine_activeSet_iff.mp hu⟩)
  let : Fintype A := Fintype.ofFinite _
  have hdim : Module.finrank K (Fin d → K) = Module.finrank K (A → K) := by
    rw [Module.finrank_fin_fun, Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (hQ.ncard_vanishing ha).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The facet variables embed a presented region as the intersection of the
nonnegative orthant with a `d`-dimensional affine subspace. The embedding
keeps the units of the variables used in the gradient comparisons. -/
theorem SimplexPresentation.standardForm (hQ : SimplexPresentation Q v)
    {a : Fin d → K} (ha : a ∈ Q.extremePoints K) :
    let lift := AffineMap.pi v
    Function.Injective lift ∧ Module.finrank K lift.range.direction = d ∧
      lift '' Q = {p ∈ lift.range | 0 ≤ p} := by
  let lift := AffineMap.pi v
  have hlinear : Function.Injective lift.linear := by
    intro x y hxy
    apply (hQ.activeLinear_bijective ha).1
    exact funext fun i => congr_fun hxy i.val
  refine ⟨lift.linear_injective_iff.mp hlinear, ?_, ?_⟩
  · rw [lift.direction_range_eq_range_linear, LinearMap.finrank_range_of_inj hlinear, Module.finrank_fin_fun]
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨lift.mem_range_self x, (hQ.presentation x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hQ.presentation x).mpr hx, rfl⟩

/-- Along an edge out of a simple vertex exactly one vanishing facet variable
becomes positive. For uniqueness, a direction changing only one candidate
would lie in the line of the edge, so it must change the other candidate too. -/
theorem SimplexPresentation.existsUnique_enteringVariable (hQ : SimplexPresentation Q v)
    {a b : Fin d → K} (hab : SegmentAdjacent K Q a b) :
    ∃! u, v u a = 0 ∧ 0 < v u b := by
  classical
  have ha := hab.mem_extremePoints.1
  have hb := hab.mem_extremePoints.2.1
  obtain ⟨i, hiₐ, hiᵦ⟩ : ∃ i, v i a = 0 ∧ 0 < v i b := by
    by_contra! hnone
    exact hab.1.symm (eq_of_extreme_of_vanishing_subset hQ.presentation ha hb fun u hu =>
      le_antisymm (hnone u hu) (hQ.presentation b |>.mp hb u))
  refine ⟨i, ⟨hiₐ, hiᵦ⟩, fun j ⟨hjₐ, hjᵦ⟩ => ?_⟩
  by_contra hji
  let i' : {u : Fin m | v u a = 0} := ⟨i, hiₐ⟩
  let j' : {u : Fin m | v u a = 0} := ⟨j, hjₐ⟩
  let g := Function.update (fun _ : {u : Fin m | v u a = 0} => (0 : K)) i' 1
  obtain ⟨w, hw⟩ := (hQ.activeLinear_bijective ha).2 g
  have heval (u : {u : Fin m | v u a = 0}) : (v u).linear w = g u := congr_fun hw u
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let z := midpoint K a b
  let f := fun u => (v u).linear
  let c := fun u => -v u 0
  have hregion : Q = TauCeti.polyhedron f c :=
    Set.ext fun p => (hQ.presentation p).trans (mem_affine_polyhedron_iff p).symm
  have ha' : a ∈ TauCeti.polyhedron f c := hregion ▸ ha.1
  have hb' : b ∈ TauCeti.polyhedron f c := hregion ▸ hb
  have hzseg : z ∈ openSegment K a b := midpoint_mem_openSegment a b
  have hz : z ∈ TauCeti.polyhedron f c := hregion ▸ hab.2.subset (openSegment_subset_segment _ _ _ hzseg)
  have hwactive : w ∈ activeDirection f (TauCeti.activeSet f c z) := by
    apply mem_activeDirection.mpr
    intro u hu
    obtain ⟨huₐ, huᵦ⟩ := TauCeti.mem_activeSet_of_mem_openSegment ha' hb' hzseg hu
    refine (heval ⟨u, mem_affine_activeSet_iff.mp huₐ⟩).trans (Function.update_of_ne ?_ _ _)
    intro heq
    exact hiᵦ.ne' (congrArg (fun k => v k b) (congrArg Subtype.val heq) ▸ mem_affine_activeSet_iff.mp huᵦ)
  have hface : {p ∈ TauCeti.polyhedron f c | TauCeti.activeSet f c z ⊆ TauCeti.activeSet f c p} ⊆
      segment K a b := by
    intro p hp
    obtain ⟨q, hq, hzpq⟩ := exists_mem_openSegment_of_activeSet_subset hz hp.2
    exact hab.2.left_mem_of_mem_openSegment (hregion.symm ▸ hp.1) (hregion.symm ▸ hq)
      (openSegment_subset_segment _ _ _ hzseg) hzpq
  have hdir := AffineSubspace.direction_le (affineSpan_mono K hface)
  rw [affineSpan_polyhedron_inter_activeSet hz, AffineSubspace.direction_mk',
    ← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair] at hdir
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir hwactive)
  have hdiff (u : Fin m) : (v u).linear (a -ᵥ b) = v u a - v u b := (v u).linear_apply_vsub a b
  have hzero := heval j'
  dsimp only [g] at hzero
  rw [Function.update_of_ne (fun h => hji (congrArg Subtype.val h)), ← ht, map_smul,
    smul_eq_mul, hdiff, hjₐ, zero_sub] at hzero
  have htzero := (mul_eq_zero.mp hzero).resolve_right (neg_ne_zero.mpr hjᵦ.ne')
  have hiw := heval i'
  dsimp only [g] at hiw
  rw [Function.update_self, ← ht, htzero, zero_smul, map_zero] at hiw
  exact zero_ne_one hiw

end SimplePresentation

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
  classical
  let active (i : Fin (length + 1)) : Set (Fin m) := {u | v u (p i) = 0}
  have hcard := ncard_le_ncard_of_injOn (s := univ) (t := {s ⊆ (univ : Set (Fin m)) | s.ncard = d})
    active (fun i _ => ⟨subset_univ _, hQ.ncard_vanishing (h.vertices i)⟩)
    (h.injective_vanishingSets hQ.presentation).injOn
  rwa [ncard_univ, Nat.card_fin, ncard_powerset_ncard (finite_univ : (univ : Set (Fin m)).Finite),
    ncard_univ, Nat.card_fin] at hcard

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
