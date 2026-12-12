module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
public import UWCommons.KleeMinty.ConvexGeometry.Facet
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronFace

/-!
# Affine facet variables of a simple polytope

This is the presentation used in Klee and Minty, *How Good Is the Simplex
Algorithm?*, §7, pp. 170–171. The nonbasic facet variables at each vertex
give a system of affine coordinates.
-/

public section

open Set UWCommons.KleeMinty.ConvexGeometry

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {P : Set E} {facetVar : ι → E →ᵃ[K] K}

/-- A full-dimensional simple region with one affine inequality for each facet.
The presentation can be specified independently of an objective or path. -/
structure SimplexPresentation {d m : ℕ} (P : Set (Fin d → K))
    (facetVar : Fin m → (Fin d → K) →ᵃ[K] K) : Prop where
  full_dimensional : affineSpan K P = ⊤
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

/-- Zero sets identify the facet indices with the geometric facets. -/
noncomputable def SimplexPresentation.facetEquiv (hQ : SimplexPresentation Q v) :
    Fin m ≃ {F : Set (Fin d → K) // IsFacetOf K Q F} := by
  let facet (u : Fin m) : Set (Fin d → K) := {p ∈ Q | v u p = 0}
  refine Equiv.ofBijective (fun u => ⟨facet u, hQ.variable_isFacet u⟩) ⟨?_, ?_⟩
  · intro i j hij
    obtain ⟨k, _, hk⟩ := (hQ.facet_variables (facet i)).mp (hQ.variable_isFacet i)
    exact (hk i rfl).trans (hk j (congrArg Subtype.val hij)).symm
  · intro F
    obtain ⟨u, hu, _⟩ := (hQ.facet_variables F).mp F.2
    exact ⟨u, Subtype.ext hu.symm⟩

@[simp] theorem SimplexPresentation.facetEquiv_apply_val (hQ : SimplexPresentation Q v)
    (u : Fin m) : (hQ.facetEquiv u).val = {p ∈ Q | v u p = 0} := by
  unfold SimplexPresentation.facetEquiv
  rfl

/-- A presentation indexed by `Fin m` has exactly `m` facets. -/
theorem SimplexPresentation.facets (hQ : SimplexPresentation Q v) :
    Nat.card {F : Set (Fin d → K) // IsFacetOf K Q F} = m :=
  (Nat.card_congr hQ.facetEquiv.symm).trans (Nat.card_fin m)

/-- Each vertex of a simple presentation has exactly `d` vanishing variables. -/
theorem SimplexPresentation.ncard_vanishing (hQ : SimplexPresentation Q v)
    {a : Fin d → K} (ha : a ∈ Q.extremePoints K) :
    {u : Fin m | v u a = 0}.ncard = d := by
  let e := hQ.facetEquiv
  have hval (u : Fin m) : (e u).val = {p ∈ Q | v u p = 0} := hQ.facetEquiv_apply_val u
  have hmem (u : Fin m) : v u a = 0 ↔ a ∈ (e u).val := by
    rw [hval]
    exact ⟨fun hu => ⟨ha.1, hu⟩, And.right⟩
  let e' : {u : Fin m // v u a = 0} ≃ {F : Set (Fin d → K) // IsFacetOf K Q F ∧ a ∈ F} :=
    (e.subtypeEquiv (q := fun F => a ∈ F.val) hmem).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsFacetOf K Q) (fun F => a ∈ F))
  change Nat.card {u : Fin m // v u a = 0} = d
  exact (Nat.card_congr e').trans (hQ.simple a ha)

/-- The active facet sets inject the vertices into the `d`-element subsets
of the facet index type. This bound applies to the whole vertex set. -/
theorem SimplexPresentation.finite_extremePoints_and_ncard_le_choose (hQ : SimplexPresentation Q v) :
    (Q.extremePoints K).Finite ∧ (Q.extremePoints K).ncard ≤ m.choose d := by
  classical
  let active (x : Fin d → K) := {u : Fin m | v u x = 0}
  have hinj : Set.InjOn active (Q.extremePoints K) := by
    intro x hx y hy hxy
    symm
    apply eq_of_extreme_of_vanishing_subset hQ.presentation hx hy.1
    intro u hu
    exact (hxy ▸ (show u ∈ active x from hu) : u ∈ active y)
  let candidates := {s ⊆ (univ : Set (Fin m)) | s.ncard = d}
  have hmaps : Set.MapsTo active (Q.extremePoints K) candidates :=
    fun _ hx => ⟨subset_univ _, hQ.ncard_vanishing hx⟩
  have hfinite : candidates.Finite := toFinite _
  refine ⟨Set.Finite.of_injOn hmaps hinj hfinite, ?_⟩
  have hcard := ncard_le_ncard_of_injOn active hmaps hinj hfinite
  dsimp only [candidates] at hcard
  rwa [ncard_powerset_ncard (finite_univ : (univ : Set (Fin m)).Finite), ncard_univ,
    Nat.card_fin] at hcard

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
  have hface : tightFace f c (TauCeti.activeSet f c z) ⊆ segment K a b := by
    exact tightFace_subset_of_mem_isExtreme (hregion ▸ hab.2)
      (openSegment_subset_segment _ _ _ hzseg)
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

/-- Klee and Minty, §7, p. 171. Two vertices are adjacent exactly when one
nonbasic variable at the first vertex becomes positive at the second.
The common zero constraints define a face. In the coordinates at the first
vertex, this face can only extend along the one changing variable. -/
theorem SimplexPresentation.segmentAdjacent_iff_existsUnique_enteringVariable
    (hQ : SimplexPresentation Q v) {a b : Fin d → K}
    (ha : a ∈ Q.extremePoints K) (hb : b ∈ Q.extremePoints K) :
    SegmentAdjacent K Q a b ↔ ∃! i, v i a = 0 ∧ 0 < v i b := by
  refine ⟨hQ.existsUnique_enteringVariable, ?_⟩
  rintro ⟨i, ⟨hiₐ, hiᵦ⟩, huniq⟩
  have hab : a ≠ b := fun h => hiᵦ.ne' (h ▸ hiₐ)
  let indices := {j : Fin m | v j a = 0 ∧ j ≠ i}
  let F := {p ∈ Q | ∀ j ∈ indices, v j p = 0}
  have haF : a ∈ F := ⟨ha.1, fun _ hj => hj.1⟩
  have hbF : b ∈ F := ⟨hb.1, fun j hj => le_antisymm
    (le_of_not_gt fun h => hj.2 (huniq j ⟨hj.1, h⟩)) ((hQ.presentation b).mp hb.1 j)⟩
  let f := fun j => (v j).linear
  let c := fun j => -v j 0
  have hregion : Q = TauCeti.polyhedron f c :=
    Set.ext fun p => (hQ.presentation p).trans (mem_affine_polyhedron_iff p).symm
  have hF : F = {p ∈ TauCeti.polyhedron f c | indices ⊆ TauCeti.activeSet f c p} := by
    ext p
    simp only [F, mem_ofPred_eq, ← hregion, Set.subset_def]
    exact and_congr_right fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => mem_affine_activeSet_iff.symm
  have hface : IsExtreme K Q F := by
    rw [hF, hregion]
    exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet indices
  have hconvex : Convex K Q := hregion.symm ▸ TauCeti.convex_polyhedron
  have hsegment : segment K a b ⊆ F := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hconvex.lineMap_mem ha.1 hb.1 ht, fun j hj => ?_⟩
    rw [AffineMap.apply_lineMap, haF.2 j hj, hbF.2 j hj]
    simp
  let L := AffineMap.pi (fun j : {j : Fin m | v j a = 0} => v j.val)
  have hL : Function.Injective L := L.linear_injective_iff.mp (hQ.activeLinear_bijective ha).1
  have hline {p q : Fin d → K} {t : K} (hp : p ∈ F) (hq : q ∈ F)
      (ht : v i q = t * v i p) : AffineMap.lineMap a p t = q := by
    apply hL
    ext j
    change v j.val (AffineMap.lineMap a p t) = v j.val q
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
      j.property, mul_zero, zero_add]
    by_cases hji : j.val = i
    · simpa only [hji] using ht.symm
    · rw [hp.2 j ⟨j.property, hji⟩, hq.2 j ⟨j.property, hji⟩, mul_zero]
  have hsubset : F ⊆ segment K a b := by
    intro p hp
    have hnonneg := (hQ.presentation p).mp hp.1 i
    have hle : v i p ≤ v i b := by
      by_contra! hgt
      have hpos := hiᵦ.trans hgt
      have heq := hline hp hbF (t := v i b / v i p) ((div_mul_cancel₀ _ hpos.ne').symm)
      have hseg : b ∈ openSegment K a p := heq ▸ lineMap_mem_openSegment K a p
        ⟨div_pos hiᵦ hpos, (div_lt_one hpos).mpr hgt⟩
      exact hab (hb.2 ha.1 hp.1 hseg)
    have heq := hline hbF hp (t := v i p / v i b) ((div_mul_cancel₀ _ hiᵦ.ne').symm)
    exact heq ▸ lineMap_mem_segment K a b ⟨div_nonneg hnonneg hiᵦ.le, (div_le_one hiᵦ).mpr hle⟩
  exact ⟨hab, Subset.antisymm hsubset hsegment ▸ hface⟩

/-- Klee and Minty, §7, p. 171. Every affine objective has a unique expansion
as its value at the vertex plus a linear combination of the nonbasic
variables there. The expansion holds on the whole ambient space. -/
theorem SimplexPresentation.existsUnique_nonbasicObjective
    (hQ : SimplexPresentation Q v) {a : Fin d → K} (ha : a ∈ Q.extremePoints K)
    (objective : (Fin d → K) →ᵃ[K] K) :
    let A := {u : Fin m // v u a = 0}
    ∃! γ : A → K, ∀ x, objective x = objective a + ∑ u : A, γ u * v u.val x := by
  classical
  let A := {u : Fin m // v u a = 0}
  let e : (Fin d → K) ≃ₗ[K] (A → K) :=
    LinearEquiv.ofBijective (LinearMap.pi fun u : A => (v u.val).linear) (hQ.activeLinear_bijective ha)
  let g := objective.linear.comp e.symm.toLinearMap
  let γ (u : A) := g (Pi.single u 1)
  have heval (x : Fin d → K) (u : A) : e (x - a) u = v u.val x := by
    change (v u.val).linear (x - a) = _
    rw [← vsub_eq_sub, (v u.val).linear_apply_vsub, vsub_eq_sub, u.property, sub_zero]
  have hsum (z : A → K) : g z = ∑ u : A, γ u * z u := by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hs : Pi.single u (z u) = z u • Pi.single u (1 : K) := by
      ext j
      by_cases h : j = u <;> simp [h, Pi.single_eq_of_ne, Pi.smul_apply]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hγ (x : Fin d → K) : objective x = objective a + ∑ u : A, γ u * v u.val x := by
    have hexpand := hsum (e (x - a))
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      heval] at hexpand
    rw [← vsub_eq_sub, objective.linear_apply_vsub, vsub_eq_sub, sub_eq_iff_eq_add,
      add_comm] at hexpand
    exact hexpand
  refine ⟨γ, hγ, fun γ' hγ' => funext fun u => ?_⟩
  let z : A → K := Pi.single u 1
  let x := e.symm z + a
  have hx (j : A) : v j.val x = z j := by
    rw [← heval, show x - a = e.symm z by simp [x], LinearEquiv.apply_symm_apply]
  have hcoeff (c : A → K) : (∑ j : A, c j * z j) = c u := by
    dsimp only [z]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · simp
  have h := add_left_cancel ((hγ' x).symm.trans (hγ x))
  change (∑ j : A, γ' j * v j.val x) = ∑ j : A, γ j * v j.val x at h
  simp_rw [hx] at h
  exact (hcoeff γ').symm.trans (h.trans (hcoeff γ))

/-- The coefficient of the unique entering variable is the objective gain
per unit increase along the edge. Its denominator is strictly positive. -/
theorem SimplexPresentation.nonbasicObjective_coeff_of_adjacent
    (hQ : SimplexPresentation Q v) {a b : Fin d → K} (hab : SegmentAdjacent K Q a b)
    (objective : (Fin d → K) →ᵃ[K] K) {γ : {u : Fin m // v u a = 0} → K}
    (hγ : ∀ x, objective x = objective a + ∑ u, γ u * v u.val x)
    {i : Fin m} (hiₐ : v i a = 0) (hiᵦ : 0 < v i b) :
    γ ⟨i, hiₐ⟩ = (objective b - objective a) / v i b := by
  classical
  obtain ⟨j, _, huniq⟩ := hQ.existsUnique_enteringVariable hab
  have hi := huniq i ⟨hiₐ, hiᵦ⟩
  let u : {u : Fin m // v u a = 0} := ⟨i, hiₐ⟩
  have hsum : (∑ w : {u : Fin m // v u a = 0}, γ w * v w.val b) = γ u * v i b := by
    rw [Finset.sum_eq_single u _ (by simp)]
    intro w _ hw
    have hzero : v w.val b = 0 := le_antisymm
      (le_of_not_gt fun h => hw (Subtype.ext ((huniq w.val ⟨w.property, h⟩).trans hi.symm)))
      ((hQ.presentation b).mp hab.mem_extremePoints.2.1 w.val)
    rw [hzero, mul_zero]
  rw [hγ b, hsum, add_sub_cancel_left, mul_div_cancel_right₀ _ hiᵦ.ne']

end SimplePresentation

end UWCommons.KleeMinty
