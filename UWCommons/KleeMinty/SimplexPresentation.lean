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

open Set UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E ι : Type*} [AddCommGroup E] [Module K E]
variable {P : Set E} {facetVar : ι → E →ᵃ[K] K}

/-- A full-dimensional simple region with one affine inequality for each facet.
The presentation can be specified independently of an objective or path. -/
structure SimplexPresentation [Module.Finite K E] [Finite ι] (P : Set E)
    (facetVar : ι → E →ᵃ[K] K) : Prop where
  full_dimensional : affineSpan K P = ⊤
  simple : ∀ x ∈ P.extremePoints K,
    Nat.card {F : Set E // IsFacetOf K P F ∧ x ∈ F} = Module.finrank K E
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

private theorem eq_affine_polyhedron
    (hP : ∀ x, x ∈ P ↔ ∀ u, 0 ≤ facetVar u x) :
    P = TauCeti.polyhedron (fun u => (facetVar u).linear) (fun u => -facetVar u 0) :=
  Set.ext fun z => (hP z).trans (mem_affine_polyhedron_iff z).symm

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
  have hregion := eq_affine_polyhedron hP
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_activeSet_subset
    (hregion ▸ hx.1) (fun u hu => mem_affine_activeSet_iff.mpr (hxy u (mem_affine_activeSet_iff.mp hu)))
  exact hx.2 hy (hregion.symm ▸ hz) hseg

section SimplePresentation

variable [Module.Finite K E] [Finite ι]

/-- Zero sets identify the facet indices with the geometric facets. -/
noncomputable def SimplexPresentation.facetEquiv (hP : SimplexPresentation P facetVar) :
    ι ≃ {F : Set (E) // IsFacetOf K P F} := by
  let facet (u : ι) : Set (E) := {p ∈ P | facetVar u p = 0}
  refine Equiv.ofBijective (fun u => ⟨facet u, hP.variable_isFacet u⟩) ⟨?_, ?_⟩
  · intro i j hij
    obtain ⟨k, _, hk⟩ := (hP.facet_variables (facet i)).mp (hP.variable_isFacet i)
    exact (hk i rfl).trans (hk j (congrArg Subtype.val hij)).symm
  · intro F
    obtain ⟨u, hu, _⟩ := (hP.facet_variables F).mp F.2
    exact ⟨u, Subtype.ext hu.symm⟩

@[simp] theorem SimplexPresentation.facetEquiv_apply_val (hP : SimplexPresentation P facetVar)
    (u : ι) : (hP.facetEquiv u).val = {p ∈ P | facetVar u p = 0} := by
  unfold SimplexPresentation.facetEquiv
  rfl

/-- The number of facets equals the number of labels. -/
theorem SimplexPresentation.facets (hP : SimplexPresentation P facetVar) :
    Nat.card {F : Set (E) // IsFacetOf K P F} = Nat.card ι :=
  Nat.card_congr hP.facetEquiv.symm

/-- Each vertex of a simple presentation has exactly `d` vanishing variables. -/
theorem SimplexPresentation.ncard_vanishing (hP : SimplexPresentation P facetVar)
    {a : E} (ha : a ∈ P.extremePoints K) :
    {u : ι | facetVar u a = 0}.ncard = Module.finrank K E := by
  let e := hP.facetEquiv
  have hval (u : ι) : (e u).val = {p ∈ P | facetVar u p = 0} := hP.facetEquiv_apply_val u
  have hmem (u : ι) : facetVar u a = 0 ↔ a ∈ (e u).val := by
    rw [hval]
    exact ⟨fun hu => ⟨ha.1, hu⟩, And.right⟩
  let e' : {u : ι // facetVar u a = 0} ≃ {F : Set (E) // IsFacetOf K P F ∧ a ∈ F} :=
    (e.subtypeEquiv (q := fun F => a ∈ F.val) hmem).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsFacetOf K P) (fun F => a ∈ F))
  change Nat.card {u : ι // facetVar u a = 0} = Module.finrank K E
  exact (Nat.card_congr e').trans (hP.simple a ha)

/-- The active facet sets inject the vertices into the `d`-element subsets
of the facet index type. This bound applies to the whole vertex set. -/
theorem SimplexPresentation.finite_extremePoints_and_ncard_le_choose (hP : SimplexPresentation P facetVar) :
    (P.extremePoints K).Finite ∧ (P.extremePoints K).ncard ≤ (Nat.card ι).choose (Module.finrank K E) := by
  classical
  let active (x : E) := {u : ι | facetVar u x = 0}
  have hinj : Set.InjOn active (P.extremePoints K) := by
    intro x hx y hy hxy
    symm
    apply eq_of_extreme_of_vanishing_subset hP.presentation hx hy.1
    intro u hu
    exact (hxy ▸ (show u ∈ active x from hu) : u ∈ active y)
  let candidates := {s ⊆ (univ : Set (ι)) | s.ncard = Module.finrank K E}
  have hmaps : Set.MapsTo active (P.extremePoints K) candidates :=
    fun _ hx => ⟨subset_univ _, hP.ncard_vanishing hx⟩
  have hfinite : candidates.Finite := toFinite _
  refine ⟨Set.Finite.of_injOn hmaps hinj hfinite, ?_⟩
  have hcard := ncard_le_ncard_of_injOn active hmaps hinj hfinite
  dsimp only [candidates] at hcard
  rwa [ncard_powerset_ncard (finite_univ : (univ : Set (ι)).Finite), ncard_univ] at hcard

/-- At a simple vertex the linear parts of its vanishing facet variables give
linear coordinates on the ambient space. -/
theorem SimplexPresentation.activeLinear_bijective (hP : SimplexPresentation P facetVar)
    {a : E} (ha : a ∈ P.extremePoints K) :
    Function.Bijective (LinearMap.pi fun u : {u : ι | facetVar u a = 0} => (facetVar u).linear) := by
  classical
  let A := {u : ι | facetVar u a = 0}
  let L : (E) →ₗ[K] (A → K) := LinearMap.pi fun u => (facetVar u).linear
  have hregion := eq_affine_polyhedron hP.presentation
  have hvert := TauCeti.mem_extremePoints_polyhedron_iff.mp (hregion ▸ ha)
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro w hw
    exact hvert.2 w fun u hu => congr_fun (LinearMap.mem_ker.mp hw)
      ⟨u, mem_affine_activeSet_iff.mp hu⟩)
  let : Fintype A := Fintype.ofFinite _
  have hdim : Module.finrank K (E) = Module.finrank K (A → K) := by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (hP.ncard_vanishing ha).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The facet variables embed a presented region as the intersection of the
nonnegative orthant with a `d`-dimensional affine subspace. The embedding
keeps the units of the variables used in the gradient comparisons. -/
theorem SimplexPresentation.standardForm (hP : SimplexPresentation P facetVar)
    {a : E} (ha : a ∈ P.extremePoints K) :
    let lift := AffineMap.pi facetVar
    Function.Injective lift ∧ Module.finrank K lift.range.direction = Module.finrank K E ∧
      lift '' P = {p ∈ lift.range | 0 ≤ p} := by
  let lift := AffineMap.pi facetVar
  have hlinear : Function.Injective lift.linear := by
    intro x y hxy
    apply (hP.activeLinear_bijective ha).1
    exact funext fun i => congr_fun hxy i.val
  refine ⟨lift.linear_injective_iff.mp hlinear, ?_, ?_⟩
  · rw [lift.direction_range_eq_range_linear, LinearMap.finrank_range_of_inj hlinear]
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨lift.mem_range_self x, (hP.presentation x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hP.presentation x).mpr hx, rfl⟩

/-- Along an edge out of a simple vertex exactly one vanishing facet variable
becomes positive. For uniqueness, a direction changing only one candidate
would lie in the line of the edge, so it must change the other candidate too. -/
theorem SimplexPresentation.existsUnique_enteringVariable (hP : SimplexPresentation P facetVar)
    {a b : E} (hab : SegmentAdjacent K P a b) :
    ∃! u, facetVar u a = 0 ∧ 0 < facetVar u b := by
  classical
  have ha := hab.mem_extremePoints.1
  have hb := hab.mem_extremePoints.2.1
  obtain ⟨i, hiₐ, hiᵦ⟩ : ∃ i, facetVar i a = 0 ∧ 0 < facetVar i b := by
    by_contra! hnone
    exact hab.1.symm (eq_of_extreme_of_vanishing_subset hP.presentation ha hb fun u hu =>
      le_antisymm (hnone u hu) (hP.presentation b |>.mp hb u))
  refine ⟨i, ⟨hiₐ, hiᵦ⟩, fun j ⟨hjₐ, hjᵦ⟩ => ?_⟩
  by_contra hji
  let i' : {u : ι | facetVar u a = 0} := ⟨i, hiₐ⟩
  let j' : {u : ι | facetVar u a = 0} := ⟨j, hjₐ⟩
  let g := Function.update (fun _ : {u : ι | facetVar u a = 0} => (0 : K)) i' 1
  obtain ⟨w, hw⟩ := (hP.activeLinear_bijective ha).2 g
  have heval (u : {u : ι | facetVar u a = 0}) : (facetVar u).linear w = g u := congr_fun hw u
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let z := midpoint K a b
  let f := fun u => (facetVar u).linear
  let c := fun u => -facetVar u 0
  have hregion : P = TauCeti.polyhedron f c :=
    eq_affine_polyhedron hP.presentation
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
    exact hiᵦ.ne' (congrArg (fun k => facetVar k b) (congrArg Subtype.val heq) ▸ mem_affine_activeSet_iff.mp huᵦ)
  have hface : tightFace f c (TauCeti.activeSet f c z) ⊆ segment K a b := by
    exact tightFace_subset_of_mem_isExtreme (hregion ▸ hab.2)
      (openSegment_subset_segment _ _ _ hzseg)
  have hdir := AffineSubspace.direction_le (affineSpan_mono K hface)
  rw [affineSpan_polyhedron_inter_activeSet hz, AffineSubspace.direction_mk',
    ← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair] at hdir
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir hwactive)
  have hdiff (u : ι) : (facetVar u).linear (a -ᵥ b) = facetVar u a - facetVar u b := (facetVar u).linear_apply_vsub a b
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
    (hP : SimplexPresentation P facetVar) {a b : E}
    (ha : a ∈ P.extremePoints K) (hb : b ∈ P.extremePoints K) :
    SegmentAdjacent K P a b ↔ ∃! i, facetVar i a = 0 ∧ 0 < facetVar i b := by
  refine ⟨hP.existsUnique_enteringVariable, ?_⟩
  rintro ⟨i, ⟨hiₐ, hiᵦ⟩, huniq⟩
  have hab : a ≠ b := fun h => hiᵦ.ne' (h ▸ hiₐ)
  let indices := {j : ι | facetVar j a = 0 ∧ j ≠ i}
  let F := {p ∈ P | ∀ j ∈ indices, facetVar j p = 0}
  have haF : a ∈ F := ⟨ha.1, fun _ hj => hj.1⟩
  have hbF : b ∈ F := ⟨hb.1, fun j hj => le_antisymm
    (le_of_not_gt fun h => hj.2 (huniq j ⟨hj.1, h⟩)) ((hP.presentation b).mp hb.1 j)⟩
  let f := fun j => (facetVar j).linear
  let c := fun j => -facetVar j 0
  have hregion : P = TauCeti.polyhedron f c :=
    eq_affine_polyhedron hP.presentation
  have hF : F = {p ∈ TauCeti.polyhedron f c | indices ⊆ TauCeti.activeSet f c p} := by
    ext p
    simp only [F, mem_ofPred_eq, ← hregion, Set.subset_def]
    exact and_congr_right fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => mem_affine_activeSet_iff.symm
  have hface : IsExtreme K P F := by
    rw [hF, hregion]
    exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet indices
  have hconvex : Convex K P := hregion.symm ▸ TauCeti.convex_polyhedron
  have hsegment : segment K a b ⊆ F := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hconvex.lineMap_mem ha.1 hb.1 ht, fun j hj => ?_⟩
    rw [AffineMap.apply_lineMap, haF.2 j hj, hbF.2 j hj]
    simp
  let L := AffineMap.pi (fun j : {j : ι | facetVar j a = 0} => facetVar j.val)
  have hL : Function.Injective L := L.linear_injective_iff.mp (hP.activeLinear_bijective ha).1
  have hline {p q : E} {t : K} (hp : p ∈ F) (hq : q ∈ F)
      (ht : facetVar i q = t * facetVar i p) : AffineMap.lineMap a p t = q := by
    apply hL
    ext j
    change facetVar j.val (AffineMap.lineMap a p t) = facetVar j.val q
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
      j.property, mul_zero, zero_add]
    by_cases hji : j.val = i
    · simpa only [hji] using ht.symm
    · rw [hp.2 j ⟨j.property, hji⟩, hq.2 j ⟨j.property, hji⟩, mul_zero]
  have hsubset : F ⊆ segment K a b := by
    intro p hp
    have hnonneg := (hP.presentation p).mp hp.1 i
    have hle : facetVar i p ≤ facetVar i b := by
      by_contra! hgt
      have hpos := hiᵦ.trans hgt
      have heq := hline hp hbF (t := facetVar i b / facetVar i p) ((div_mul_cancel₀ _ hpos.ne').symm)
      have hseg : b ∈ openSegment K a p := heq ▸ lineMap_mem_openSegment K a p
        ⟨div_pos hiᵦ hpos, (div_lt_one hpos).mpr hgt⟩
      exact hab (hb.2 ha.1 hp.1 hseg)
    have heq := hline hbF hp (t := facetVar i p / facetVar i b) ((div_mul_cancel₀ _ hiᵦ.ne').symm)
    exact heq ▸ lineMap_mem_segment K a b ⟨div_nonneg hnonneg hiᵦ.le, (div_le_one hiᵦ).mpr hle⟩
  exact ⟨hab, Subset.antisymm hsubset hsegment ▸ hface⟩

section Objective

variable [Fintype ι]

/-- Klee and Minty, §7, p. 171. Every affine objective has a unique expansion
as its value at the vertex plus a linear combination of the nonbasic
variables there. The expansion holds on the whole ambient space. -/
theorem SimplexPresentation.existsUnique_nonbasicObjective
    (hP : SimplexPresentation P facetVar) {a : E} (ha : a ∈ P.extremePoints K)
    (objective : (E) →ᵃ[K] K) :
    let A := {u : ι // facetVar u a = 0}
    ∃! γ : A → K, ∀ x, objective x = objective a + ∑ u : A, γ u * facetVar u.val x := by
  classical
  let A := {u : ι // facetVar u a = 0}
  let e : (E) ≃ₗ[K] (A → K) :=
    LinearEquiv.ofBijective (LinearMap.pi fun u : A => (facetVar u.val).linear) (hP.activeLinear_bijective ha)
  let g := objective.linear.comp e.symm.toLinearMap
  let γ (u : A) := g (Pi.single u 1)
  have heval (x : E) (u : A) : e (x - a) u = facetVar u.val x := by
    change (facetVar u.val).linear (x - a) = _
    rw [← vsub_eq_sub, (facetVar u.val).linear_apply_vsub, vsub_eq_sub, u.property, sub_zero]
  have hsum (z : A → K) : g z = ∑ u : A, γ u * z u := by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hs : Pi.single u (z u) = z u • Pi.single u (1 : K) := by
      ext j
      by_cases h : j = u <;> simp [h, Pi.single_eq_of_ne, Pi.smul_apply]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hγ (x : E) : objective x = objective a + ∑ u : A, γ u * facetVar u.val x := by
    have hexpand := hsum (e (x - a))
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      heval] at hexpand
    rw [← vsub_eq_sub, objective.linear_apply_vsub, vsub_eq_sub, sub_eq_iff_eq_add,
      add_comm] at hexpand
    exact hexpand
  refine ⟨γ, hγ, fun γ' hγ' => funext fun u => ?_⟩
  let z : A → K := Pi.single u 1
  let x := e.symm z + a
  have hx (j : A) : facetVar j.val x = z j := by
    rw [← heval, show x - a = e.symm z by simp [x], LinearEquiv.apply_symm_apply]
  have hcoeff (c : A → K) : (∑ j : A, c j * z j) = c u := by
    dsimp only [z]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · simp
  have h := add_left_cancel ((hγ' x).symm.trans (hγ x))
  change (∑ j : A, γ' j * facetVar j.val x) = ∑ j : A, γ j * facetVar j.val x at h
  simp_rw [hx] at h
  exact (hcoeff γ').symm.trans (h.trans (hcoeff γ))

/-- The coefficient of the unique entering variable is the objective gain
per unit increase along the edge. Its denominator is strictly positive. -/
theorem SimplexPresentation.nonbasicObjective_coeff_of_adjacent
    (hP : SimplexPresentation P facetVar) {a b : E} (hab : SegmentAdjacent K P a b)
    (objective : (E) →ᵃ[K] K) {γ : {u : ι // facetVar u a = 0} → K}
    (hγ : ∀ x, objective x = objective a + ∑ u, γ u * facetVar u.val x)
    {i : ι} (hiₐ : facetVar i a = 0) (hiᵦ : 0 < facetVar i b) :
    γ ⟨i, hiₐ⟩ = (objective b - objective a) / facetVar i b := by
  classical
  obtain ⟨j, _, huniq⟩ := hP.existsUnique_enteringVariable hab
  have hi := huniq i ⟨hiₐ, hiᵦ⟩
  let u : {u : ι // facetVar u a = 0} := ⟨i, hiₐ⟩
  have hsum : (∑ w : {u : ι // facetVar u a = 0}, γ w * facetVar w.val b) = γ u * facetVar i b := by
    rw [Finset.sum_eq_single u _ (by simp)]
    intro w _ hw
    have hzero : facetVar w.val b = 0 := le_antisymm
      (le_of_not_gt fun h => hw (Subtype.ext ((huniq w.val ⟨w.property, h⟩).trans hi.symm)))
      ((hP.presentation b).mp hab.mem_extremePoints.2.1 w.val)
    rw [hzero, mul_zero]
  rw [hγ b, hsum, add_sub_cancel_left, mul_div_cancel_right₀ _ hiᵦ.ne']

end Objective

end SimplePresentation

end UWCommons.KleeMinty
