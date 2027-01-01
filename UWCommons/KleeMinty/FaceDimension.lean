module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import UWCommons.KleeMinty.SubcubeFaces
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import UWCommons.KleeMinty.ConvexGeometry.Polyhedron.AffineSpan
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan
import UWCommons.KleeMinty.Polytope

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Affine dimensions of the Klee–Minty faces

The face correspondence assigns the faces of
the cube to faces of the same dimension in the deformed polytope. At the
point with all free interval parameters equal to one half, the solutions to
the homogeneous active equations are precisely the directions of the affine
span. Their free coordinates are linear coordinates on that span.
-/

public section

open Set SimpleGraph UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

private abbrev faceDirection (ε : K) (a : HammingSubcube (Fin n) Bool) :
    Submodule K (Fin n → K) :=
  UWCommons.ConvexGeometry.activeDirection (constraintNormal ε) (specifiedBounds a)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mem_faceDirection_iff_coords {a : HammingSubcube (Fin n) Bool} {v : Fin n → K} :
    v ∈ faceDirection ε a ↔
      ∀ i b, a i = some b → v i = if b then -lowerBound ε i v else lowerBound ε i v := by
  rw [UWCommons.ConvexGeometry.mem_activeDirection, Prod.forall]
  refine forall_congr' fun i => forall_congr' fun b => ?_
  rw [mem_specifiedBounds]
  cases b with
  | false => simp only [constraintNormal_false_apply, sub_eq_zero, Bool.false_eq_true, ite_false]
  | true => simp only [constraintNormal_true_apply, neg_eq_zero, ite_true, eq_neg_iff_add_eq_zero]

private theorem affineSpan_coordinateFace_eq (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : HammingSubcube (Fin n) Bool) :
    affineSpan K (coordinateFace ε a) = AffineSubspace.mk' (facePoint ε a) (faceDirection ε a) := by
  have hx : facePoint ε a ∈ TauCeti.polyhedron (constraintNormal ε) constraintThreshold :=
    (feasibleSet_eq_polyhedron (ε := ε) (n := n)) ▸ (facePoint_mem_coordinateFace hε₀ hε a).1
  simpa only [activeSet_facePoint hε₀ hε a, ← feasibleSet_eq_polyhedron, coordinateFace, faceByBounds,
    faceDirection, UWCommons.ConvexGeometry.tightFace] using
    UWCommons.ConvexGeometry.affineSpan_polyhedron_inter_activeSet hx

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eq_of_free_eq {a : HammingSubcube (Fin n) Bool} {v w : Fin n → K}
    (hv : v ∈ faceDirection ε a) (hw : w ∈ faceDirection ε a)
    (hfree : ∀ i : a.freeSet, v i.val = w i.val) : v = w := by
  have step (i : Fin n) (hb : lowerBound ε i v = lowerBound ε i w) : v i = w i := by
    cases hi : a i with
    | none => exact hfree ⟨i, HammingSubcube.mem_freeSet_iff.mpr hi⟩
    | some b =>
      rw [mem_faceDirection_iff_coords.mp hv i b hi, mem_faceDirection_iff_coords.mp hw i b hi, hb]
  funext i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => exact step 0 (by simp only [lowerBound_zero])
    | succ i ih => exact step i.succ (by simp only [lowerBound_succ, ih])

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem exists_recursivePoint (f : Fin n → K → K) :
    ∃ v : Fin n → K, ∀ i, v i = f i (lowerBound ε i v) := by
  cases n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n =>
    let v : Fin (n + 1) → K := Fin.induction (f 0 0) (fun i z => f i.succ (lowerEndpointOver ε z))
    refine ⟨v, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [v, Fin.induction_zero, lowerBound_zero]
    | succ i => simp only [v, Fin.induction_succ, lowerBound_succ]

/-- Restriction to the free coordinates is a linear equivalence on the
homogeneous active equations. Each prescribed coordinate is recovered from
its predecessor using its prescribed lower or upper bound. -/
private noncomputable def faceDirectionEquiv (ε : K) (a : HammingSubcube (Fin n) Bool) :
    faceDirection ε a ≃ₗ[K] (a.freeSet → K) := by
  let restrict : faceDirection ε a →ₗ[K] (a.freeSet → K) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp (faceDirection ε a).subtype
  have heval (v : faceDirection ε a) (i : a.freeSet) : restrict v i = v.val i.val := by
    simp [restrict]
  refine LinearEquiv.ofBijective restrict ⟨?_, ?_⟩
  · intro v w h
    exact Subtype.ext (eq_of_free_eq v.2 w.2 fun i => by
      rw [← heval v i, ← heval w i, h])
  · intro g
    let step (i : Fin n) (l : K) : K :=
      if hi : a i = none then g ⟨i, HammingSubcube.mem_freeSet_iff.mpr hi⟩
      else if a i = some true then -l else l
    obtain ⟨v, hv⟩ := exists_recursivePoint (ε := ε) step
    have hmem : v ∈ faceDirection ε a := mem_faceDirection_iff_coords.mpr fun i b hi => by
      rw [hv i]
      cases b <;> simp [step, hi]
    refine ⟨⟨v, hmem⟩, funext fun i => ?_⟩
    rw [heval]
    change v i.val = g i
    rw [hv]
    simp [step, HammingSubcube.mem_freeSet_iff.mp i.2]

/-- The affine dimension of a geometric face is the number of free coordinates
of the corresponding Hamming subcube. -/
theorem finrank_direction_subcubeFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : HammingSubcube (Fin n) Bool) :
    Module.finrank K (affineSpan K (subcubeFaceOrderIso hε₀ hε a).val).direction = a.dim := by
  classical
  let : Fintype a.freeSet := Fintype.ofFinite _
  rw [subcubeFaceOrderIso_apply, affineSpan_coordinateFace_eq hε₀ hε, AffineSubspace.direction_mk',
    (faceDirectionEquiv ε a).finrank_eq, Module.finrank_pi, fintypeCard_eq_ncard, HammingSubcube.dim_def]

/-- A face of affine dimension `k` has `2 ^ k` vertices, including the
zero-dimensional faces. -/
theorem ncard_extremePoints_eq_pow_finrank (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) :
    (F.val.extremePoints K).ncard = 2 ^ Module.finrank K (affineSpan K F.val).direction := by
  obtain ⟨a, rfl⟩ := (subcubeFaceOrderIso hε₀ hε).surjective F
  rw [finrank_direction_subcubeFace hε₀ hε, ncard_extremePoints_subcubeFace hε₀ hε]

private theorem ncard_specifiedBounds_add_dim (a : HammingSubcube (Fin n) Bool) :
    (specifiedBounds a).ncard + a.dim = n := by
  have hinj : Set.InjOn Prod.fst (specifiedBounds a) := by
    rintro ⟨i, b⟩ hb ⟨j, c⟩ hc (hij : i = j)
    subst j
    have hbc := Option.some.inj ((mem_specifiedBounds.mp hb).symm.trans (mem_specifiedBounds.mp hc))
    rw [hbc]
  have himage : Prod.fst '' specifiedBounds a = a.freeSetᶜ := by
    ext i
    rw [mem_compl_iff, HammingSubcube.mem_freeSet_iff]
    constructor
    · rintro ⟨⟨j, b⟩, hj, rfl⟩
      rw [mem_specifiedBounds.mp hj]
      exact Option.some_ne_none _
    · intro hi
      cases h : a i with
      | none => exact (hi h).elim
      | some b => exact ⟨(i, b), mem_specifiedBounds.mpr h, rfl⟩
  rw [← hinj.ncard_image, himage, HammingSubcube.dim_def, ncard_compl_add_ncard, Nat.card_fin]

/-- The facets of the normalized cube are exactly its codimension-one faces.
This includes dimension zero, where there are no facets. -/
theorem isFacet_iff_finrank_direction_add_one (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) :
    IsFacet ε F.val ↔ Module.finrank K (affineSpan K F.val).direction + 1 = n := by
  obtain ⟨a, rfl⟩ := (subcubeFaceOrderIso hε₀ hε).surjective F
  rw [finrank_direction_subcubeFace hε₀ hε, subcubeFaceOrderIso_apply,
    isFacet_coordinateFace_iff_ncard_specifiedBounds hε₀ hε]
  have h := ncard_specifiedBounds_add_dim a
  omega

/-- For the deformed cube, maximal proper faces agree with geometric facets. -/
theorem isFacetOf_feasibleSet_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {F : Set (Fin n → K)} :
    ConvexGeometry.IsFacetOf K (feasibleSet ε n) F ↔ IsFacet ε F := by
  rw [ConvexGeometry.IsFacetOf, affineSpan_feasibleSet_eq_top hε₀ hε,
    AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  constructor
  · rintro ⟨hF, hdim⟩
    exact (isFacet_iff_finrank_direction_add_one hε₀ hε ⟨F, hF.1, hF.2.1, hF.2.2.1⟩).mpr hdim
  · intro h
    exact ⟨h.1, (isFacet_iff_finrank_direction_add_one hε₀ hε
      ⟨F, h.1.1, h.1.2.1, h.1.2.2.1⟩).mp h⟩

/-- The nondegenerate segment faces used to define adjacency are exactly the
one-dimensional faces. -/
theorem exists_adjacent_segment_iff_finrank_eq_one (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) :
    (∃ x y, ConvexGeometry.SegmentAdjacent K (feasibleSet ε n) x y ∧ F.val = segment K x y) ↔
      Module.finrank K (affineSpan K F.val).direction = 1 := by
  constructor
  · rintro ⟨x, y, hxy, hF⟩
    rw [hF, ← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (sub_ne_zero.mpr hxy.1)
  · intro hdim
    have hcard := ncard_extremePoints_eq_pow_finrank hε₀ hε F
    rw [hdim, pow_one] at hcard
    obtain ⟨x, y, hxy, hverts⟩ := ncard_eq_two.mp hcard
    have hF := (convexHull_extremePoints_nonemptyFace hε₀ hε F).symm
    rw [hverts, convexHull_pair] at hF
    exact ⟨x, y, ⟨hxy, hF ▸ F.2.2.2⟩, hF⟩

end UWCommons.KleeMinty.DeformedCube
