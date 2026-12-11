module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.SimpleGraph.HammingSubcube
public import UWCommons.KleeMinty.Vertices
import Mathlib.Order.Minimal
import Mathlib.Tactic.NormNum
import UWCommons.KleeMinty.Parameters
import UWCommons.KleeMinty.Polyhedron

/-!
# Face lattice of the Klee–Minty cube

The ordinary cube has one nonempty face per partial assignment of its
coordinate endpoints. The same description holds after the Klee–Minty
deformation. A face is defined geometrically by convexity and the open-segment
face condition, then classified using the bound equations active throughout
it. The classification includes the entire cube, all facets, all edges and
all vertices. This gives the combinatorial equivalence of the cube and the
normalized deformed cube in Klee and Minty's §4, pp. 162–164.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- A collection of bounds that are all required to be tight, inside the feasible region. -/
@[expose] def faceByBounds (ε : ℚ) (s : Set (Fin n × Bool)) : Set (Fin n → ℚ) :=
  {x ∈ feasibleSet ε n | s ⊆ TauCeti.activeSet (constraintNormal ε) constraintThreshold x}

theorem isExtreme_faceByBounds (ε : ℚ) (s : Set (Fin n × Bool)) :
    IsExtreme ℚ (feasibleSet ε n) (faceByBounds ε s) := by
  unfold faceByBounds
  rw [feasibleSet_eq_polyhedron]
  exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet s

theorem convex_faceByBounds (ε : ℚ) (s : Set (Fin n × Bool)) : Convex ℚ (faceByBounds ε s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_feasibleSet ε n hx.1 hy.1 ha hb hab, ?_⟩
  intro j hj
  rw [TauCeti.mem_activeSet, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    TauCeti.mem_activeSet.mp (hx.2 hj), TauCeti.mem_activeSet.mp (hy.2 hj),
    ← add_mul, hab, one_mul]

/-- Each nonempty convex extreme subset is cut out by the constraints active
at a single point of that subset. -/
theorem exists_faceByBounds_eq {F : Set (Fin n → ℚ)} (hF : F.Nonempty)
    (hc : Convex ℚ F) (he : IsExtreme ℚ (feasibleSet ε n) F) :
    ∃ x ∈ F, F = faceByBounds ε (TauCeti.activeSet (constraintNormal ε) constraintThreshold x) := by
  rw [feasibleSet_eq_polyhedron] at he
  simpa only [faceByBounds, feasibleSet_eq_polyhedron] using
    UWCommons.Polyhedron.exists_eq_polyhedron_inter_activeSet hF hc he

/-- The bounds specified by a partial endpoint assignment. The value `none` leaves the
coordinate free. -/
@[expose] def specifiedBounds (a : Fin n → Option Bool) : Set (Fin n × Bool) :=
  {j | a j.1 = some j.2}

@[simp] theorem mem_specifiedBounds {a : Fin n → Option Bool} {i : Fin n} {b : Bool} :
    (i, b) ∈ specifiedBounds a ↔ a i = some b := Iff.rfl

/-- The face specified by fixing a lower or upper endpoint at each assigned coordinate. -/
@[expose] def coordinateFace (ε : ℚ) (a : Fin n → Option Bool) : Set (Fin n → ℚ) :=
  faceByBounds ε (specifiedBounds a)

theorem convex_coordinateFace (ε : ℚ) (a : Fin n → Option Bool) :
    Convex ℚ (coordinateFace ε a) := convex_faceByBounds ε _

theorem isExtreme_coordinateFace (ε : ℚ) (a : Fin n → Option Bool) :
    IsExtreme ℚ (feasibleSet ε n) (coordinateFace ε a) := isExtreme_faceByBounds ε _

/-- Record the tight bound of a point when one exists. For feasible points and
`0 ≤ ε < 1 / 2`, at most one bound is tight at each coordinate. -/
@[expose] def boundSpecification (ε : ℚ) (x : Fin n → ℚ) (i : Fin n) : Option Bool :=
  if x i = lowerBound ε i x then some false
  else if x i = 1 - lowerBound ε i x then some true else none

theorem specifiedBounds_boundSpecification (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : Feasible ε x) :
    specifiedBounds (boundSpecification ε x) =
      TauCeti.activeSet (constraintNormal ε) constraintThreshold x := by
  ext ⟨i, b⟩
  rw [mem_specifiedBounds, mem_activeSet_iff_bound]
  cases b
  · by_cases hlo : x i = lowerBound ε i x <;> simp [boundSpecification, hlo]
  · by_cases hhi : x i = 1 - lowerBound ε i x
    · have hlo := hhi.trans_ne (lowerBound_lt_upperBound hε₀ hε hx i).ne'
      rw [boundSpecification, ite_eq_right hlo, ite_eq_left hhi]
      simp [hhi]
    · simp [boundSpecification, hhi]

/-- Use the requested endpoints and use one half of the interval at each free coordinate. -/
def faceParameters (a : Fin n → Option Bool) (i : Fin n) : ℚ :=
  (a i).elim (1 / 2) endpointParameter

theorem faceParameters_mem_Icc (a : Fin n → Option Bool) (i : Fin n) :
    faceParameters a i ∈ Icc 0 1 := by
  unfold faceParameters
  cases a i with
  | none =>
    change (1 / 2 : ℚ) ∈ Icc 0 1
    norm_num
  | some b => cases b <;> simp [endpointParameter]

private theorem faceParameters_eq_endpointParameter_iff (a : Fin n → Option Bool)
    (i : Fin n) (b : Bool) : faceParameters a i = endpointParameter b ↔ a i = some b := by
  cases hi : a i with
  | none => cases b <;> simp [faceParameters, hi, endpointParameter]
  | some c => cases b <;> cases c <;> simp [faceParameters, hi, endpointParameter]

/-- A point witnessing that a coordinate face has exactly the specified common active bounds. -/
def facePoint (ε : ℚ) (a : Fin n → Option Bool) : Fin n → ℚ :=
  parameterPoint ε (faceParameters a)

theorem activeSet_facePoint (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Option Bool) :
    TauCeti.activeSet (constraintNormal ε) constraintThreshold (facePoint ε a) =
      specifiedBounds a := by
  ext ⟨i, b⟩
  rw [facePoint, mem_activeSet_parameterPoint_iff hε₀ hε (faceParameters_mem_Icc a),
    faceParameters_eq_endpointParameter_iff, mem_specifiedBounds]

theorem facePoint_mem_coordinateFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Option Bool) :
    facePoint ε a ∈ coordinateFace ε a :=
  ⟨feasible_parameterPoint hε₀ hε (faceParameters_mem_Icc a),
    (activeSet_facePoint hε₀ hε a).symm.subset⟩

/-- Inclusion of nonempty faces reverses inclusion of their specified active bounds. -/
theorem coordinateFace_subset_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Option Bool} :
    coordinateFace ε a ⊆ coordinateFace ε b ↔ specifiedBounds b ⊆ specifiedBounds a := by
  refine ⟨fun h j hj => ?_, fun h _ hx => ⟨hx.1, h.trans hx.2⟩⟩
  have hmem := h (facePoint_mem_coordinateFace hε₀ hε a)
  exact (activeSet_facePoint hε₀ hε a).subset (hmem.2 hj)

theorem specifiedBounds_injective (n : ℕ) :
    Function.Injective (specifiedBounds (n := n)) := by
  intro a b h
  funext i
  have hi (c : Bool) : a i = some c ↔ b i = some c := by
    rw [← mem_specifiedBounds, h, mem_specifiedBounds]
  cases ha : a i with
  | none =>
    cases hb : b i with
    | none => rfl
    | some c => exact ha.symm.trans ((hi c).mpr hb)
  | some c => exact ((hi c).mp ha).symm

theorem coordinateFace_injective (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Function.Injective (coordinateFace ε (n := n)) := by
  intro a b h
  apply specifiedBounds_injective n
  exact Subset.antisymm ((coordinateFace_subset_iff hε₀ hε).mp h.symm.subset)
    ((coordinateFace_subset_iff hε₀ hε).mp h.subset)

/-- **Face classification.** Each nonempty face of the deformed cube has a unique
partial endpoint assignment, and every assignment gives a convex face. -/
theorem nonempty_convex_face_iff_existsUnique (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : Set (Fin n → ℚ)) :
    (F.Nonempty ∧ Convex ℚ F ∧ IsExtreme ℚ (feasibleSet ε n) F) ↔
      ∃! a, F = coordinateFace ε a := by
  constructor
  · rintro ⟨hne, hc, he⟩
    obtain ⟨x, hx, hF⟩ := exists_faceByBounds_eq hne hc he
    have heq : F = coordinateFace ε (boundSpecification ε x) := by
      rw [coordinateFace, specifiedBounds_boundSpecification hε₀ hε (he.subset hx)]
      exact hF
    exact ⟨boundSpecification ε x, heq, fun b hb =>
      coordinateFace_injective hε₀ hε n (hb.symm.trans heq)⟩
  · rintro ⟨a, rfl, -⟩
    exact ⟨⟨facePoint ε a, facePoint_mem_coordinateFace hε₀ hε a⟩,
      convex_coordinateFace ε a, isExtreme_coordinateFace ε a⟩

/-- The endpoint vertices in a coordinate face are exactly the complete assignments
extending its partial endpoint assignment. -/
theorem endpointPoint_mem_coordinateFace_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) (b : Fin n → Bool) :
    endpointPoint ε b ∈ coordinateFace ε a ↔ ∀ i c, a i = some c → b i = c := by
  constructor
  · intro h i c hi
    exact (tight_endpointPoint_iff hε₀ hε b i c).mp (h.2 (mem_specifiedBounds.mpr hi))
  · intro h
    refine ⟨endpointPoint_feasible_of_lt_half hε₀ hε b, ?_⟩
    rintro ⟨i, c⟩ hi
    exact (tight_endpointPoint_iff hε₀ hε b i c).mpr (h i c (mem_specifiedBounds.mp hi))

/-- The vertices of each face are endpoint points whose choices extend its assignment. -/
theorem mem_extremePoints_coordinateFace_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a : Fin n → Option Bool} {x : Fin n → ℚ} :
    x ∈ (coordinateFace ε a).extremePoints ℚ ↔
      ∃ b, endpointPoint ε b = x ∧ ∀ i c, a i = some c → b i = c := by
  rw [(isExtreme_coordinateFace ε a).extremePoints_eq]
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx.2
    exact ⟨b, rfl, (endpointPoint_mem_coordinateFace_iff hε₀ hε a b).mp hx.1⟩
  · rintro ⟨b, rfl, hb⟩
    exact ⟨(endpointPoint_mem_coordinateFace_iff hε₀ hε a b).mpr hb,
      (mem_extremePoints_iff hε₀ hε).mpr ⟨b, rfl⟩⟩

/-- The nonempty faces of the cube with the order inherited from set inclusion. -/
abbrev NonemptyFace (ε : ℚ) (n : ℕ) :=
  {F : Set (Fin n → ℚ) // F.Nonempty ∧ Convex ℚ F ∧ IsExtreme ℚ (feasibleSet ε n) F}

/-- Klee and Minty, §4, pp. 162–163. The geometric face order is the order of
Hamming subcubes of the Boolean cube. -/
noncomputable def subcubeFaceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    SimpleGraph.HammingSubcube (Fin n) Bool ≃o NonemptyFace ε n where
  toEquiv := Equiv.ofBijective
    (fun a => ⟨coordinateFace ε a,
      ⟨facePoint ε a, facePoint_mem_coordinateFace hε₀ hε a⟩,
      convex_coordinateFace ε a, isExtreme_coordinateFace ε a⟩)
    ⟨fun a b h => SimpleGraph.HammingSubcube.ext (congrFun
        (coordinateFace_injective hε₀ hε n (congrArg Subtype.val h))),
      fun ⟨F, hF⟩ => by
        obtain ⟨a, ha, -⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F).mp hF
        exact ⟨⟨a⟩, Subtype.ext ha.symm⟩⟩
  map_rel_iff' {a b} := by
    change coordinateFace ε a ⊆ coordinateFace ε b ↔ a ≤ b
    rw [coordinateFace_subset_iff hε₀ hε, SimpleGraph.HammingSubcube.le_iff]
    exact ⟨fun h i c hc => mem_specifiedBounds.mp (h (mem_specifiedBounds.mpr hc)),
      fun h ⟨i, c⟩ hc => mem_specifiedBounds.mpr (h i c (mem_specifiedBounds.mp hc))⟩

@[simp] theorem subcubeFaceOrderIso_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    ((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → ℚ)) =
      coordinateFace ε a := by unfold subcubeFaceOrderIso; rfl

/-- The geometric vertices of a face are the endpoint images of the vertices
of its Hamming subcube. -/
theorem extremePoints_subcubeFace_eq (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    ((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → ℚ)).extremePoints ℚ =
      endpointPoint ε '' a.verts := by
  ext x
  rw [subcubeFaceOrderIso_apply, mem_extremePoints_coordinateFace_iff hε₀ hε]
  simp only [Set.mem_image, SimpleGraph.HammingSubcube.mem_verts_iff, and_comm]

/-- A face has exactly two choices at each free coordinate. -/
theorem ncard_extremePoints_subcubeFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    (((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → ℚ)).extremePoints ℚ).ncard = 2 ^ a.dim := by
  rw [extremePoints_subcubeFace_eq hε₀ hε, ncard_image_of_injective _
    (endpointPoint_injective_of_lt_half hε₀ hε n), ← SimpleGraph.HammingSubcube.coe_vertFinset,
    ncard_coe_finset, SimpleGraph.HammingSubcube.card_vertFinset, Fintype.card_bool]

private theorem specifiedBounds_none :
    specifiedBounds (fun _ : Fin n => none) = ∅ := by
  ext ⟨i, b⟩
  simp [specifiedBounds]

@[simp] theorem coordinateFace_none (ε : ℚ) (n : ℕ) :
    coordinateFace ε (fun _ : Fin n => none) = feasibleSet ε n := by
  ext x
  simp [coordinateFace, specifiedBounds_none, faceByBounds]

/-- A nonempty convex extreme subset is proper if it differs from the whole cube. -/
@[expose] def IsProperFace (ε : ℚ) (F : Set (Fin n → ℚ)) : Prop :=
  F.Nonempty ∧ Convex ℚ F ∧ IsExtreme ℚ (feasibleSet ε n) F ∧ F ≠ feasibleSet ε n

/-- A facet is a maximal proper face. -/
@[expose] def IsFacet (ε : ℚ) (F : Set (Fin n → ℚ)) : Prop := Maximal (IsProperFace ε) F

theorem isProperFace_coordinateFace_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a : Fin n → Option Bool} :
    IsProperFace ε (coordinateFace ε a) ↔ (specifiedBounds a).Nonempty := by
  constructor
  · intro h
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    have ha : a = fun _ => none := specifiedBounds_injective n (hempty.trans specifiedBounds_none.symm)
    exact h.2.2.2 (ha ▸ coordinateFace_none ε n)
  · intro h
    refine ⟨⟨facePoint ε a, facePoint_mem_coordinateFace hε₀ hε a⟩,
      convex_coordinateFace ε a, isExtreme_coordinateFace ε a, ?_⟩
    intro heq
    have hall : coordinateFace ε (fun _ : Fin n => none) ⊆ coordinateFace ε a := by
      rw [coordinateFace_none, heq]
    have hsub := (coordinateFace_subset_iff hε₀ hε).mp hall
    rw [specifiedBounds_none] at hsub
    obtain ⟨j, hj⟩ := h
    exact hsub hj

/-- The face on which a single lower or upper bound is tight. -/
def singleBoundFace (ε : ℚ) (j : Fin n × Bool) : Set (Fin n → ℚ) :=
  coordinateFace ε (Function.update (fun _ => none) j.1 (some j.2))

private theorem specifiedBounds_update_none (j : Fin n × Bool) :
    specifiedBounds (Function.update (fun _ => none) j.1 (some j.2)) = {j} := by
  obtain ⟨i,b⟩ := j
  ext ⟨k,c⟩
  obtain rfl | hki := eq_or_ne k i
  · simp [eq_comm]
  · simp [hki]

theorem mem_singleBoundFace_iff {x : Fin n → ℚ} {i : Fin n} {b : Bool} :
    x ∈ singleBoundFace ε (i, b) ↔ x ∈ feasibleSet ε n ∧
      x i = if b then 1 - lowerBound ε i x else lowerBound ε i x := by
  unfold singleBoundFace coordinateFace faceByBounds
  rw [specifiedBounds_update_none, mem_ofPred_eq, singleton_subset_iff,
    mem_activeSet_iff_bound]

theorem isProperFace_singleBoundFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (j : Fin n × Bool) :
    IsProperFace ε (singleBoundFace ε j) := by
  rw [singleBoundFace, isProperFace_coordinateFace_iff hε₀ hε, specifiedBounds_update_none]
  exact singleton_nonempty _

/-- The facets are exactly the faces with one specified tight bound. -/
theorem isFacet_iff_singleBoundFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {F : Set (Fin n → ℚ)} : IsFacet ε F ↔ ∃ j, F = singleBoundFace ε j := by
  constructor
  · intro h
    obtain ⟨a, rfl, -⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F).mp
      ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
    obtain ⟨j, hj⟩ := (isProperFace_coordinateFace_iff hε₀ hε).mp h.1
    refine ⟨j, h.eq_of_subset (isProperFace_singleBoundFace hε₀ hε j) ?_⟩
    rw [singleBoundFace, coordinateFace_subset_iff hε₀ hε, specifiedBounds_update_none]
    exact singleton_subset_iff.mpr hj
  · rintro ⟨j, rfl⟩
    refine ⟨isProperFace_singleBoundFace hε₀ hε j, ?_⟩
    intro F hF hsub
    obtain ⟨a, rfl, -⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F).mp
      ⟨hF.1, hF.2.1, hF.2.2.1⟩
    rw [singleBoundFace, coordinateFace_subset_iff hε₀ hε, specifiedBounds_update_none] at hsub ⊢
    obtain ⟨k, hk⟩ := (isProperFace_coordinateFace_iff hε₀ hε).mp hF
    have hkj := mem_singleton_iff.mp (hsub hk)
    exact singleton_subset_iff.mpr (hkj ▸ hk)

/-- A face is a facet exactly when its partial assignment fixes one bound. -/
theorem isFacet_coordinateFace_iff_ncard_specifiedBounds (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) : IsFacet ε (coordinateFace ε a) ↔ (specifiedBounds a).ncard = 1 := by
  rw [isFacet_iff_singleBoundFace hε₀ hε, ncard_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    have ha := coordinateFace_injective hε₀ hε n hj
    exact ⟨j, (congrArg specifiedBounds ha).trans (specifiedBounds_update_none j)⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, congrArg (coordinateFace ε) (specifiedBounds_injective n ?_)⟩
    exact hj.trans (specifiedBounds_update_none j).symm

theorem singleBoundFace_injective (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Function.Injective (singleBoundFace ε (n := n)) := by
  intro j k heq
  have hspec := (coordinateFace_subset_iff hε₀ hε).mp heq.subset
  rw [specifiedBounds_update_none, specifiedBounds_update_none] at hspec
  exact (mem_singleton_iff.mp (hspec (mem_singleton k))).symm

/-- The `2 * n` defining inequalities give `2 * n` distinct facets. -/
theorem card_facets (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (n : ℕ) :
    Nat.card {F : Set (Fin n → ℚ) // IsFacet ε F} = 2 * n := by
  classical
  let f (j : Fin n × Bool) : {F : Set (Fin n → ℚ) // IsFacet ε F} :=
    ⟨singleBoundFace ε j, (isFacet_iff_singleBoundFace hε₀ hε).mpr ⟨j, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j k h
      exact singleBoundFace_injective hε₀ hε (congrArg Subtype.val h)
    · rintro ⟨F, hF⟩
      obtain ⟨j, hj⟩ := (isFacet_iff_singleBoundFace hε₀ hε).mp hF
      exact ⟨j, Subtype.ext hj.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

/-- A vertex is in exactly one facet for each coordinate. In particular the
deformed cube is simple, in the sense of Klee and Minty's §2. -/
theorem card_facets_containing_vertex (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x : Fin n → ℚ} (hx : x ∈ (feasibleSet ε n).extremePoints ℚ) :
    Nat.card {F : Set (Fin n → ℚ) // IsFacet ε F ∧ x ∈ F} = n := by
  obtain ⟨a, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
  have hmem (i : Fin n) (c : Bool) :
      endpointPoint ε a ∈ singleBoundFace ε (i, c) ↔ a i = c := by
    rw [mem_singleBoundFace_iff, ← mem_activeSet_iff_bound,
      tight_endpointPoint_iff hε₀ hε, and_iff_right hx.1]
  let f (i : Fin n) : {F : Set (Fin n → ℚ) // IsFacet ε F ∧ endpointPoint ε a ∈ F} :=
    ⟨singleBoundFace ε (i, a i), (isFacet_iff_singleBoundFace hε₀ hε).mpr ⟨_, rfl⟩,
      (hmem i (a i)).mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact congrArg Prod.fst (singleBoundFace_injective hε₀ hε (congrArg Subtype.val h))
    · rintro ⟨F, hF, hxF⟩
      obtain ⟨⟨i, c⟩, rfl⟩ := (isFacet_iff_singleBoundFace hε₀ hε).mp hF
      obtain rfl := (hmem i c).mp hxF
      exact ⟨i, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- The ordinary cube and the deformed cube have the same face incidences. -/
theorem coordinateFace_subset_iff_undeformed (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Option Bool} :
    coordinateFace ε a ⊆ coordinateFace ε b ↔ coordinateFace 0 a ⊆ coordinateFace 0 b := by
  rw [coordinateFace_subset_iff hε₀ hε, coordinateFace_subset_iff le_rfl (by norm_num)]

/-- The feasible region is full dimensional. Starting at the point with all interval
parameters equal to one half, a sufficiently short move in any direction is feasible. -/
theorem affineSpan_feasibleSet_eq_top (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    affineSpan ℚ (feasibleSet ε n) = ⊤ := by
  let x := facePoint ε (fun _ : Fin n => none)
  have hx : x ∈ feasibleSet ε n := (facePoint_mem_coordinateFace hε₀ hε _).1
  have hactive : TauCeti.activeSet (constraintNormal ε) constraintThreshold x = ∅ :=
    (activeSet_facePoint hε₀ hε _).trans specifiedBounds_none
  have hx' : x ∈ TauCeti.polyhedron (constraintNormal ε) constraintThreshold :=
    feasibleSet_eq_polyhedron ▸ hx
  have hface : {y ∈ TauCeti.polyhedron (constraintNormal ε) constraintThreshold |
      TauCeti.activeSet (constraintNormal ε) constraintThreshold x ⊆
      TauCeti.activeSet (constraintNormal ε) constraintThreshold y} =
      TauCeti.polyhedron (constraintNormal ε) constraintThreshold := by
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [hactive]; exact empty_subset _⟩⟩
  rw [feasibleSet_eq_polyhedron, ← hface, UWCommons.Polyhedron.affineSpan_polyhedron_inter_activeSet hx',
    hactive, UWCommons.Polyhedron.activeDirection_empty, AffineSubspace.mk'_top]

end UWCommons.KleeMinty.DeformedCube
