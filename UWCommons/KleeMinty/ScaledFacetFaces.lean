module

public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.Hull
public import UWCommons.KleeMinty.ScaledFacets

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-! # Faces given by scaled facet variables -/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

/-- Intersecting the zero set of a scaled variable with the ambient polyhedron
already gives its bound face. The statement is algebraic and uses no ordered-ring
compatibility assumption. -/
theorem scaledFacetVariable_zero_face_polyhedron {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} {ε : K} {w : Fin n → K} (j : Fin n × Bool) (hw : w j.1 ≠ 0) :
    {x ∈ TauCeti.polyhedron (constraintNormal ε) constraintThreshold |
      scaledFacetVariable ε w (facetIndex n j) x = 0} = singleBoundFace ε j := by
  rcases j with ⟨i, b⟩
  ext x
  rw [mem_ofPred_eq, mem_singleBoundFace_iff_polyhedron,
    scaledFacetVariable_eq_zero_iff _ _ _ hw]

/-- Intersecting the zero set of a scaled variable with the feasible cube gives
its bound face. -/
theorem scaledFacetVariable_zero_face (j : Fin n × Bool) (hw : w j.1 ≠ 0) :
    {x ∈ feasibleSet ε n | scaledFacetVariable ε w (facetIndex n j) x = 0} = singleBoundFace ε j := by
  rcases j with ⟨i, b⟩
  ext x
  rw [mem_ofPred_eq, mem_singleBoundFace_iff, scaledFacetVariable_eq_zero_iff _ _ _ hw]

/-- The last lower and upper slacks vanish precisely on the two affine lifts
of the prefix cube, as in the construction before (31), p. 173. -/
theorem image_endpointLift_feasibleSet_eq_last_zero_face (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (b : Bool) (w : Fin (n + 1) → K) (hw : w (Fin.last n) ≠ 0) :
    endpointLift ε b '' feasibleSet ε n =
      {x ∈ feasibleSet ε (n + 1) | scaledFacetVariable ε w (facetIndex (n + 1) (Fin.last n, b)) x = 0} := by
  rw [scaledFacetVariable_zero_face _ hw]
  ext x
  rw [mem_singleBoundFace_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hinit : Fin.init (endpointLift ε b p) = p :=
      funext fun i => endpointLift_castSucc b p i
    have hlast := endpointLift_last_init (ε := ε) b (endpointLift ε b p)
    rw [hinit] at hlast
    exact ⟨mapsTo_endpointLift_feasibleSet hε₀ hε b hp, hlast⟩
  · rintro ⟨hx, hlast⟩
    refine ⟨Fin.init x, FeasibleOver.init hx, ?_⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact (endpointLift_last_init b x).trans hlast.symm
    | cast i => exact endpointLift_castSucc b _ i

/-- Every geometric facet is the zero set on the cube of exactly one scaled variable. -/
theorem isFacet_iff_existsUnique_scaledFacetVariable (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, w i ≠ 0) {F : Set (Fin n → K)} :
    IsFacet ε F ↔ ∃! u, F = {x ∈ feasibleSet ε n | scaledFacetVariable ε w u x = 0} := by
  rw [isFacet_iff_singleBoundFace hε₀ hε]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨facetIndex n j, (scaledFacetVariable_zero_face j (hw j.1)).symm, ?_⟩
    intro u hu
    obtain ⟨k, rfl⟩ := (facetIndex n).surjective u
    rw [scaledFacetVariable_zero_face k (hw k.1)] at hu
    exact congrArg (facetIndex n) (singleBoundFace_injective hε₀ hε hu.symm)
  · rintro ⟨u, hF, _⟩
    obtain ⟨j, rfl⟩ := (facetIndex n).surjective u
    exact ⟨j, hF.trans (scaledFacetVariable_zero_face j (hw j.1))⟩

end UWCommons.KleeMinty.DeformedCube
