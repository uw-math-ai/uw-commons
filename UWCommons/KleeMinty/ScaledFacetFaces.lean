module

public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.ScaledFacets

/-! # Faces given by scaled facet variables -/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

omit [IsStrictOrderedRing K] in
/-- Intersecting the zero set of a scaled variable with the cube gives its bound face. -/
theorem scaledFacetVariable_zero_face (j : Fin n × Bool) (hw : w j.1 ≠ 0) :
    {x ∈ feasibleSet ε n | scaledFacetVariable ε w (facetIndex n j) x = 0} = singleBoundFace ε j := by
  rcases j with ⟨i, b⟩
  ext x
  rw [mem_ofPred_eq, mem_singleBoundFace_iff, scaledFacetVariable_eq_zero_iff _ _ _ hw]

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
