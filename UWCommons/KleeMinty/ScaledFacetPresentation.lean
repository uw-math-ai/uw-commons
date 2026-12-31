module

public import UWCommons.KleeMinty.ScaledFacetFaces
public import UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation
import UWCommons.KleeMinty.FaceDimension
import UWCommons.KleeMinty.ConvexGeometry.PolyhedronAffineSpan

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-! # The simplex presentation by scaled cube facets -/

public section

namespace UWCommons.KleeMinty

open Set DeformedCube ConvexGeometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

/-- The deformed cube has a simplex presentation for any positive coordinate
weights. Both slacks for coordinate `i` use the same weight `w i`, which
sets their units in the pivot rule. -/
theorem DeformedCube.simplexPresentation_scaledFacetVariable
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (hw : ∀ i, 0 < w i) :
    SimplexPresentation (feasibleSet ε n) (scaledFacetVariable ε w) where
  full_dimensional := affineSpan_feasibleSet_eq_top hε₀ hε
  simple x hx := by
    rw [Module.finrank_fin_fun]
    simp_rw [isFacetOf_feasibleSet_iff hε₀ hε]
    exact card_facets_containing_vertex hε₀ hε hx
  presentation x := (forall_scaledFacetVariable_nonneg_iff hw x).symm
  variable_isFacet u := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (facetIndex n).surjective u
    rw [scaledFacetVariable_zero_face (i, b) (hw i).ne',
      isFacetOf_feasibleSet_iff hε₀ hε, isFacet_iff_singleBoundFace hε₀ hε]
    exact ⟨(i, b), rfl⟩
  facet_variables _ hF :=
    (isFacet_iff_existsUnique_scaledFacetVariable hε₀ hε fun i => (hw i).ne').mp
      ((isFacetOf_feasibleSet_iff hε₀ hε).mp hF)

end UWCommons.KleeMinty
