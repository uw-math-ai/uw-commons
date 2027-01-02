module

public import UWCommons.KleeMinty.ConvexGeometry.SimpleRealPolytope
public import UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Optimization.LatticeFree.Polyhedron
import UWCommons.KleeMinty.ConvexGeometry.RealFacet

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Affine facet presentations of real polytopes

Klee and Minty (§7, p. 171) describe one supporting halfspace per facet.
PaperLib constructs the irredundant presentation in real coordinates and
supplies the invariance of facets under the coordinate equivalence.
-/

public section

namespace UWCommons.ConvexGeometry

open Set Matrix Optimization.LatticeFree

/-- Transport the simplicity hypothesis of an affine facet presentation to
PaperLib's exposed faces, with one facet per presentation variable. -/
theorem SimplexPresentation.simpleRealPolytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : Set E} {v : ι → E →ᵃ[ℝ] ℝ}
    (h : SimplexPresentation P v) (hP : Convex.IsPolytope P) :
    SimpleRealPolytope P (Nat.card ι) where
  full_dimensional := h.full_dimensional
  facets := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun F : Set E =>
      (isFacetOf_iff_isFacet (P := P) (F := F) hP).symm)), h.facets]
  paperlib := by
    refine ⟨hP, ?_⟩
    intro x hx
    have hspan : vectorSpan ℝ P = ⊤ :=
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E h.full_dimensional
    have hfinrank : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [hspan, finrank_top]
    have hcount := (Nat.card_congr (Equiv.subtypeEquivRight (fun F : Set E =>
      and_congr_left' (isFacetOf_iff_isFacet (P := P) (F := F) hP)))).symm.trans
      (h.simple x hx)
    simpa only [Set.ncard_ofPred, hfinrank] using hcount

/-- An irredundant halfspace representation in basis coordinates gives one
affine slack per facet of a simple real polytope. The pulled-back slacks
present the polytope in its original ambient space. -/
theorem SimpleRealPolytope.exists_simplexPresentation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {P : Set E}
    (h : SimpleRealPolytope P m) : ∃ v : Fin m → E →ᵃ[ℝ] ℝ, SimplexPresentation P v := by
  classical
  let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  have hspan : affineSpan ℝ (e '' P) = ⊤ :=
    e.toAffineMap.span_eq_top_of_surjective e.surjective h.full_dimensional
  have hP : Convex.IsPolytope P := h.paperlib.isPolytope
  have hQ := hP.image_affineEquiv e
  have hint := hQ.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  have hpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hint.mono interior_subset, hQ⟩).isConvexPolyhedron
  obtain ⟨r, a, b, hrep, hQeq⟩ := exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hpoly hint
  let v (i : Fin r) : E →ᵃ[ℝ] ℝ :=
    (AffineMap.const ℝ _ (b i) - (dotProductBilin ℝ ℝ (a i)).toAffineMap).comp e.toAffineMap
  have heval (i : Fin r) (x : E) : v i x = b i - a i ⬝ᵥ e x := rfl
  have hmem (x : E) : e x ∈ halfspaceInter a b ↔ x ∈ P :=
    hQeq ▸ e.injective.mem_set_image
  have hface (i : Fin r) : e '' {x ∈ P | v i x = 0} = halfspaceFacet a b i := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image, halfspaceFacet_def]
    simp only [mem_ofPred_eq, heval, sub_eq_zero, hmem]
    exact and_congr_right fun _ => eq_comm
  have hfacet (F : Set E) : IsFacetOf ℝ P F ↔ Convex.IsFacet (halfspaceInter a b) (e '' F) := by
    rw [← hQeq, Convex.isFacet_image_affineEquiv_iff,
      isFacetOf_iff_isFacet hP]
  have hv : SimplexPresentation P v := by
    refine ⟨h.full_dimensional, ?_, ?_, ?_, ?_⟩
    · intro x hx
      let eFacets : {F : Set E // IsFacetOf ℝ P F ∧ x ∈ F} ≃
          {F : Set E // Convex.IsFacet P F ∧ x ∈ F} :=
        Equiv.subtypeEquivRight (fun F : Set E =>
          and_congr_left' (isFacetOf_iff_isFacet (P := P) (F := F) hP))
      exact (Nat.card_congr eFacets).trans (h.vertexFacetCount hx)
    · intro x
      rw [← hmem x]
      simp only [mem_halfspaceInter_iff, heval, sub_nonneg]
    · intro i
      rw [hfacet, hface]
      exact halfspaceFacet_isFacet hrep i
    · intro F hF
      obtain ⟨i, hi, hi_unique⟩ := (isFacet_halfspaceInter_iff_existsUnique hrep).mp ((hfacet F).mp hF)
      refine ⟨i, e.injective.image_injective (hi.trans (hface i).symm), fun j hj => ?_⟩
      exact hi_unique j ((congrArg (Set.image e) hj).trans (hface j))
  have heq : r = m := (Nat.card_fin r).symm.trans
    ((hv.simpleRealPolytope hP).facets.symm.trans h.facets)
  subst r
  exact ⟨v, hv⟩

end UWCommons.ConvexGeometry
