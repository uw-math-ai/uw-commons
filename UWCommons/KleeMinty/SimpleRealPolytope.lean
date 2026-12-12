module

public import UWCommons.KleeMinty.ConvexGeometry.RealFacet
public import UWCommons.KleeMinty.ConvexGeometry.SimplexPresentation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Optimization.LatticeFree.Polyhedron

/-!
# Simple real polytopes and their facet presentations

The class `(d, m)` of Klee and Minty, §2, p. 160, is related to the
affine facet variables of §7, p. 171, by choosing one supporting
halfspace per facet.
-/

public section

namespace UWCommons.KleeMinty

open Set ConvexGeometry Matrix Optimization.LatticeFree

/-- The class `(d, m)` of §2 consists of full-dimensional real polytopes
with `m` facets and exactly `d` incident facets at each vertex. -/
structure SimpleRealPolytope {d : ℕ} (P : Set (Fin d → ℝ)) (m : ℕ) : Prop where
  polytope : Convex.IsPolytope P
  full_dimensional : affineSpan ℝ P = ⊤
  facets : Nat.card {F : Set (Fin d → ℝ) // Convex.IsFacet P F} = m
  simple : ∀ x ∈ P.extremePoints ℝ,
    Nat.card {F : Set (Fin d → ℝ) // Convex.IsFacet P F ∧ x ∈ F} = d

/-- A finite convex hull with a simplex presentation belongs to the indicated
geometric class. -/
theorem _root_.UWCommons.ConvexGeometry.SimplexPresentation.simpleRealPolytope {d m : ℕ} {P : Set (Fin d → ℝ)}
    {v : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} (h : SimplexPresentation P v)
    (hP : Convex.IsPolytope P) : SimpleRealPolytope P m where
  polytope := hP
  full_dimensional := h.full_dimensional
  facets := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => (isFacetOf_iff_isFacet hP).symm),
      h.facets, Nat.card_fin]
  simple x hx :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      and_congr_left' (isFacetOf_iff_isFacet hP))).symm.trans
      ((h.simple x hx).trans (Module.finrank_fin_fun ℝ))

/-- An irredundant halfspace representation of a simple real polytope gives
one affine slack per facet. PaperLib supplies the representation and the
bijection between its rows and the geometric facets. -/
theorem SimpleRealPolytope.exists_simplexPresentation {d m : ℕ} {P : Set (Fin d → ℝ)}
    (h : SimpleRealPolytope P m) : ∃ v : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ, SimplexPresentation P v := by
  classical
  have hint := h.polytope.convex.interior_nonempty_iff_affineSpan_eq_top.mpr h.full_dimensional
  have hpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hint.mono interior_subset, h.polytope⟩).isConvexPolyhedron
  obtain ⟨r, a, b, hrep, hP⟩ := exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hpoly hint
  let v (i : Fin r) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (b i) - (dotProductBilin ℝ ℝ (a i)).toAffineMap
  have heval (i : Fin r) (x : Fin d → ℝ) : v i x = b i - a i ⬝ᵥ x := rfl
  have hface (i : Fin r) : {x ∈ P | v i x = 0} = halfspaceFacet a b i := by
    rw [hP, halfspaceFacet_def]
    ext x
    simp only [mem_ofPred_eq, heval, sub_eq_zero, eq_comm]
  have hv : SimplexPresentation P v := by
    refine ⟨h.full_dimensional, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Module.finrank_fin_fun]
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
        and_congr_left' (isFacetOf_iff_isFacet h.polytope))).trans (h.simple x hx)
    · intro x
      simp only [hP, mem_halfspaceInter_iff, heval, sub_nonneg]
    · intro i
      rw [isFacetOf_iff_isFacet h.polytope, hface, hP]
      exact halfspaceFacet_isFacet hrep i
    · intro F
      rw [isFacetOf_iff_isFacet h.polytope]
      simp_rw [hface]
      rw [hP]
      exact isFacet_halfspaceInter_iff_existsUnique hrep
  have heq : r = m := (hv.simpleRealPolytope h.polytope).facets.symm.trans h.facets
  subst r
  exact ⟨v, hv⟩

end UWCommons.KleeMinty
