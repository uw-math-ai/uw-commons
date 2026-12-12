module

public import UWCommons.KleeMinty.ConvexGeometry.RealFacet
public import UWCommons.KleeMinty.SimplexPresentation
import Mathlib.Analysis.Convex.Visible
import TauCeti.Analysis.Convex.Exposed

/-!
# Simple real polytopes and their facet presentations

The class `(d, m)` of Klee and Minty, §2, p. 160, is related to the
affine facet variables of §7, p. 171, by choosing one supporting
halfspace per facet.
-/

public section

namespace UWCommons.KleeMinty

open Set ConvexGeometry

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
theorem SimplexPresentation.simpleRealPolytope {d m : ℕ} {P : Set (Fin d → ℝ)}
    {v : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} (h : SimplexPresentation P v)
    (hP : Convex.IsPolytope P) : SimpleRealPolytope P m where
  polytope := hP
  full_dimensional := h.full_dimensional
  facets := (Nat.card_congr (Equiv.subtypeEquivRight fun _ => isFacetOf_iff_isFacet hP)).symm.trans h.facets
  simple x hx :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      and_congr_left' (isFacetOf_iff_isFacet hP))).symm.trans (h.simple x hx)

/-- Every polytope in the geometric class admits a presentation with one
nonnegative affine variable per facet. The supporting halfspaces cut out the
polytope since a line segment from an exterior point to an interior point
first meets the polytope on a facet. -/
theorem SimpleRealPolytope.exists_simplexPresentation {d m : ℕ} {P : Set (Fin d → ℝ)}
    (h : SimpleRealPolytope P m) : ∃ v : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ, SimplexPresentation P v := by
  classical
  let facets := {F : Set (Fin d → ℝ) | Convex.IsFacet P F}
  have hfinite : facets.Finite := h.polytope.finite_faces.subset fun _ hF => hF.1
  let : Fintype facets := hfinite.fintype
  let e : Fin m ≃ facets := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact h.facets.symm)
  have hsupport (i : Fin m) :
      ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ g x) ∧ (e i).val = {x ∈ P | g x = 0} := by
    obtain ⟨x, hx⟩ := (e i).2.2.1
    obtain ⟨l, hl⟩ := (e i).2.1 ⟨x, hx⟩
    have hx' := hx
    rw [hl] at hx'
    refine ⟨AffineMap.const ℝ _ (l x) - l.toLinearMap.toAffineMap, ?_, ?_⟩
    · intro y hy
      exact sub_nonneg.mpr (hx'.2 y hy)
    · rw [hl]
      ext y
      constructor
      · intro hy
        exact ⟨hy.1, sub_eq_zero.mpr (le_antisymm (hy.2 x hx'.1) (hx'.2 y hy.1))⟩
      · rintro ⟨hy, hzero⟩
        change l x - l y = 0 at hzero
        exact ⟨hy, fun z hz => (sub_eq_zero.mp hzero) ▸ hx'.2 z hz⟩
  choose v hv he using hsupport
  have hface (i : Fin m) : IsFacetOf ℝ P {x ∈ P | v i x = 0} :=
    (isFacetOf_iff_isFacet h.polytope).mpr (he i ▸ (e i).2)
  refine ⟨v, h.full_dimensional, ?_, ?_, hface, ?_⟩
  · intro x hx
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      and_congr_left' (isFacetOf_iff_isFacet h.polytope))).trans (h.simple x hx)
  · intro x
    refine ⟨fun hx i => hv i x hx, fun hnonneg => ?_⟩
    by_contra hx
    obtain ⟨p, hp⟩ := h.polytope.convex.interior_nonempty_iff_affineSpan_eq_top.mpr h.full_dimensional
    have hpP := interior_subset hp
    have hintrinsic : intrinsicInterior ℝ P = interior P := by
      ext y
      rw [TauCeti.mem_intrinsicInterior_iff_eventually, h.full_dimensional, mem_interior_iff_mem_nhds]
      simp
    obtain ⟨z, hz, hbetween, hvisible⟩ := h.polytope.isCompact.isClosed.exists_wbtw_isVisible hpP x
    have hzin : z ∉ interior P := fun hzi => hx (hvisible.eq_of_mem_interior hzi ▸ hz)
    have hproper : Convex.minimalFace P z ≠ P := by
      intro heq
      exact hzin (hintrinsic ▸ heq ▸ Convex.mem_intrinsicInterior_minimalFace h.polytope hz)
    obtain ⟨F, hF, hzF⟩ := Convex.exists_isFacet_superset h.polytope
      (Convex.isFace_minimalFace h.polytope hz) (Convex.minimalFace_nonempty P z) hproper
    obtain ⟨i, hi⟩ := e.surjective ⟨F, hF⟩
    have heq : F = {y ∈ P | v i y = 0} := (congrArg Subtype.val hi).symm.trans (he i)
    have hz₀ := (heq ▸ hzF (Convex.mem_minimalFace P z)).2
    have hp_pos : 0 < v i p := (hv i p hpP).lt_of_ne fun hn =>
      hF.2.2.1 (hF.1.eq_of_mem_intrinsicInterior (heq.symm ▸ ⟨hpP, hn.symm⟩) (hintrinsic.symm ▸ hp))
    obtain ⟨t, ht, rfl⟩ := hbetween
    have htpos : 0 < t := ht.1.lt_of_ne (fun ht₀ => hx (by simpa [← ht₀] using hz))
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hz₀
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hnonneg i))
      (mul_pos htpos hp_pos)).ne' hz₀
  · intro F
    refine ⟨fun hF => ?_, fun ⟨i, hi, _⟩ => hi.symm ▸ hface i⟩
    let f : facets := ⟨F, (isFacetOf_iff_isFacet h.polytope).mp hF⟩
    obtain ⟨i, hi⟩ := e.surjective f
    have hi' : F = {x ∈ P | v i x = 0} := (congrArg Subtype.val hi).symm.trans (he i)
    refine ⟨i, hi', fun j hj => e.injective (Subtype.ext ?_)⟩
    exact (he j).trans (hj.symm.trans (hi'.trans (he i).symm))

end UWCommons.KleeMinty
