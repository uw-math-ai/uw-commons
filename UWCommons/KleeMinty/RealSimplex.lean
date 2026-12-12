module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import UWCommons.KleeMinty.GeometricSimplex
import Mathlib.Analysis.Convex.Visible
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import TauCeti.Analysis.Convex.Exposed
import UWCommons.KleeMinty.RealFaces
import UWCommons.KleeMinty.Simplex

/-!
# The real simplex lower bound

The Klee–Minty simplex-path lower bound `Ξ(d, 2d) ≥ 2 ^ d - 1` asks for
a full-dimensional simple real polytope with `2 * d` facets supporting
a simplex path of at least `2 ^ d - 1` steps in each positive dimension `d`.
The normalized simplex trajectory supplies a witness of exactly that length.
This is equation (36), p. 174, in Victor Klee and George J. Minty's
*How Good Is the Simplex Algorithm?*, *Inequalities III* (1972)
([source scan][KleeMinty]). The real simplex height is defined in §7,
pp. 171–172, by allowing ties between maximum-gradient improving edges.

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

namespace UWCommons.KleeMinty

open Set DeformedCube Chvatal ConvexGeometry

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
  refine ⟨v, h.full_dimensional, ?_, ?_, ?_, hface, ?_⟩
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ => isFacetOf_iff_isFacet h.polytope)).trans h.facets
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

/-- The lengths of simplex paths on simple real polytopes of class `(d, m)`
in §§2 and 7, pp. 160 and 171–172. A finite convex hull is compact by
`Convex.IsPolytope.isCompact`. The presentation gives full dimension,
simplicity, and one affine variable per facet. The objective is nonconstant
on the polytope, and the paths can start at any vertex. -/
@[expose] def realSimplexPathLengths (d m : ℕ) : Set ℕ :=
  {length | ∃ (P : Set (Fin d → ℝ))
      (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (facetVar : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (length + 1) → Fin d → ℝ),
      Convex.IsPolytope P ∧ SimplexPresentation P facetVar ∧
        (objective '' P).Nontrivial ∧ SimplexPath P objective facetVar path}

/-- Klee and Minty's class simplex height `Ξ(d, m)` on classes admitting
a simplex path. Its supremum is a maximum whenever the length set is nonempty. -/
noncomputable def realSimplexHeight (d m : ℕ) : ℕ := sSup (realSimplexPathLengths d m)

/-- The `d` vanishing variables distinguish all visits, so each length is
strictly less than `m.choose d`. -/
theorem finite_realSimplexPathLengths (d m : ℕ) : (realSimplexPathLengths d m).Finite := by
  refine (finite_lt_nat (m.choose d)).subset ?_
  rintro length ⟨_, _, _, _, _, hP, _, h⟩
  exact h.length_succ_le_choose hP

theorem isGreatest_realSimplexHeight {d m : ℕ} (h : (realSimplexPathLengths d m).Nonempty) :
    IsGreatest (realSimplexPathLengths d m) (realSimplexHeight d m) :=
  h.isGreatest_csSup (finite_realSimplexPathLengths d m)

/-- For each positive dimension `d`, a simple real `d`-polytope with `d + d` facets
has a strict Hamiltonian simplex path of length `2 ^ d - 1`. The witness is the
normalized Chvátal cube with its lifted dictionary variables. -/
theorem real_simplex_path_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (facetVar : Fin (d + d) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (length : ℕ)
      (path : Fin (length + 1) → Fin d → ℝ),
      length = 2 ^ d - 1 ∧ HamiltonianSimplexPath P objective facetVar path := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨feasibleSet (1 / 10 : ℝ) (n + 1),
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)).toAffineMap,
    dictionaryFacetVariable, 2 ^ (n + 1) - 1, fun i => normalizedVisit (K := ℝ) (n + 1) i,
    rfl, normalized_hamiltonian_simplex_path n⟩

/-- Equation (36), p. 174. For every positive dimension `d`, the normalized
Chvátal cube supplies the attained length `2 ^ d - 1` in class `(d, 2d)`. -/
theorem two_pow_sub_one_mem_realSimplexPathLengths (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ∈ realSimplexPathLengths d (2 * d) := by
  obtain ⟨P, objective, facetVar, length, path, rfl, h⟩ := real_simplex_path_lower_bound d hd
  have hlength : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  let i : Fin (2 ^ d - 1) := ⟨0, hlength⟩
  have hlt := (h.step i).objective_lt
  have hobj : (objective '' P).Nontrivial :=
    ⟨_, mem_image_of_mem _ (h.vertices i.castSucc).1,
      _, mem_image_of_mem _ (h.vertices i.succ).1, hlt.ne⟩
  rw [two_mul]
  classical
  have hpolytope : Convex.IsPolytope P := by
    refine ⟨(finite_range path).toFinset, ?_⟩
    rw [Finite.coe_toFinset, ← h.polytope]
  exact ⟨P, objective, facetVar, path, hpolytope, h.toSimplexPresentation, hobj,
    h.toGeometricSimplexPath.toSimplexPath⟩

/-- Klee–Minty (36) in the paper's class-height notation,
`2 ^ d - 1 ≤ Ξ(d, 2d)` for every positive dimension `d`. -/
theorem two_pow_sub_one_le_realSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSimplexPathLengths d hd
  exact (isGreatest_realSimplexHeight ⟨_, h⟩).2 h

end UWCommons.KleeMinty
