module

public import UWCommons.KleeMinty.ConvexGeometry.GeometricSimplex
public import UWCommons.KleeMinty.ReflectedPath
public import UWCommons.KleeMinty.ScaledFacets
import UWCommons.KleeMinty.Vertices
import UWCommons.KleeMinty.Bitwise
import UWCommons.KleeMinty.ScaledFacetPresentation
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.FieldSimp
import Init.Omega

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Symmetric simplex paths for arbitrary deformation

In the normalized cube the last coordinate orders the vertices by reflected
Gray code. Scaling each pair of facet variables at zero-based coordinate `i`
by `(ε ^ (2 * i))⁻¹` makes the smallest improving coordinate the unique
largest-gradient choice. The same scales work in reverse for the negated
objective. This gives the symmetric simplex path of the normalized cube family
from Klee and Minty's *How Good Is the Simplex Algorithm?*, §4, pp. 162–164.
The path specializes the construction for the class recurrence
`Ξₛ(d + 1, m + 2) ≥ 2 * Ξₛ(d, m) + 1` in §7, p. 172, equation (29),
to the consecutive members of the explicit cube family.
The lower and upper slacks of an appended coordinate follow the two lifts
immediately before (31), p. 173. In particular the upper slack with weight
`τ` is `τ * (1 - ε * previous - current)`, which vanishes at the upper lift
and agrees with the successive-interval upper bound in §4, p. 163.
-/

public section

open Set UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

/-- In scaled facet units the absolute gradient toward a one-choice neighbor
depends only on the flipped coordinate. -/
theorem abs_scaledFacetGradient_flipChoice {w : Fin (n + 1) → K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin (n + 1) → Bool) (i : Fin (n + 1)) (hw : 0 < w i) :
    let x := endpointPointOver ε a
    let y := endpointPointOver ε (Function.update a i (!a i))
    |(y (Fin.last n) - x (Fin.last n)) / scaledFacetVariable ε w (facetIndex (n + 1) (i, a i)) y| =
      ε ^ (n - i.val) / w i := by
  dsimp only
  have hpos := scaledFacetVariable_flipChoice_pos hε₀ hε a i hw
  have hp := hpos.ne'
  rw [scaledFacetVariable_flipChoice hε₀ hε] at hp
  have hne := (mul_ne_zero_iff.mp hp).2
  rw [abs_div, abs_of_pos hpos,
    scaledFacetVariable_flipChoice hε₀ hε, abs_sub_endpointPoint_flipChoice hε₀ a i _ (Fin.le_last i),
    Fin.val_last]
  field_simp [hw.ne', hne]

private theorem reflectedFacetWeight_pos (hε₀ : 0 < ε) (i : Fin n) :
    0 < reflectedFacetWeight ε i := inv_pos.mpr (pow_pos hε₀ _)

/-- The absolute gradient of a flip at index `i` is `ε ^ (n + i)` in
dimension `n + 1` with the reflected facet weights. -/
theorem abs_reflectedFacetGradient_flipChoice (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (a : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    let x := endpointPointOver ε a
    let y := endpointPointOver ε (Function.update a i (!a i))
    |(y (Fin.last n) - x (Fin.last n)) /
      scaledFacetVariable ε (reflectedFacetWeight ε) (facetIndex (n + 1) (i, a i)) y| =
      ε ^ (n + i.val) := by
  dsimp only
  rw [abs_scaledFacetGradient_flipChoice hε₀.le hε a i (reflectedFacetWeight_pos hε₀ i),
    reflectedFacetWeight, div_inv_eq_mul, ← pow_add]
  congr 1
  have := i.isLt
  omega

/-- Equation (33), p. 173, with the segment and the prefix cube kept in
their original spaces. Give both facets of the segment weight
`τ = (ε ^ (2 * (n + 1)))⁻¹`. The segment has the same absolute gradient
`1 / τ` in both directions. It is less than `ε` times the least absolute
gradient of the prefix cube, which occurs on every last-coordinate edge. -/
theorem reflectedFacetGradient_segment_lt_scaled_prefix_min (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    let τ := (ε ^ (2 * (n + 1)))⁻¹
    let segmentGradient (a : Fin 1 → Bool) :=
      let x := endpointPointOver ε a
      let y := endpointPointOver ε (Function.update a 0 (!a 0))
      |(y 0 - x 0) / scaledFacetVariable ε (fun _ => τ) (facetIndex 1 (0, a 0)) y|
    let prefixGradient (b : Fin (n + 1) → Bool) (i : Fin (n + 1)) :=
      let x := endpointPointOver ε b
      let y := endpointPointOver ε (Function.update b i (!b i))
      |(y (Fin.last n) - x (Fin.last n)) /
        scaledFacetVariable ε (reflectedFacetWeight ε) (facetIndex (n + 1) (i, b i)) y|
    IsGreatest (range segmentGradient) (ε ^ (2 * (n + 1))) ∧
      IsLeast (range fun e : (Fin (n + 1) → Bool) × Fin (n + 1) => prefixGradient e.1 e.2)
        (ε ^ (2 * n)) ∧
      ε ^ (2 * (n + 1)) < ε * ε ^ (2 * n) := by
  dsimp only
  have hε₁ : ε < 1 := hε.trans (by norm_num)
  have hτ : 0 < (ε ^ (2 * (n + 1)))⁻¹ := inv_pos.mpr (pow_pos hε₀ _)
  have hsegment (a : Fin 1 → Bool) :=
    abs_scaledFacetGradient_flipChoice (w := fun _ => (ε ^ (2 * (n + 1)))⁻¹) hε₀.le hε a 0 hτ
  simp only [Fin.last_zero, Fin.val_zero, Nat.sub_zero, pow_zero, one_div, inv_inv] at hsegment
  refine ⟨⟨⟨fun _ => false, hsegment _⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (hsegment a).le
  · refine ⟨(fun _ => false, Fin.last n), ?_⟩
    dsimp only
    rw [abs_reflectedFacetGradient_flipChoice hε₀ hε, Fin.val_last, two_mul]
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    dsimp only
    rw [abs_reflectedFacetGradient_flipChoice hε₀ hε, two_mul]
    exact (pow_right_strictAnti₀ hε₀ hε₁).antitone (Nat.add_le_add_left (Fin.le_last i) n)
  · rw [← pow_succ']
    exact pow_lt_pow_right_of_lt_one₀ hε₀ hε₁ (by omega)

/-- The gradient comparison in Klee and Minty (33), p. 173, for the
successive-interval cubes. In dimension `n + 2`, a flip at the added
coordinate has smaller absolute gradient than `ε` times any edge gradient
in dimension `n + 1`, measured in the reflected facet units. -/
theorem abs_reflectedFacetGradient_last_lt_scaled_prefix (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (a : Fin (n + 2) → Bool) (b : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    let j := Fin.last (n + 1)
    let x := endpointPointOver ε a
    let y := endpointPointOver ε (Function.update a j (!a j))
    let z := endpointPointOver ε b
    let t := endpointPointOver ε (Function.update b i (!b i))
    |(y j - x j) /
      scaledFacetVariable ε (reflectedFacetWeight ε) (facetIndex (n + 2) (j, a j)) y| <
      ε * |(t (Fin.last n) - z (Fin.last n)) /
        scaledFacetVariable ε (reflectedFacetWeight ε) (facetIndex (n + 1) (i, b i)) t| := by
  dsimp only
  rw [abs_reflectedFacetGradient_flipChoice hε₀ hε a (Fin.last (n + 1)),
    Fin.val_last]
  obtain ⟨_, hleast, hlt⟩ := reflectedFacetGradient_segment_lt_scaled_prefix_min (n := n) hε₀ hε
  have hadded : ε ^ (n + 1 + (n + 1)) < ε * ε ^ (2 * n) := by simpa only [two_mul] using hlt
  exact hadded.trans_le (mul_le_mul_of_nonneg_left (hleast.2 ⟨(b, i), rfl⟩) hε₀.le)

/-- The sign of the gradient toward a one-choice neighbor is read from
the corresponding binary index bit. Positive gradients have a strict magnitude
ordering by the flipped coordinate. -/
private theorem strictSimplexStep_reflected_first_improving (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (reverse : Bool) (N : Fin (2 ^ (n + 1))) (i : Fin (n + 1))
    (hi : N.val.testBit i = reverse) (hfirst : ∀ j < i.val, N.val.testBit j ≠ reverse) :
    let objective : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    IsStrictSimplexStep (feasibleSet ε (n + 1)) (if reverse then -objective else objective)
      (scaledFacetVariable ε (reflectedFacetWeight ε)) (reflectedEndpointPoint ε (n + 1) N)
      (endpointPointOver ε
        (Function.update (reflectedChoices (n + 1) N) i (!reflectedChoices (n + 1) N i))) := by
  let a := reflectedChoices (n + 1) N
  let x := endpointPointOver ε a
  let y (j : Fin (n + 1)) := endpointPointOver ε (Function.update a j (!a j))
  let u (j : Fin (n + 1)) := facetIndex (n + 1) (j, a j)
  let facetVar := scaledFacetVariable (n := n + 1) ε (reflectedFacetWeight ε)
  let φ : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
  let ψ := if reverse then -φ else φ
  let gradient (j : Fin (n + 1)) := (ψ (y j) - ψ x) / facetVar (u j) (y j)
  have hw : ∀ j : Fin (n + 1), 0 < reflectedFacetWeight ε j := reflectedFacetWeight_pos hε₀
  have hvar (j v) : (facetVar v x = 0 ∧ 0 < facetVar v (y j)) ↔ v = u j :=
    scaledFacetVariable_entering_iff hε₀.le hε hw a j v
  have hpos (j) : 0 < facetVar (u j) (y j) := ((hvar j (u j)).mpr rfl).2
  have hsign (j : Fin (n + 1)) : 0 < gradient j ↔ N.val.testBit j = reverse := by
    let M := reflectedNeighborIndex N j
    have hM := reflectedChoices_neighborIndex N j
    have horder := lt_reflectedNeighborIndex_iff N j
    have heq : reflectedEndpointPoint ε (n + 1) M = y j := congrArg (endpointPointOver ε) hM
    have hmono := reflectedEndpointPoint_last_strictMono hε₀ hε n
    have hne : N ≠ M := by
      intro h
      change reflectedChoices (n + 1) M = _ at hM
      rw [← h] at hM
      exact Bool.not_ne_self (a j) (by simpa only [Function.update_self] using (congrFun hM j).symm)
    dsimp only [gradient]
    rw [div_pos_iff_of_pos_right (hpos j)]
    cases reverse
    · change 0 < y j (Fin.last n) - x (Fin.last n) ↔ _
      rw [sub_pos, ← heq]
      exact hmono.lt_iff_lt.trans horder
    · change 0 < -y j (Fin.last n) - -x (Fin.last n) ↔ _
      rw [sub_pos, neg_lt_neg_iff, ← heq]
      change reflectedEndpointPoint ε (n + 1) M (Fin.last n) <
        reflectedEndpointPoint ε (n + 1) N (Fin.last n) ↔ _
      rw [hmono.lt_iff_lt]
      have hrev : M < N ↔ ¬ N < M :=
        ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
      rw [hrev, horder]
      exact Iff.of_eq (Bool.not_eq_false _)
  have habs (j : Fin (n + 1)) : |gradient j| = ε ^ (n + j.val) := by
    have h := abs_reflectedFacetGradient_flipChoice hε₀ hε a j
    change |(y j (Fin.last n) - x (Fin.last n)) / facetVar (u j) (y j)| = _ at h
    cases reverse
    · exact h
    · change |(-y j (Fin.last n) - -x (Fin.last n)) / facetVar (u j) (y j)| = _
      rw [neg_sub_neg, ← neg_sub, neg_div, abs_neg]
      exact h
  have hiPos := (hsign i).mpr hi
  have hP := simplexPresentation_scaledFacetVariable hε₀.le hε hw
  refine ⟨fun _ hz => hP.existsUnique_enteringVariable hz, u i, ((hvar i (u i)).mpr rfl).1,
    adjacent_flipChoice hε₀.le hε a i, hpos i, hiPos, ?_⟩
  intro z hz hne v hv
  obtain ⟨j, rfl⟩ := (adjacent_endpointPoint_iff_exists_flipChoice hε₀.le hε a z).mp hz
  obtain rfl : v = u j := (hvar j v).mp hv
  change gradient j < gradient i
  by_cases hj : 0 < gradient j
  · have hji : i < j := by
      refine lt_of_le_of_ne (le_of_not_gt fun hj' => hfirst j hj' ((hsign j).mp hj)) ?_
      intro h
      exact hne (congrArg y h.symm)
    have hε₁ : ε < 1 := hε.trans (by norm_num)
    rw [← abs_of_pos hj, ← abs_of_pos hiPos, habs, habs]
    exact pow_lt_pow_right_of_lt_one₀ hε₀ hε₁ (Nat.add_lt_add_left hji n)
  · exact (le_of_not_gt hj).trans_lt hiPos

/-- Consecutive reflected vertices are joined by an unambiguous simplex step
in both directions, for the last coordinate and its negative respectively. -/
theorem reflected_symmetric_simplex_step (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    {N : ℕ} (hN : N < 2 ^ (n + 1) - 1) :
    let objective : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    let facetVar := scaledFacetVariable (n := n + 1) ε (reflectedFacetWeight ε)
    let x := reflectedEndpointPoint ε (n + 1) N
    let y := reflectedEndpointPoint ε (n + 1) (N + 1)
    IsStrictSimplexStep (feasibleSet ε (n + 1)) objective facetVar x y ∧
      IsStrictSimplexStep (feasibleSet ε (n + 1)) (-objective) facetVar y x := by
  obtain ⟨i, hi, hfirst⟩ := exists_lowest_zero hN
  have hN' : N < 2 ^ (n + 1) := by omega
  have hnext : N + 1 < 2 ^ (n + 1) := by omega
  have hflip := reflectedChoices_succ_of_lowest_zero hi hfirst
  have hflip' : Function.update (reflectedChoices (n + 1) (N + 1)) i
      (!reflectedChoices (n + 1) (N + 1) i) =
      reflectedChoices (n + 1) N := by
    rw [hflip, Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  refine ⟨?_, ?_⟩
  · have h := strictSimplexStep_reflected_first_improving hε₀ hε false ⟨N, hN'⟩ i hi
      (fun j hj => (hfirst j hj).trans_ne Bool.false_ne_true.symm)
    rwa [← hflip] at h
  · have hbit : (N + 1).testBit i = true := by
      rw [Nat.testBit_add_one_of_lowest hi hfirst, ite_eq_left le_rfl, hi, Bool.not_false]
    have hlow : ∀ j < i.val, (N + 1).testBit j ≠ true := by
      intro j hj
      rw [Nat.testBit_add_one_of_lowest hi hfirst, ite_eq_left hj.le, hfirst j hj, Bool.not_true]
      exact Bool.false_ne_true
    have h := strictSimplexStep_reflected_first_improving hε₀ hε true ⟨N + 1, hnext⟩ i hbit hlow
    rwa [hflip'] at h

/-- For every positive dimension and deformation in `(0, 1/2)`, the reflected
path is a strict Hamiltonian simplex path on the scaled facet presentation.
The reverse steps with the same presentation are given by
`reflected_symmetric_simplex_step`. -/
theorem reflected_hamiltonian_simplex_path (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    let d := n + 1
    let objective : (Fin d → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    let path : Fin (2 ^ d - 1 + 1) → Fin d → K := fun i => reflectedEndpointPoint ε d i
    HamiltonianSimplexPath (feasibleSet ε d) objective
      (scaledFacetVariable ε (reflectedFacetWeight ε)) path := by
  let d := n + 1
  have hsize : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
  let path : Fin (2 ^ d - 1 + 1) → Fin d → K := fun i => reflectedEndpointPoint ε d i
  have hvisit : range path = (feasibleSet ε d).extremePoints K := by
    ext x
    rw [mem_extremePoints_iff_reflectedEndpointPoint hε₀.le hε]
    exact ⟨fun ⟨i, hi⟩ => ⟨Fin.cast hsize i, hi⟩, fun ⟨i, hi⟩ => ⟨Fin.cast hsize.symm i, hi⟩⟩
  refine
    { toSimplexPresentation := simplexPresentation_scaledFacetVariable hε₀.le hε (reflectedFacetWeight_pos hε₀)
      vertices := fun i => hvisit ▸ mem_range_self i
      step := fun i => (reflected_symmetric_simplex_step hε₀ hε i.isLt).1
      polytope := ?_ }
  rw [hvisit, convexHull_extremePoints_feasibleSet hε₀.le hε]

/-- The reflected trajectory on the explicit cube of §4 is symmetric with
one system of positive facet weights, in the sense of §7, p. 172. -/
theorem reflected_symmetricSimplexPath (hε₀ : 0 < ε) (hε : ε < 1 / 2) (n : ℕ) :
    let d := n + 1
    let objective : (Fin d → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    let path : Fin (2 ^ d - 1 + 1) → Fin d → K := fun i => reflectedEndpointPoint ε d i
    SymmetricSimplexPath (feasibleSet ε d) objective
      (scaledFacetVariable ε (reflectedFacetWeight ε)) path :=
  ⟨(reflected_hamiltonian_simplex_path hε₀ hε n).toGeometricSimplexPath,
    fun i => (reflected_symmetric_simplex_step hε₀ hε i.isLt).2⟩

end UWCommons.KleeMinty
