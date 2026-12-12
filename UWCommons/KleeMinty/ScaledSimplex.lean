module

public import UWCommons.KleeMinty.GeometricSimplex
public import UWCommons.KleeMinty.ReflectedPath
public import UWCommons.KleeMinty.ScaledFacets
import UWCommons.KleeMinty.Hull
import UWCommons.KleeMinty.HypercubeGraph
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric simplex paths for arbitrary deformation

In the normalized cube of Klee and Minty, *How Good Is the Simplex Algorithm?*,
§4, pp. 162–164, the last coordinate orders the vertices by reflected Gray code.
Scaling each pair of facet variables at zero-based coordinate `i` by
`(ε ^ (2 * i))⁻¹` makes the smallest improving coordinate the unique
largest-gradient choice. The same scales work in reverse for the negated
objective, as in the symmetric simplex construction in §7, pp. 172–173,
equations (31) and (33)–(35).
-/

public section

open Set

namespace UWCommons.KleeMinty

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {ε : K} {w : Fin n → K}

/-- The variable released by a choice flip increases by the interval width
in the units set by the weight of that coordinate. -/
theorem DeformedCube.scaledFacetVariable_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) :
    scaledFacetVariable ε w (facetIndex n (i, a i)) (endpointPointOver ε (flipChoice a i)) =
      w i * |endpointPointOver ε (flipChoice a i) i - endpointPointOver ε a i| := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε (flipChoice a i)
  have hbound : lowerBound ε i y = lowerBound ε i x := lowerBound_endpointPoint_flipChoice a i
  have hx : x i = if a i then 1 - lowerBound ε i x else lowerBound ε i x :=
    endpointPoint_eq_bound a i
  have hy : y i = if flipChoice a i i then 1 - lowerBound ε i y else lowerBound ε i y :=
    endpointPoint_eq_bound (flipChoice a i) i
  have hwidth := lowerBound_lt_upperBound hε₀ hε (endpointPoint_feasible_of_lt_half hε₀ hε a) i
  change scaledFacetVariable ε w (facetIndex n (i, a i)) y = w i * |y i - x i|
  rw [flipChoice_same, hbound] at hy
  cases h : a i
  · simp only [h, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hx hy
    rw [scaledFacetVariable_lower, hbound, ← hx, abs_of_pos (sub_pos.mpr (by
      rw [hx, hy]
      exact hwidth))]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hx hy
    rw [scaledFacetVariable_upper, hbound, ← hx, abs_sub_comm, abs_of_pos (sub_pos.mpr (by
      rw [hx, hy]
      exact hwidth))]

private theorem scaledFacetVariable_flipChoice_pos (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin n → Bool) (i : Fin n) :
    0 < scaledFacetVariable ε w (facetIndex n (i, a i)) (endpointPointOver ε (flipChoice a i)) := by
  let y := endpointPointOver ε (flipChoice a i)
  have hnonneg := (forall_scaledFacetVariable_nonneg_iff hw y).mpr
    (endpointPoint_feasible_of_lt_half hε₀ hε (flipChoice a i)) (facetIndex n (i, a i))
  refine hnonneg.lt_of_ne fun h => ?_
  have := (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε hw (flipChoice a i) i (a i)).mp h.symm
  exact Bool.not_ne_self (a i) (by simpa only [flipChoice_same] using this)

private theorem scaledFacetVariable_entering_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin n → Bool) (i : Fin n) (u : Fin (n + n)) :
    (scaledFacetVariable ε w u (endpointPointOver ε a) = 0 ∧
      0 < scaledFacetVariable ε w u (endpointPointOver ε (flipChoice a i))) ↔
      u = facetIndex n (i, a i) := by
  constructor
  · obtain ⟨⟨j, b⟩, rfl⟩ := (facetIndex n).surjective u
    rintro ⟨hzero, hpos⟩
    obtain rfl : a j = b := (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε hw a j b).mp hzero
    have hji : j = i := by
      by_contra hne
      apply hpos.ne'
      exact (scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε hw _ j (a j)).mpr
        (flipChoice_of_ne a hne)
    subst j
    rfl
  · rintro rfl
    exact ⟨(scaledFacetVariable_endpointPoint_eq_zero_iff hε₀ hε hw a i (a i)).mpr rfl,
      scaledFacetVariable_flipChoice_pos hε₀ hε hw a i⟩

/-- In scaled facet units the absolute gradient toward a one-choice neighbor
depends only on the flipped coordinate. -/
theorem abs_scaledFacetGradient_flipChoice {w : Fin (n + 1) → K} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hw : ∀ i, 0 < w i) (a : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    let x := endpointPointOver ε a
    let y := endpointPointOver ε (flipChoice a i)
    |(y (Fin.last n) - x (Fin.last n)) / scaledFacetVariable ε w (facetIndex (n + 1) (i, a i)) y| =
      ε ^ (n - i.val) / w i := by
  dsimp only
  have hp := scaledFacetVariable_flipChoice_pos hε₀ hε hw a i
  rw [scaledFacetVariable_flipChoice hε₀ hε] at hp
  have hne := (mul_ne_zero_iff.mp hp.ne').2
  rw [abs_div, abs_of_pos (scaledFacetVariable_flipChoice_pos hε₀ hε hw a i),
    scaledFacetVariable_flipChoice hε₀ hε, abs_sub_endpointPoint_flipChoice hε₀ a i _ (Fin.le_last i),
    Fin.val_last]
  field_simp [(hw i).ne', hne]

/-- Weights making the unique maximal gradient come from the first improving coordinate. -/
@[expose] def reflectedFacetWeight (ε : K) (i : Fin n) : K := (ε ^ (2 * i.val))⁻¹

private theorem reflectedFacetWeight_pos (hε₀ : 0 < ε) (i : Fin n) :
    0 < reflectedFacetWeight ε i := inv_pos.mpr (pow_pos hε₀ _)

private theorem abs_reflectedFacetGradient_flipChoice (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (a : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    let x := endpointPointOver ε a
    let y := endpointPointOver ε (flipChoice a i)
    |(y (Fin.last n) - x (Fin.last n)) /
      scaledFacetVariable ε (reflectedFacetWeight ε) (facetIndex (n + 1) (i, a i)) y| =
      ε ^ (n + i.val) := by
  dsimp only
  rw [abs_scaledFacetGradient_flipChoice hε₀.le hε (reflectedFacetWeight_pos hε₀),
    reflectedFacetWeight, div_inv_eq_mul, ← pow_add]
  congr 1
  have := i.isLt
  omega

/-- The sign of the gradient toward a one-choice neighbor is read from
the corresponding binary index bit. Positive gradients have a strict magnitude
ordering by the flipped coordinate. -/
private theorem strictSimplexStep_reflected_first_improving (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (reverse : Bool) (N : Fin (2 ^ (n + 1))) (i : Fin (n + 1))
    (hi : N.val.testBit i = reverse) (hfirst : ∀ j < i.val, N.val.testBit j ≠ reverse) :
    let objective : (Fin (n + 1) → K) →ᵃ[K] K := (LinearMap.proj (Fin.last n)).toAffineMap
    IsStrictSimplexStep (feasibleSet ε (n + 1)) (if reverse then -objective else objective)
      (scaledFacetVariable ε (reflectedFacetWeight ε)) (reflectedVertex ε (n + 1) N)
      (endpointPointOver ε (flipChoice (reflectedChoices (n + 1) N) i)) := by
  let a := reflectedChoices (n + 1) N
  let x := endpointPointOver ε a
  let y (j : Fin (n + 1)) := endpointPointOver ε (flipChoice a j)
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
    obtain ⟨M, hM, horder⟩ := exists_reflectedChoices_flipChoice N j
    have heq : reflectedVertex ε (n + 1) M = y j := congrArg (endpointPointOver ε) hM
    have hmono := reflectedVertex_last_strictMono hε₀ hε n
    have hne : N ≠ M := by
      intro h
      rw [← h] at hM
      exact Bool.not_ne_self (a j) (by simpa only [flipChoice_same] using (congrFun hM j).symm)
    dsimp only [gradient]
    rw [div_pos_iff_of_pos_right (hpos j)]
    cases reverse
    · change 0 < y j (Fin.last n) - x (Fin.last n) ↔ _
      rw [sub_pos, ← heq]
      exact hmono.lt_iff_lt.trans horder
    · change 0 < -y j (Fin.last n) - -x (Fin.last n) ↔ _
      rw [sub_pos, neg_lt_neg_iff, ← heq]
      change reflectedVertex ε (n + 1) M (Fin.last n) <
        reflectedVertex ε (n + 1) N (Fin.last n) ↔ _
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
  change (∀ z, Adjacent ε x z → ∃! v, facetVar v x = 0 ∧ 0 < facetVar v z) ∧ _
  refine ⟨?_, u i, ((hvar i (u i)).mpr rfl).1,
    adjacent_flipChoice hε₀.le hε a i, hpos i, hiPos, ?_⟩
  · intro z hz
    obtain ⟨j, rfl⟩ := (adjacent_endpointPoint_iff_exists_flipChoice hε₀.le hε a z).mp hz
    exact ⟨u j, (hvar j _).mpr rfl, fun v hv => (hvar j v).mp hv⟩
  · intro z hz hne v hv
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
    let x := reflectedVertex ε (n + 1) N
    let y := reflectedVertex ε (n + 1) (N + 1)
    IsStrictSimplexStep (feasibleSet ε (n + 1)) objective facetVar x y ∧
      IsStrictSimplexStep (feasibleSet ε (n + 1)) (-objective) facetVar y x := by
  obtain ⟨i, hi, hfirst⟩ := exists_lowest_zero hN
  have hN' : N < 2 ^ (n + 1) := by omega
  have hnext : N + 1 < 2 ^ (n + 1) := by omega
  have hflip := reflectedChoices_succ_of_lowest_zero hi hfirst
  have hflip' : flipChoice (reflectedChoices (n + 1) (N + 1)) i =
      reflectedChoices (n + 1) N := by
    rw [hflip]
    funext j
    obtain rfl | hj := eq_or_ne j i
    · simp
    · rw [flipChoice_of_ne _ hj, flipChoice_of_ne _ hj]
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
    let path : Fin (2 ^ d - 1 + 1) → Fin d → K := fun i => reflectedVertex ε d i
    HamiltonianSimplexPath (feasibleSet ε d) objective
      (scaledFacetVariable ε (reflectedFacetWeight ε)) path := by
  let d := n + 1
  have hsize : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
  let path : Fin (2 ^ d - 1 + 1) → Fin d → K := fun i => reflectedVertex ε d i
  have hvisit : range path = (feasibleSet ε d).extremePoints K := by
    ext x
    rw [mem_extremePoints_iff_reflectedVertex hε₀.le hε]
    exact ⟨fun ⟨i, hi⟩ => ⟨Fin.cast hsize i, hi⟩, fun ⟨i, hi⟩ => ⟨Fin.cast hsize.symm i, hi⟩⟩
  have hverts : (feasibleSet ε d).extremePoints K = range (endpointPointOver ε (n := d)) := by
    ext x
    exact mem_extremePoints_iff hε₀.le hε
  refine
    { vertices := fun i => hvisit ▸ mem_range_self i
      step := ?_
      full_dimensional := affineSpan_feasibleSet_eq_top hε₀.le hε
      polytope := ?_
      facets := (card_facets hε₀.le hε d).trans (two_mul d)
      simple := fun _ hx => card_facets_containing_vertex hε₀.le hε hx
      presentation := fun x => (forall_scaledFacetVariable_nonneg_iff (reflectedFacetWeight_pos hε₀) x).symm
      facet_variables := fun _ => isFacet_iff_existsUnique_scaledFacetVariable hε₀.le hε
        (reflectedFacetWeight_pos hε₀)
      visits := hvisit }
  · intro i
    exact (reflected_symmetric_simplex_step hε₀ hε i.isLt).1
  · rw [hvisit, hverts]
    exact feasibleSet_eq_convexHull_endpointPoints hε₀.le hε

end UWCommons.KleeMinty
