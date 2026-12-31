module

public import UWCommons.KleeMinty.ConvexGeometry.RealSimplex
import UWCommons.KleeMinty.RealPolytope
import UWCommons.KleeMinty.Simplex

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Exponential lower bounds for real simplex height

The normalized Chvátal trajectory is a symmetric simplex path in the
class of simple real `d`-polytopes with `2 * d` facets.
`normalized_symmetricSimplexPath` identifies this trajectory with the
reflected order (31). Its strict gradient comparisons follow directly
from `abs_reflectedFacetGradient_flipChoice`, which computes the magnitude
of every edge gradient in the scaled facet units. The comparison (33)
between dimensions is established separately by
`abs_reflectedFacetGradient_last_lt_scaled_prefix`. The path length proves
equation (36) of Klee and Minty, *How Good Is the Simplex Algorithm?*,
*Inequalities III* (1972), §8, p. 174, and also bounds the increasing-path
height introduced in §2. In the paper's notation the full claim (36) is
`Ξ(d, 2d) ≥ 2 ^ d - 1` for every positive dimension `d`, where `Ξ(d, m)`
maximizes simplex-path length over simple real `d`-polytopes with `m` facets,
affine facet presentations, and nonconstant affine objectives.
-/

public section

namespace UWCommons.KleeMinty

open Set DeformedCube Chvatal ConvexGeometry

/-- For each positive dimension `d`, the normalized Chvátal cube is a simple
real `d`-polytope with `d + d` facets. Its Hamiltonian simplex path has length
`2 ^ d - 1`, runs from a global objective minimum to a global maximum, and
is strict in both directions with the same facet variables. -/
theorem real_symmetric_simplex_path_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (facetVar : Fin (d + d) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (2 ^ d - 1 + 1) → Fin d → ℝ),
      Convex.IsPolytope P ∧ HamiltonianSimplexPath P objective facetVar path ∧
        SymmetricSimplexPath P objective facetVar path ∧
        IsLeast (objective '' P) (objective (path 0)) ∧
        IsGreatest (objective '' P) (objective (path (Fin.last (2 ^ d - 1)))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hrun := normalized_dantzig_worst_case (K := ℝ) (n + 1)
  have hpath := normalized_hamiltonian_simplex_path (K := ℝ) n
  refine ⟨feasibleSet (1 / 10 : ℝ) (n + 1),
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)).toAffineMap,
    dictionaryFacetVariable, fun i => normalizedVisit (K := ℝ) (n + 1) i,
    isPolytope_feasibleSet tenth_nonneg tenth_lt_half.le, hpath, normalized_symmetricSimplexPath n,
    ⟨mem_image_of_mem _ (hpath.vertices 0).1, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change normalizedVisit (K := ℝ) (n + 1) 0 (Fin.last n) ≤ x (Fin.last n)
    by_cases he : x = normalizedVisit (K := ℝ) (n + 1) 0
    · rw [he]
    · exact (hrun.start_strict_minimum (Fin.last n) rfl hx he).le
  · change IsGreatest ((fun x : Fin (n + 1) → ℝ => x (Fin.last n)) '' feasibleSet (1 / 10) (n + 1))
      (normalizedVisit (K := ℝ) (n + 1) (2 ^ (n + 1) - 1) (Fin.last n))
    rw [hrun.terminal (Fin.last n) rfl]
    exact hrun.optimal (Fin.last n) rfl

/-- For each positive dimension `d`, a simple real `d`-polytope with `d + d`
facets has a strict Hamiltonian simplex path of length `2 ^ d - 1`. -/
theorem real_simplex_path_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (facetVar : Fin (d + d) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (2 ^ d - 1 + 1) → Fin d → ℝ),
      Convex.IsPolytope P ∧ HamiltonianSimplexPath P objective facetVar path := by
  obtain ⟨P, objective, facetVar, path, hpoly, hpath, _, _, _⟩ :=
    real_symmetric_simplex_path_lower_bound d hd
  exact ⟨P, objective, facetVar, path, hpoly, hpath⟩

/-- The normalized Chvátal cube attains the length `2 ^ d - 1` even with the
symmetric rule of p. 172, using the same positive scaling in both directions. -/
theorem two_pow_sub_one_mem_realSymmetricSimplexPathLengths (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ∈ realSymmetricSimplexPathLengths d (2 * d) := by
  obtain ⟨P, objective, facetVar, path, hpoly, h, hsymm, _, _⟩ :=
    real_symmetric_simplex_path_lower_bound d hd
  have hlength : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  let i : Fin (2 ^ d - 1) := ⟨0, hlength⟩
  have hlt := (h.step i).objective_lt
  have hobj : (objective '' P).Nontrivial :=
    ⟨_, mem_image_of_mem _ (h.vertices i.castSucc).1,
      _, mem_image_of_mem _ (h.vertices i.succ).1, hlt.ne⟩
  change 2 ^ d - 1 ∈ realSymmetricSimplexPathLengths d (2 * d)
  rw [two_mul]
  exact ⟨P, objective, facetVar, path, hpoly, h.toSimplexPresentation, hobj, hsymm⟩

/-- The symmetric simplex height has the exponential lower bound in class
`(d, 2d)`, witnessed by the strict reflected path (31) in the normalized
cube family. -/
theorem two_pow_sub_one_le_realSymmetricSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSymmetricSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSymmetricSimplexPathLengths d hd
  exact (isGreatest_realSymmetricSimplexHeight ⟨_, h⟩).2 h

/-- The witness for equation (36), p. 174. For every positive dimension `d`,
the normalized Chvátal cube attains length `2 ^ d - 1` in class `(d, 2d)`. -/
theorem two_pow_sub_one_mem_realSimplexPathLengths (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ∈ realSimplexPathLengths d (2 * d) :=
  realSymmetricSimplexPathLengths_subset d (2 * d)
    (two_pow_sub_one_mem_realSymmetricSimplexPathLengths d hd)

/-- Klee–Minty (36) in the paper's class-height notation,
`2 ^ d - 1 ≤ Ξ(d, 2d)` for every positive dimension `d`. The length set
allows ties as in the ordinary rule on pp. 171–172. For the unambiguous rule,
`real_symmetric_simplex_path_lower_bound` supplies a completed strict run
between global extrema, and `two_pow_sub_one_le_realSymmetricSimplexHeight`
gives the bound even with the strict reversal requirement. -/
theorem two_pow_sub_one_le_realSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSimplexPathLengths d hd
  exact (isGreatest_realSimplexHeight ⟨_, h⟩).2 h

/-- Klee and Minty, §4, p. 162, `H(d, 2d) ≥ 2 ^ d - 1` for every positive
dimension. The projected simplex run also witnesses this increasing-path bound. -/
theorem two_pow_sub_one_le_realIncreasingHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realIncreasingHeight d (2 * d) :=
  (two_pow_sub_one_le_realSimplexHeight d hd).trans
    realSimplexHeight_le_realIncreasingHeight

end UWCommons.KleeMinty
