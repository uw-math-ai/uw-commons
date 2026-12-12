module

public import UWCommons.KleeMinty.RealSimplex
import UWCommons.KleeMinty.Simplex

/-!
# Exponential lower bounds for real simplex height

The normalized Chvátal trajectory is a symmetric simplex path in the
class of simple real `d`-polytopes with `2 * d` facets. Its length proves
equation (36) of Klee and Minty, *How Good Is the Simplex Algorithm?*,
*Inequalities III* (1972), §8, p. 174, and also bounds the increasing-path
height introduced in §2.
-/

public section

namespace UWCommons.KleeMinty

open Set DeformedCube Chvatal

/-- For each positive dimension `d`, a simple real `d`-polytope with `d + d` facets
has a strict Hamiltonian simplex path of length `2 ^ d - 1`. The witness is the
normalized Chvátal cube with its lifted dictionary variables. -/
theorem real_simplex_path_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (facetVar : Fin (d + d) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (2 ^ d - 1 + 1) → Fin d → ℝ), HamiltonianSimplexPath P objective facetVar path := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨feasibleSet (1 / 10 : ℝ) (n + 1),
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)).toAffineMap,
    dictionaryFacetVariable, fun i => normalizedVisit (K := ℝ) (n + 1) i,
    normalized_hamiltonian_simplex_path n⟩

/-- The normalized Chvátal cube attains the length `2 ^ d - 1` even with the
symmetric rule of p. 172, using the same positive scaling in both directions. -/
theorem two_pow_sub_one_mem_realSymmetricSimplexPathLengths (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ∈ realSymmetricSimplexPathLengths d (2 * d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let d := n + 1
  let P := feasibleSet (1 / 10 : ℝ) d
  let objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (Fin.last n)).toAffineMap
  let path : Fin (2 ^ d - 1 + 1) → Fin d → ℝ := fun i => normalizedVisit d i
  have h : HamiltonianSimplexPath P objective dictionaryFacetVariable path :=
    normalized_hamiltonian_simplex_path n
  have hlength : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  let i : Fin (2 ^ d - 1) := ⟨0, hlength⟩
  have hlt := (h.step i).objective_lt
  have hobj : (objective '' P).Nontrivial :=
    ⟨_, mem_image_of_mem _ (h.vertices i.castSucc).1,
      _, mem_image_of_mem _ (h.vertices i.succ).1, hlt.ne⟩
  change 2 ^ d - 1 ∈ realSymmetricSimplexPathLengths d (2 * d)
  rw [two_mul]
  classical
  have hpolytope : Convex.IsPolytope P := by
    refine ⟨(finite_range path).toFinset, ?_⟩
    rw [Finite.coe_toFinset, ← h.polytope]
  exact ⟨P, objective, dictionaryFacetVariable, path, h.toSimplexPresentation.simpleRealPolytope hpolytope, h.toSimplexPresentation, hobj,
    normalized_symmetricSimplexPath n⟩

/-- The symmetric simplex height already has the exponential lower bound in
class `(d, 2d)`, by the reflected construction (31)–(35), p. 173. -/
theorem two_pow_sub_one_le_realSymmetricSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSymmetricSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSymmetricSimplexPathLengths d hd
  exact (isGreatest_realSymmetricSimplexHeight ⟨_, h⟩).2 h

/-- Equation (36), p. 174. For every positive dimension `d`, the normalized
Chvátal cube supplies the attained length `2 ^ d - 1` in class `(d, 2d)`. -/
theorem two_pow_sub_one_mem_realSimplexPathLengths (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ∈ realSimplexPathLengths d (2 * d) :=
  realSymmetricSimplexPathLengths_subset d (2 * d)
    (two_pow_sub_one_mem_realSymmetricSimplexPathLengths d hd)

/-- Klee–Minty (36) in the paper's class-height notation,
`2 ^ d - 1 ≤ Ξ(d, 2d)` for every positive dimension `d`. -/
theorem two_pow_sub_one_le_realSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSimplexPathLengths d hd
  exact (isGreatest_realSimplexHeight ⟨_, h⟩).2 h

/-- Klee and Minty, §4, p. 162, `H(d, 2d) ≥ 2 ^ d - 1` for every positive
dimension. The projected simplex run also witnesses this increasing-path bound. -/
theorem two_pow_sub_one_le_realIncreasingHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realIncreasingHeight d (2 * d) :=
  (two_pow_sub_one_le_realSimplexHeight d hd).trans
    (realSimplexHeight_le_realIncreasingHeight ⟨_, two_pow_sub_one_mem_realSimplexPathLengths d hd⟩)

end UWCommons.KleeMinty
