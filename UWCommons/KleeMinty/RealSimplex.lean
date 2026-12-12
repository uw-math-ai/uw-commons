module

public import Mathlib.Basic.Real.Basic
public import UWCommons.KleeMinty.Simplex

/-!
# The real simplex lower bound

The Klee–Minty simplex-path lower bound `Ξ(d, 2d) ≥ 2 ^ d - 1` asks for
a full-dimensional simple real polytope with `2 * d` facets supporting
a simplex path of at least `2 ^ d - 1` steps in each positive dimension `d`.
The normalized simplex trajectory supplies a witness of exactly that length.
The inherited locator in Klee and Minty's *How Good Is the Simplex Algorithm?*
is §8, p. 174, equation (36), unverified against the source scan.
-/

public section

namespace UWCommons.KleeMinty

open DeformedCube Chvatal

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

end UWCommons.KleeMinty
