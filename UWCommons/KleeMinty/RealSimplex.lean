module

public import Mathlib.Basic.Real.Basic
public import UWCommons.KleeMinty.GeometricSimplex
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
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

open Set DeformedCube Chvatal

/-- The lengths of simplex paths on simple real polytopes of class `(d, m)`
in §7, pp. 171–172. The finite hull gives a polytope, the presentation
specifies one affine variable for each facet, and the objective is
nonconstant on the polytope. The paths can start at any vertex. -/
@[expose] def realSimplexPathLengths (d m : ℕ) : Set ℕ :=
  {length | ∃ (P : Set (Fin d → ℝ)) (V : Set (Fin d → ℝ))
      (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (facetVar : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (length + 1) → Fin d → ℝ),
      V.Finite ∧ P = convexHull ℝ V ∧ SimplexPresentation P facetVar ∧
        (objective '' P).Nontrivial ∧ SimplexPath P objective facetVar path}

/-- Klee and Minty's class simplex height `Ξ(d, m)` on classes admitting
a simplex path. Its supremum is a maximum whenever the length set is nonempty. -/
noncomputable def realSimplexHeight (d m : ℕ) : ℕ := sSup (realSimplexPathLengths d m)

/-- Each length is below `2 ^ m`, using the vanishing sets of the `m`
facet variables to distinguish all visits. -/
theorem finite_realSimplexPathLengths (d m : ℕ) : (realSimplexPathLengths d m).Finite := by
  refine (finite_lt_nat (2 ^ m)).subset ?_
  rintro length ⟨_, _, _, _, _, _, _, hP, _, h⟩
  exact h.length_succ_le_two_pow hP.presentation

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
  exact ⟨P, range path, objective, facetVar, path, finite_range _, h.polytope,
    h.toSimplexPresentation, hobj, h.toGeometricSimplexPath.toSimplexPath⟩

/-- Klee–Minty (36) in the paper's class-height notation,
`2 ^ d - 1 ≤ Ξ(d, 2d)` for every positive dimension `d`. -/
theorem two_pow_sub_one_le_realSimplexHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realSimplexHeight d (2 * d) := by
  have h := two_pow_sub_one_mem_realSimplexPathLengths d hd
  exact (isGreatest_realSimplexHeight ⟨_, h⟩).2 h

end UWCommons.KleeMinty
