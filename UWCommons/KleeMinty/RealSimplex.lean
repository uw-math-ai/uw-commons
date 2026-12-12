module

public import UWCommons.KleeMinty.SimpleRealPolytope
public import UWCommons.KleeMinty.GeometricSimplex
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import UWCommons.KleeMinty.Simplex
import UWCommons.KleeMinty.PathLength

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

/-- The same class of polytopes and presentations, with a strict rule in both
directions, as in the definition of `Ξₛ(d, m)` on p. 172. -/
@[expose] def realSymmetricSimplexPathLengths (d m : ℕ) : Set ℕ :=
  {length | ∃ (P : Set (Fin d → ℝ))
      (objective : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (facetVar : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (path : Fin (length + 1) → Fin d → ℝ),
      Convex.IsPolytope P ∧ SimplexPresentation P facetVar ∧
        (objective '' P).Nontrivial ∧ SymmetricSimplexPath P objective facetVar path}

/-- Klee and Minty's symmetric simplex height `Ξₛ(d, m)`. -/
noncomputable def realSymmetricSimplexHeight (d m : ℕ) : ℕ :=
  sSup (realSymmetricSimplexPathLengths d m)

theorem realSymmetricSimplexPathLengths_subset (d m : ℕ) :
    realSymmetricSimplexPathLengths d m ⊆ realSimplexPathLengths d m := by
  rintro length ⟨P, objective, facetVar, path, hpoly, hpres, hobj, h⟩
  exact ⟨P, objective, facetVar, path, hpoly, hpres, hobj,
    h.toGeometricSimplexPath.toSimplexPath⟩

/-- The `d` vanishing variables distinguish all visits, so each length is
strictly less than `m.choose d`. -/
theorem finite_realSimplexPathLengths (d m : ℕ) : (realSimplexPathLengths d m).Finite := by
  refine (finite_lt_nat (m.choose d)).subset ?_
  rintro length ⟨_, _, _, _, _, hP, _, h⟩
  exact h.length_succ_le_choose hP

theorem isGreatest_realSimplexHeight {d m : ℕ} (h : (realSimplexPathLengths d m).Nonempty) :
    IsGreatest (realSimplexPathLengths d m) (realSimplexHeight d m) :=
  h.isGreatest_csSup (finite_realSimplexPathLengths d m)

/-- Symmetric simplex height is attained in every class with a symmetric path. -/
theorem isGreatest_realSymmetricSimplexHeight {d m : ℕ}
    (h : (realSymmetricSimplexPathLengths d m).Nonempty) :
    IsGreatest (realSymmetricSimplexPathLengths d m) (realSymmetricSimplexHeight d m) :=
  h.isGreatest_csSup ((finite_realSimplexPathLengths d m).subset (realSymmetricSimplexPathLengths_subset d m))

/-- Klee and Minty, p. 172, `Ξₛ(d, m) ≤ Ξ(d, m)` in every class admitting a
symmetric simplex path. -/
theorem realSymmetricSimplexHeight_le_realSimplexHeight {d m : ℕ}
    (h : (realSymmetricSimplexPathLengths d m).Nonempty) :
    realSymmetricSimplexHeight d m ≤ realSimplexHeight d m :=
  (isGreatest_realSimplexHeight (h.mono (realSymmetricSimplexPathLengths_subset d m))).2
    (realSymmetricSimplexPathLengths_subset d m (isGreatest_realSymmetricSimplexHeight h).1)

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
  exact ⟨P, objective, dictionaryFacetVariable, path, hpolytope, h.toSimplexPresentation, hobj,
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

/-- Lengths of the increasing edge paths used in the definition of `H(d, m)`
in §2, pp. 160–161. The objective is a linear functional; the vertices may
start anywhere on the polytope. -/
@[expose] def realIncreasingPathLengths (d m : ℕ) : Set ℕ :=
  {length | ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (path : Fin (length + 1) → Fin d → ℝ),
      SimpleRealPolytope P m ∧ (∀ i, path i ∈ P.extremePoints ℝ) ∧
        StrictMono (objective ∘ path) ∧
        ∀ i : Fin length, SegmentAdjacent ℝ P (path i.castSucc) (path i.succ)}

/-- Klee and Minty's class height `H(d, m)` for increasing edge paths. -/
noncomputable def realIncreasingHeight (d m : ℕ) : ℕ := sSup (realIncreasingPathLengths d m)

theorem finite_realIncreasingPathLengths (d m : ℕ) : (realIncreasingPathLengths d m).Finite := by
  refine (finite_lt_nat (m.choose d)).subset ?_
  rintro length ⟨P, objective, path, hP, hv, hmono, _⟩
  obtain ⟨_, hpres⟩ := hP.exists_simplexPresentation
  obtain ⟨hfinite, hcard⟩ := hpres.finite_extremePoints_and_ncard_le_choose
  exact (PathLength.path_length_lt_ncard hfinite hv hmono).trans_le hcard

theorem isGreatest_realIncreasingHeight {d m : ℕ} (h : (realIncreasingPathLengths d m).Nonempty) :
    IsGreatest (realIncreasingPathLengths d m) (realIncreasingHeight d m) :=
  h.isGreatest_csSup (finite_realIncreasingPathLengths d m)

/-- Each simplex path is an increasing edge path in the corresponding class.
Removing the constant of the affine objective preserves its strict order. -/
theorem realSimplexPathLengths_subset_realIncreasingPathLengths (d m : ℕ) :
    realSimplexPathLengths d m ⊆ realIncreasingPathLengths d m := by
  rintro length ⟨P, objective, vars, path, hpoly, hpres, _, hpath⟩
  refine ⟨P, objective.linear, path, hpres.simpleRealPolytope hpoly, hpath.vertices, ?_, ?_⟩
  · intro i j hij
    have heval (x : Fin d → ℝ) : objective.linear x = objective x - objective 0 := by
      simpa only [vsub_eq_sub, sub_zero] using objective.linear_apply_vsub x 0
    change objective.linear (path i) < objective.linear (path j)
    simp only [heval, sub_lt_sub_iff_right]
    exact hpath.increasing hij
  · intro i
    obtain ⟨_, _, _, hedge, _⟩ := hpath.step i
    exact hedge

/-- Klee and Minty, §2, p. 161, `Ξ(d, m) ≤ H(d, m)` in every class admitting
a simplex path. -/
theorem realSimplexHeight_le_realIncreasingHeight {d m : ℕ}
    (h : (realSimplexPathLengths d m).Nonempty) :
    realSimplexHeight d m ≤ realIncreasingHeight d m :=
  (isGreatest_realIncreasingHeight (h.mono (realSimplexPathLengths_subset_realIncreasingPathLengths d m))).2
    (realSimplexPathLengths_subset_realIncreasingPathLengths d m (isGreatest_realSimplexHeight h).1)

/-- Klee and Minty, §4, p. 162, `H(d, 2d) ≥ 2 ^ d - 1` for every positive
dimension. The projected simplex run also witnesses this increasing-path bound. -/
theorem two_pow_sub_one_le_realIncreasingHeight (d : ℕ) (hd : 0 < d) :
    2 ^ d - 1 ≤ realIncreasingHeight d (2 * d) :=
  (two_pow_sub_one_le_realSimplexHeight d hd).trans
    (realSimplexHeight_le_realIncreasingHeight ⟨_, two_pow_sub_one_mem_realSimplexPathLengths d hd⟩)

end UWCommons.KleeMinty
