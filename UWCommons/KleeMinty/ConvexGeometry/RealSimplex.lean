module

public import UWCommons.KleeMinty.ConvexGeometry.GeometricSimplex
public import UWCommons.KleeMinty.ConvexGeometry.SimpleRealPolytope
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import UWCommons.KleeMinty.ConvexGeometry.PathLength
import UWCommons.KleeMinty.ConvexGeometry.RealFacetPresentation

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Class heights of real polytopes

The simplex and symmetric simplex heights in Klee and Minty,
*How Good Is the Simplex Algorithm?*, §7, pp. 171–172, range over the
simple real polytopes of class `(d, m)`. On pp. 171–172 a simplex path
is an increasing objective path whose entering coefficient is maximal
among all neighboring vertices. The gradient quotient in `SimplexPath`
gives that coefficient by `SimplexPresentation.isSimplexStepWith_iff_coefficients`.
A symmetric path has a strict coefficient maximum in both directions,
using the same facet variables with the objective negated on reversal.
Section 2, pp. 160–161, defines the corresponding height over all
increasing edge paths.
-/

public section

namespace UWCommons.ConvexGeometry

open Set

/-- The lengths of simplex paths on simple real polytopes of class `(d, m)`
in §§2 and 7, pp. 160 and 171–172. A finite convex hull is compact by
`Convex.IsPolytope.isCompact`. The geometric class gives full dimension and
simplicity. The presentation provides one nonconstant affine variable per
facet by `SimplexPresentation.facetVariable_image_nontrivial`. The condition
`(objective '' P).Nontrivial` is the requirement on p. 171 that the affine
objective be nonconstant on the whole polytope. This length set admits paths
from any vertex, including prefixes that have not reached an optimum, and
allows any maximizing choice when gradients tie. For (36) the normalized
cube supplies a strict path between the global extrema. -/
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
  rintro length ⟨P, objective, facetVar, path, hclass, hpres, hobj, h⟩
  exact ⟨P, objective, facetVar, path, hclass, hpres, hobj,
    GeometricSimplexPath.toSimplexPath h.toGeometricSimplexPath⟩

/-- The `d` vanishing variables distinguish all visits, so each length is
strictly less than `m.choose d`. -/
theorem realSimplexPathLength_lt_choose {d m length : ℕ}
    (h : length ∈ realSimplexPathLengths d m) : length < m.choose d := by
  obtain ⟨_, _, _, _, _, hP, _, hpath⟩ := h
  change length + 1 ≤ m.choose d
  simpa only [Nat.card_fin, Module.finrank_fin_fun] using hpath.length_succ_le_choose hP

theorem finite_realSimplexPathLengths (d m : ℕ) : (realSimplexPathLengths d m).Finite :=
  (finite_lt_nat (m.choose d)).subset fun _ h => realSimplexPathLength_lt_choose h

theorem isGreatest_realSimplexHeight {d m : ℕ} (h : (realSimplexPathLengths d m).Nonempty) :
    IsGreatest (realSimplexPathLengths d m) (realSimplexHeight d m) :=
  h.isGreatest_csSup (finite_realSimplexPathLengths d m)

/-- The class height is bounded by the number of possible sets of active
facets, minus one. Empty classes have height zero. -/
theorem realSimplexHeight_le_choose_sub_one (d m : ℕ) :
    realSimplexHeight d m ≤ m.choose d - 1 := by
  by_cases h : (realSimplexPathLengths d m).Nonempty
  · exact Nat.le_sub_of_add_le (realSimplexPathLength_lt_choose (isGreatest_realSimplexHeight h).1)
  · simp [realSimplexHeight, Set.not_nonempty_iff_eq_empty.mp h]

/-- Symmetric simplex height is attained in every class with a symmetric path. -/
theorem isGreatest_realSymmetricSimplexHeight {d m : ℕ}
    (h : (realSymmetricSimplexPathLengths d m).Nonempty) :
    IsGreatest (realSymmetricSimplexPathLengths d m) (realSymmetricSimplexHeight d m) :=
  h.isGreatest_csSup ((finite_realSimplexPathLengths d m).subset (realSymmetricSimplexPathLengths_subset d m))

/-- Klee and Minty, pp. 161 and 172, `Ξₛ(d, m) ≤ Ξ(d, m)`.
An empty length set contributes height zero. -/
theorem realSymmetricSimplexHeight_le_realSimplexHeight {d m : ℕ} :
    realSymmetricSimplexHeight d m ≤ realSimplexHeight d m :=
  csSup_le_csSup' (finite_realSimplexPathLengths d m).bddAbove
    (realSymmetricSimplexPathLengths_subset d m)

/-- Lengths of increasing edge paths restricted to the simple, full-dimensional
polytopes of class `(d, m)`. Every witness qualifies for the increasing-path
lower bound `H(d, m)` of §2, pp. 160–161. The objective is a linear functional
and the path may start at any vertex. -/
@[expose] def realIncreasingPathLengths (d m : ℕ) : Set ℕ :=
  {length | ∃ (P : Set (Fin d → ℝ)) (objective : (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (path : Fin (length + 1) → Fin d → ℝ),
      SimpleRealPolytope P m ∧ (∀ i, path i ∈ P.extremePoints ℝ) ∧
        StrictMono (objective ∘ path) ∧
        ∀ i : Fin length, SegmentAdjacent ℝ P (path i.castSucc) (path i.succ)}

/-- Increasing edge-path height over the simple polytopes used here. -/
noncomputable def realIncreasingHeight (d m : ℕ) : ℕ := sSup (realIncreasingPathLengths d m)

theorem finite_realIncreasingPathLengths (d m : ℕ) : (realIncreasingPathLengths d m).Finite := by
  refine (finite_lt_nat (m.choose d)).subset ?_
  rintro length ⟨P, objective, path, hP, hv, hmono, _⟩
  obtain ⟨_, hpres⟩ := hP.exists_simplexPresentation
  obtain ⟨hfinite, hcard⟩ := hpres.finite_extremePoints_and_ncard_le_choose
  rw [Nat.card_fin, Module.finrank_fin_fun] at hcard
  exact (PathLength.path_length_lt_ncard hfinite hv hmono).trans_le hcard

theorem isGreatest_realIncreasingHeight {d m : ℕ} (h : (realIncreasingPathLengths d m).Nonempty) :
    IsGreatest (realIncreasingPathLengths d m) (realIncreasingHeight d m) :=
  h.isGreatest_csSup (finite_realIncreasingPathLengths d m)

/-- Each simplex path is an increasing edge path in the corresponding class.
Removing the constant of the affine objective preserves its strict order. -/
theorem realSimplexPathLengths_subset_realIncreasingPathLengths (d m : ℕ) :
    realSimplexPathLengths d m ⊆ realIncreasingPathLengths d m := by
  rintro length ⟨P, objective, vars, path, hpolytope, hpres, _, hpath⟩
  refine ⟨P, objective.linear, path, Nat.card_fin m ▸ hpres.simpleRealPolytope hpolytope,
    hpath.vertices, ?_, ?_⟩
  · intro i j hij
    have heval (x : Fin d → ℝ) : objective.linear x = objective x - objective 0 := by
      simpa only [vsub_eq_sub, sub_zero] using objective.linear_apply_vsub x 0
    change objective.linear (path i) < objective.linear (path j)
    simp only [heval, sub_lt_sub_iff_right]
    exact hpath.increasing hij
  · intro i
    obtain ⟨_, _, _, hedge, _⟩ := hpath.step i
    exact hedge

/-- Simplex height is bounded by increasing-path height on the same class of
simple real polytopes. This gives the comparison `Ξ(d, m) ≤ H(d, m)` of
Klee and Minty, §§2 and 7, pp. 160–161 and 171–172. Any broader increasing-path
class containing the simple polytopes has the same inequality by inclusion.
An empty length set contributes height zero. -/
theorem realSimplexHeight_le_realIncreasingHeight {d m : ℕ} :
    realSimplexHeight d m ≤ realIncreasingHeight d m :=
  csSup_le_csSup' (finite_realIncreasingPathLengths d m).bddAbove
    (realSimplexPathLengths_subset_realIncreasingPathLengths d m)

end UWCommons.ConvexGeometry
