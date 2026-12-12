module

public import UWCommons.KleeMinty.Coordinates
public import UWCommons.KleeMinty.ChvatalDictionary
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Dictionary solutions in normalized coordinates

The Chvátal slack variables survive normalization as scaled distances to the
upper coordinate bounds. This makes zeros of nonbasic variables precisely tight
geometric constraints. The dictionary equations, feasibility, and objective all
commute with the correspondence, for any dictionary equivalent to the initial
slack dictionary. Pivot selection is performed in Chvátal's dictionary units.
-/

public section

open Set Matrix Cslib.Algorithms.Lean.Simplex

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Chvatal

open DeformedCube

variable {n : ℕ}

/-- Normalize the original variables of a dictionary solution. This is linear
on the whole dictionary variable space, so it can also transport directions. -/
def projectDictionary (n : ℕ) : (Fin (n + n) → K) →ₗ[K] (Fin n → K) :=
  (normalization n).toLinearMap.comp
    (LinearMap.pi fun i => LinearMap.proj (Fin.castAdd n i))

@[simp] theorem projectDictionary_apply (z : Fin (n + n) → K) :
    projectDictionary n z = normalize (fun i => z (Fin.castAdd n i)) := by
  simp only [projectDictionary, LinearMap.comp_apply, LinearEquiv.coe_coe, normalization_apply]
  congr 1

/-- Lift a normalized point by applying the inverse triangular coordinate map
and then Cslib Frontier's `withSlack` to Chvátal's program. The two blocks are
the scaled distances to the lower and upper coordinate bounds, respectively. -/
def liftDictionary (y : Fin n → K) : Fin (n + n) → K :=
  withSlack (kleeMintyMatrix n) (kleeMintyRhs n) (denormalize y)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem liftDictionary_castAdd (y : Fin n → K) (i : Fin n) :
    liftDictionary y (Fin.castAdd n i) = scale i * (y i - lowerBound (1 / 10) i y) := by
  rw [liftDictionary, withSlack_castAdd, denormalize]

@[simp] theorem liftDictionary_natAdd (y : Fin n → K) (i : Fin n) :
    liftDictionary y (Fin.natAdd n i) = scale i * (1 - lowerBound (1 / 10) i y - y i) := by
  rw [liftDictionary, withSlack_natAdd, rowSlack_eq_scale_mul_upperSlack, normalize_denormalize]

@[simp] theorem projectDictionary_liftDictionary (y : Fin n → K) :
    projectDictionary n (liftDictionary y) = y := by
  rw [projectDictionary_apply]
  change normalize (fun i => withSlack (kleeMintyMatrix n) (kleeMintyRhs n)
    (denormalize y) (Fin.castAdd n i)) = y
  simp only [withSlack_castAdd, normalize_denormalize]

theorem initialDictionary_feasible (n : ℕ) : (initialDictionary (K := K) n).Feasible := by
  apply (feasible_slackDictionary_iff _ _ _).mpr
  exact fun i => (scale_pos i).le

/-- Frontier's feasible slack solutions correspond to feasible points of the
matrix program under its original-variable embedding. -/
theorem withSlack_mem_initialDictionary_feasibleSet_iff (x : Fin n → K) :
    withSlack (kleeMintyMatrix n) (kleeMintyRhs n) x ∈
      (initialDictionary n).feasibleSet ↔ x ∈ chvatalFeasibleSet n :=
  withSlack_mem_feasibleSet_iff _ _ _ x

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The lifted point satisfies the dictionary equations even if it lies outside the cube. -/
theorem isSolution_liftDictionary {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (y : Fin n → K) :
    D.IsSolution (liftDictionary y) :=
  (hD.isSolution_iff _).mp (isSolution_withSlack _ _ _ _)

/-- Projecting and lifting recovers every solution of a dictionary equivalent to the start. -/
theorem liftDictionary_projectDictionary {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) {z : Fin (n + n) → K} (hz : D.IsSolution z) :
    liftDictionary (projectDictionary n z) = z := by
  rw [projectDictionary_apply, liftDictionary, denormalize_normalize]
  exact (eq_withSlack_of_isSolution _ _ _ ((hD.isSolution_iff z).mpr hz)).symm

/-- The lifted point is nonnegative and satisfies the dictionary exactly when it is feasible
in the normalized intervals. -/
theorem liftDictionary_mem_feasibleSet_iff {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (y : Fin n → K) :
    liftDictionary y ∈ D.feasibleSet ↔ FeasibleOver (1 / 10) y := by
  rw [← (initialDictionary n).feasibleSet_eq hD, liftDictionary,
    withSlack_mem_initialDictionary_feasibleSet_iff, chvatalFeasible_iff, normalize_denormalize]

/-- Projection preserves feasibility for every equivalent dictionary. -/
theorem feasible_projectDictionary {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) {z : Fin (n + n) → K}
    (hz : z ∈ D.feasibleSet) :
    FeasibleOver (1 / 10) (projectDictionary n z) := by
  apply (liftDictionary_mem_feasibleSet_iff hD _).mp
  rw [liftDictionary_projectDictionary hD ((D.mem_feasibleSet).mp hz).1]
  exact hz

/-- In normalized coordinates, every equivalent dictionary parametrizes the same feasible set. -/
theorem projectDictionary_image_feasibleSet {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) :
    projectDictionary n '' D.feasibleSet = feasibleSet (1 / 10) n := by
  refine Set.Subset.antisymm (fun y ⟨z, hz, hzy⟩ => hzy ▸ feasible_projectDictionary hD hz) ?_
  intro y hy
  exact ⟨liftDictionary y, (liftDictionary_mem_feasibleSet_iff hD y).mpr hy,
    projectDictionary_liftDictionary y⟩

/-- A lower endpoint is tight precisely when the original variable vanishes. -/
theorem liftDictionary_castAdd_eq_zero_iff (y : Fin n → K) (i : Fin n) :
    liftDictionary y (Fin.castAdd n i) = 0 ↔ y i = lowerBound (1 / 10) i y := by
  rw [liftDictionary_castAdd, mul_eq_zero, or_iff_right (scale_pos i).ne', sub_eq_zero]

/-- An upper endpoint is tight precisely when the corresponding row slack vanishes. -/
theorem liftDictionary_natAdd_eq_zero_iff (y : Fin n → K) (i : Fin n) :
    liftDictionary y (Fin.natAdd n i) = 0 ↔ y i = 1 - lowerBound (1 / 10) i y := by
  rw [liftDictionary_natAdd, mul_eq_zero, or_iff_right (scale_pos i).ne', sub_eq_zero, eq_comm]

/-- On every solution of an equivalent dictionary, its objective is the scaled last
normalized coordinate. -/
theorem value_eq_scale_mul_projectDictionary_last {D : Dictionary (Fin ((n + 1) + (n + 1))) K}
    (hD : (initialDictionary (n + 1)).Equivalent D) {z : Fin ((n + 1) + (n + 1)) → K}
    (hz : D.IsSolution z) :
    D.value z = scale n * projectDictionary (n + 1) z (Fin.last n) := by
  have hz₀ := (hD.isSolution_iff z).mpr hz
  rw [← hD.value_eq z hz₀, projectDictionary_apply]
  conv_lhs => rw [eq_withSlack_of_isSolution _ _ _ hz₀]
  rw [initialDictionary, value_withSlack, kleeMintyObj_eq_scale_mul_last]

/-- The normalized point of a feasible dictionary is the projection of its basic solution. -/
@[expose] def dictionaryPoint (D : Dictionary (Fin (n + n)) K) : Fin n → K :=
  projectDictionary n D.basicSolution

theorem feasible_dictionaryPoint {D : Dictionary (Fin (n + n)) K}
    (hD : (initialDictionary n).Equivalent D) (hfeas : D.Feasible) :
    FeasibleOver (1 / 10) (dictionaryPoint D) :=
  feasible_projectDictionary hD (D.mem_feasibleSet.mpr ⟨D.isSolution_basicSolution,
    D.feasible_iff_nonneg_basicSolution.mp hfeas⟩)

/-- The dictionary objective constant records the value at its normalized basic point. -/
theorem objConst_eq_scale_mul_dictionaryPoint_last
    {D : Dictionary (Fin ((n + 1) + (n + 1))) K}
    (hD : (initialDictionary (n + 1)).Equivalent D) :
    D.objConst = scale n * dictionaryPoint D (Fin.last n) := by
  rw [← D.value_basicSolution]
  exact value_eq_scale_mul_projectDictionary_last hD D.isSolution_basicSolution

/-- For an equivalent dictionary, a nonbasic original variable makes the lower bound tight. -/
theorem dictionaryPoint_eq_lowerBound_of_notMem_basis
    {D : Dictionary (Fin (n + n)) K} (hD : (initialDictionary n).Equivalent D) {i : Fin n}
    (hi : Fin.castAdd n i ∉ D.basis) :
    dictionaryPoint D i = lowerBound (1 / 10) i (dictionaryPoint D) := by
  apply (liftDictionary_castAdd_eq_zero_iff _ _).mp
  change liftDictionary (projectDictionary n D.basicSolution) (Fin.castAdd n i) = 0
  rw [liftDictionary_projectDictionary hD D.isSolution_basicSolution, D.basicSolution_of_notMem hi]

/-- For an equivalent dictionary, a nonbasic upper-row slack makes the upper bound tight. -/
theorem dictionaryPoint_eq_upperBound_of_notMem_basis
    {D : Dictionary (Fin (n + n)) K} (hD : (initialDictionary n).Equivalent D) {i : Fin n}
    (hi : Fin.natAdd n i ∉ D.basis) :
    dictionaryPoint D i = 1 - lowerBound (1 / 10) i (dictionaryPoint D) := by
  apply (liftDictionary_natAdd_eq_zero_iff _ _).mp
  change liftDictionary (projectDictionary n D.basicSolution) (Fin.natAdd n i) = 0
  rw [liftDictionary_projectDictionary hD D.isSolution_basicSolution, D.basicSolution_of_notMem hi]

namespace Chvatal

/-- Label the original variable by the upper endpoint choice and the row slack
by the lower endpoint choice. The label describes where the variable is basic. -/
@[expose] def endpointBasicVariableEquiv (n : ℕ) : (Fin n × Bool) ≃ Fin (n + n) :=
  (Equiv.prodComm (Fin n) Bool).trans
    ((Equiv.boolProdEquivSum (Fin n)).trans ((Equiv.sumComm (Fin n) (Fin n)).trans finSumFinEquiv))

/-- The variable that is positive at the chosen endpoint of coordinate `i`. -/
@[expose] def endpointBasicVariable (i : Fin n) (b : Bool) : Fin (n + n) :=
  endpointBasicVariableEquiv n (i, b)

@[simp] theorem endpointBasicVariable_false (i : Fin n) :
    endpointBasicVariable i false = Fin.natAdd n i := rfl

@[simp] theorem endpointBasicVariable_true (i : Fin n) :
    endpointBasicVariable i true = Fin.castAdd n i := rfl

/-- The normalized coordinate corresponding to an original variable or its slack. -/
@[expose] def variablePair (u : Fin (n + n)) : Fin n :=
  ((endpointBasicVariableEquiv n).symm u).1

@[simp] theorem variablePair_endpointBasicVariable (i : Fin n) (c : Bool) :
    variablePair (endpointBasicVariable i c) = i :=
  congrArg Prod.fst ((endpointBasicVariableEquiv n).symm_apply_apply (i, c))

@[simp] theorem variablePair_castAdd (i : Fin n) : variablePair (Fin.castAdd n i) = i :=
  variablePair_endpointBasicVariable i true

@[simp] theorem variablePair_natAdd (i : Fin n) : variablePair (Fin.natAdd n i) = i :=
  variablePair_endpointBasicVariable i false

end Chvatal

end UWCommons.KleeMinty
