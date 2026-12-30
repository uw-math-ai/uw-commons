module

public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig

/-! # Entering and leaving conditions for Frontier's Dantzig step

The wrapper below preserves Frontier's smallest-index tie clauses for both the
entering and leaving selections.
-/

public section

open Cslib.Algorithms.Lean.Simplex

namespace UWCommons.Simplex

variable {K : Type*} [Field K] [LinearOrder K]

/-- A selected Dantzig pivot enters a positive maximal reduced cost and leaves a
limiting row of minimum ratio. The signs and basis memberships apply to the
dictionary before pivoting. -/
theorem dantzigStep_pivot_facts {ι : Type*} [Fintype ι] [LinearOrder ι]
    {D : Dictionary ι K} {r s : ι} (h : D.dantzigStep = .pivot r s) :
    s ∉ D.basis ∧ 0 < D.objCoeff s ∧ (∀ u ∉ D.basis, D.objCoeff u ≤ D.objCoeff s) ∧
      (∀ u ∉ D.basis, D.objCoeff u = D.objCoeff s → s ≤ u) ∧
      r ∈ D.basis ∧ D.coeff r s < 0 ∧
      (∀ u ∈ D.basis, D.coeff u s < 0 → D.ratio s r ≤ D.ratio s u) ∧
      (∀ u ∈ D.basis, D.coeff u s < 0 → D.ratio s u = D.ratio s r → r ≤ u) := by
  obtain ⟨he, hl⟩ := D.dantzigStep_eq_pivot_iff.mp h
  obtain ⟨hs, hpos, hmax, hleast⟩ := D.dantzigEntering_eq_some_iff.mp he
  obtain ⟨hr, hc, hmin, hleast'⟩ := D.blandLeaving_eq_some_iff.mp hl
  exact ⟨hs, hpos, hmax, hleast, hr, hc, hmin, hleast'⟩

end UWCommons.Simplex
