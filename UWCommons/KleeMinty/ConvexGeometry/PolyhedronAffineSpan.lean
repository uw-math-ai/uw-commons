module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import UWCommons.KleeMinty.Convex
import Mathlib.Tactic.NormNum
import UWCommons.KleeMinty.ConvexGeometry.Polyhedron.AffineSpan
import UWCommons.KleeMinty.Parameters

/-!
# Full dimensionality of the normalized cube

The normalized cube's full-dimensionality theorem lives in the canonical
`ConvexGeometry` namespace. Keeping the geometric statement here avoids a
second top-level compatibility module for the same result.
-/

public section

open Set

namespace UWCommons.ConvexGeometry

open UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ε : K} {n : ℕ}

/-- The midpoint of each successive interval makes every defining inequality
strict, so the feasible region has full affine span. -/
theorem affineSpan_feasibleSet_eq_top (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    affineSpan K (feasibleSet ε n) = ⊤ := by
  let t : Fin n → K := fun _ => 1 / 2
  have ht (i : Fin n) : t i ∈ Icc 0 1 := by
    norm_num [t, mem_Icc]
  rw [feasibleSet_eq_polyhedron]
  have hfeas : parameterPoint ε t ∈ feasibleSet ε n := feasible_parameterPoint hε₀ hε ht
  rw [feasibleSet_eq_polyhedron] at hfeas
  apply ConvexGeometry.affineSpan_polyhedron_eq_top hfeas
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨i, b⟩ hib
  have he := (mem_activeSet_parameterPoint_iff hε₀ hε ht i b).mp hib
  cases b <;> norm_num [t, endpointParameter] at he

end UWCommons.ConvexGeometry
