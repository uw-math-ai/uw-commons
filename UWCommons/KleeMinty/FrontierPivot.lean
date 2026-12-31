module

public import UWCommons.KleeMinty.Pivot
public import UWCommons.KleeMinty.FrontierAdapter

/-!
# Stable projected pivot API

This module keeps the geometric ray endpoint theorem behind the same Frontier
adapter boundary as the dictionary equations. It is a reusable generic API
for any dictionary over the normalized coordinate space.
-/

public section

namespace UWCommons.KleeMinty.Chvatal

open Cslib.Algorithms.Lean.Simplex

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {D : Dictionary (Fin (n + n)) K} {r s : Fin (n + n)}

theorem frontier_dictionaryPoint_pivot (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : frontierCoeff D r s ≠ 0) :
    dictionaryPoint (D.pivot r s) = dictionaryRayPoint D s (frontierRatio D s r) := by
  simpa only [frontierRatio, frontierCoeff] using
    (dictionaryPoint_pivot (D := D) hr hs (by simpa only [frontierCoeff] using hc))

end UWCommons.KleeMinty.Chvatal
