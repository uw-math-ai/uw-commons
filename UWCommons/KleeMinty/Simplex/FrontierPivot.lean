module

public import UWCommons.KleeMinty.FrontierPivot

/-!
# Deprecated compatibility import

The stable generic projected-pivot API is exported by
`UWCommons.KleeMinty.FrontierPivot`. This historical module path remains as a
compatibility import and is deprecated for new code.
-/

public section

namespace UWCommons.KleeMinty.Simplex

@[deprecated UWCommons.KleeMinty.Chvatal.frontier_dictionaryPoint_pivot (since := "2026-12-31")]
theorem frontier_dictionaryPoint_pivot {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {D : Cslib.Algorithms.Lean.Simplex.Dictionary (Fin (n + n)) K}
    {r s : Fin (n + n)} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (hc : UWCommons.KleeMinty.Chvatal.frontierCoeff D r s ≠ 0) :
    UWCommons.KleeMinty.dictionaryPoint (D.pivot r s) =
      UWCommons.KleeMinty.dictionaryRayPoint D s
        (UWCommons.KleeMinty.Chvatal.frontierRatio D s r) := by
  exact UWCommons.KleeMinty.Chvatal.frontier_dictionaryPoint_pivot hr hs hc

end UWCommons.KleeMinty.Simplex
