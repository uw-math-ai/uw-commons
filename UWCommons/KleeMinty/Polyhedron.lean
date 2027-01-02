module

public import UWCommons.KleeMinty.ConvexGeometry.Polyhedron

/-! Public compatibility import for the Tau Ceti polyhedron
restrictions. The declarations are provided by `UWCommons.KleeMinty.ConvexGeometry.Polyhedron`. -/

public section

namespace UWCommons.KleeMinty

/-- Compatibility alias for the active-constraint face of a polyhedron. -/
abbrev tightFace {K E ι : Type*} [Field K] [LinearOrder K]
    [AddCommGroup E] [Module K E]
    (f : ι → Module.Dual K E) (c : ι → K) (A : Set ι) : Set E :=
  UWCommons.ConvexGeometry.tightFace f c A

@[simp] theorem tightFace_empty_compat {K E ι : Type*} [Field K] [LinearOrder K]
    [AddCommGroup E] [Module K E] (f : ι → Module.Dual K E) (c : ι → K) :
    tightFace f c ∅ = TauCeti.polyhedron f c :=
  UWCommons.ConvexGeometry.tightFace_empty f c

end UWCommons.KleeMinty
