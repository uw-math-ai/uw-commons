module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-! # Restricting a polyhedron to active constraints -/

public section

open Set

namespace UWCommons.KleeMinty.ConvexGeometry

variable {K E ι : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]

/-- The points of a polyhedron where every constraint in `A` is tight. -/
@[expose] def tightFace (f : ι → Module.Dual K E) (c : ι → K) (A : Set ι) : Set E :=
  {x ∈ TauCeti.polyhedron f c | A ⊆ TauCeti.activeSet f c x}

@[simp] theorem tightFace_empty (f : ι → Module.Dual K E) (c : ι → K) :
    tightFace f c ∅ = TauCeti.polyhedron f c := by
  ext x
  simp [tightFace]

variable [IsStrictOrderedRing K]

/-- Imposing the tight equations amounts to intersecting with affine hyperplanes. -/
theorem convex_tightFace (f : ι → Module.Dual K E) (c : ι → K) (A : Set ι) :
    Convex K (tightFace f c A) := by
  have h : tightFace f c A = TauCeti.polyhedron f c ∩ ⋂ i ∈ A, {x | f i x = c i} := by
    ext x
    simp only [tightFace, mem_ofPred_eq, mem_inter_iff, mem_iInter, subset_def, TauCeti.mem_activeSet]
  rw [h]
  exact TauCeti.convex_polyhedron.inter (convex_iInter₂ fun i _ => convex_hyperplane (f i).isLinear _)

/-- If an interior point of a feasible segment satisfies the tight equations,
then both endpoints do too, by Tau Ceti's active-set face lemma. -/
theorem isExtreme_tightFace (f : ι → Module.Dual K E) (c : ι → K) (A : Set ι) :
    IsExtreme K (TauCeti.polyhedron f c) (tightFace f c A) :=
  TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet A

end UWCommons.KleeMinty.ConvexGeometry
