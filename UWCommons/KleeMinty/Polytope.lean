module

public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.Hull
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex hulls of the Klee–Minty faces

The face classification and the convex hull presentation identify each nonempty
face of the normalized cube as the convex hull of its compatible endpoint points.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

private theorem face_eq_convexHull_inter {F P s : Set (Fin n → K)}
    (hF : IsExtreme K P F) (hconvex : Convex K F) (hP : P = convexHull K s) :
    F = convexHull K (s ∩ F) := by
  refine Subset.antisymm ?_ (convexHull_min inter_subset_right hconvex)
  intro x hx
  exact hF.convexHull_inter_subset hP.symm.subset ⟨hP.subset (hF.subset hx), hx⟩

private theorem range_endpointPoint_inter_coordinateFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) :
    range (endpointPointOver ε) ∩ coordinateFace ε a =
      endpointPointOver ε '' {b | ∀ i c, a i = some c → b i = c} := by
  rw [← image_preimage_eq_range_inter]
  congr 1
  ext b
  exact endpointPoint_mem_coordinateFace_iff hε₀ hε a b

/-- A coordinate face is the convex hull of the endpoint points satisfying its
assigned bounds. -/
theorem coordinateFace_eq_convexHull (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) :
    coordinateFace ε a = convexHull K (endpointPointOver ε '' {b | ∀ i c, a i = some c → b i = c}) := by
  rw [← range_endpointPoint_inter_coordinateFace hε₀ hε a]
  exact face_eq_convexHull_inter (isExtreme_coordinateFace ε a) (convex_coordinateFace ε a)
    (feasibleSet_eq_convexHull_endpointPoints hε₀ hε)

/-- A nonempty geometric face is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_nonemptyFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) : convexHull K (F.val.extremePoints K) = F.val := by
  have hhull : convexHull K ((feasibleSet ε n).extremePoints K) = feasibleSet ε n := by
    have heq : (feasibleSet ε n).extremePoints K = range (endpointPointOver ε) := by
      ext x
      exact mem_extremePoints_iff hε₀ hε
    rw [heq, feasibleSet_eq_convexHull_endpointPoints hε₀ hε]
  have hext := F.property.2.2
  rw [hext.extremePoints_eq, inter_comm]
  exact (face_eq_convexHull_inter hext F.property.2.1 hhull.symm).symm

end UWCommons.KleeMinty.DeformedCube
