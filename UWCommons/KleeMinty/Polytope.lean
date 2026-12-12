module

public import UWCommons.KleeMinty.Faces
public import UWCommons.KleeMinty.Hull
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex hulls of the Klee–Minty faces

The face classification and the convex hull presentation from §4 of
*How Good Is the Simplex Algorithm?* identify each nonempty face as the
convex hull of its compatible endpoint points.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

private theorem range_endpointPoint_inter_coordinateFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) :
    range (endpointPoint ε) ∩ coordinateFace ε a =
      endpointPoint ε '' {b | ∀ i c, a i = some c → b i = c} := by
  ext x
  constructor
  · rintro ⟨⟨b, rfl⟩, hb⟩
    exact ⟨b, (endpointPoint_mem_coordinateFace_iff hε₀ hε a b).mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, (endpointPoint_mem_coordinateFace_iff hε₀ hε a b).mpr hb⟩

/-- A coordinate face is the convex hull of the endpoint points satisfying its
assigned bounds. -/
theorem coordinateFace_eq_convexHull (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Option Bool) :
    coordinateFace ε a = convexHull K (endpointPoint ε '' {b | ∀ i c, a i = some c → b i = c}) := by
  rw [← range_endpointPoint_inter_coordinateFace hε₀ hε a]
  have hface := isExtreme_coordinateFace ε a
  have hhull := feasibleSet_eq_convexHull_endpointPoints (n := n) hε₀ hε
  refine Subset.antisymm ?_ (convexHull_min inter_subset_right (convex_coordinateFace ε a))
  intro x hx
  exact hface.convexHull_inter_subset hhull.symm.subset ⟨hhull.subset (hface.subset hx), hx⟩

/-- A nonempty geometric face is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_nonemptyFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) : convexHull K (F.val.extremePoints K) = F.val := by
  obtain ⟨a, hF, _⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F.val).mp F.property
  rw [hF]
  refine Eq.trans ?_ (coordinateFace_eq_convexHull hε₀ hε a).symm
  congr 1
  ext x
  rw [mem_extremePoints_coordinateFace_iff hε₀ hε]
  simp only [Set.mem_image, Set.mem_ofPred_eq, and_comm]

end UWCommons.KleeMinty.DeformedCube
