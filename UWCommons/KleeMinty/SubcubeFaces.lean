module

public import PaperLib.Combinatorics.SimpleGraph.HammingSubcube
public import UWCommons.KleeMinty.Faces
import Mathlib.Order.Hom.WithTopBot

/-!
# Hamming subcubes and geometric faces

The Boolean cube's Hamming subcubes have the same inclusion order as the
nonempty convex faces of the deformed cube from Klee and Minty's §4,
pp. 162–163. The correspondence identifies the vertices of each face.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- Klee and Minty, §4, pp. 162–163. The geometric face order is the order of
Hamming subcubes of the Boolean cube. -/
noncomputable def subcubeFaceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    SimpleGraph.HammingSubcube (Fin n) Bool ≃o NonemptyFace ε n where
  toEquiv := Equiv.ofBijective
    (fun a => ⟨coordinateFace ε a,
      ⟨facePoint ε a, facePoint_mem_coordinateFace hε₀ hε a⟩,
      convex_coordinateFace ε a, isExtreme_coordinateFace ε a⟩)
    ⟨fun a b h => SimpleGraph.HammingSubcube.ext (congrFun
        (coordinateFace_injective hε₀ hε n (congrArg Subtype.val h))),
      fun ⟨F, hF⟩ => by
        obtain ⟨a, ha, -⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F).mp hF
        exact ⟨⟨a⟩, Subtype.ext ha.symm⟩⟩
  map_rel_iff' {a b} := by
    change coordinateFace ε a ⊆ coordinateFace ε b ↔ a ≤ b
    rw [coordinateFace_subset_iff hε₀ hε, SimpleGraph.HammingSubcube.le_iff]
    exact ⟨fun h i c hc => mem_specifiedBounds.mp (h (mem_specifiedBounds.mpr hc)),
      fun h ⟨i, c⟩ hc => mem_specifiedBounds.mpr (h i c (mem_specifiedBounds.mp hc))⟩

@[simp] theorem subcubeFaceOrderIso_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    ((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → K)) =
      coordinateFace ε a := by unfold subcubeFaceOrderIso; rfl

/-- The ordinary and deformed cubes have isomorphic nonempty face orders.
The isomorphism preserves the partial assignment of endpoint bounds. -/
theorem exists_faceOrderIso_undeformed (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ e : NonemptyFace (0 : K) n ≃o NonemptyFace ε n,
      ∀ a : SimpleGraph.HammingSubcube (Fin n) Bool,
        e (subcubeFaceOrderIso le_rfl (by simp) a) = subcubeFaceOrderIso hε₀ hε a := by
  let undeformed := subcubeFaceOrderIso (K := K) (n := n) (ε := 0) le_rfl (by simp)
  let deformed := subcubeFaceOrderIso (n := n) hε₀ hε
  exact ⟨undeformed.symm.trans deformed, fun a =>
    congrArg deformed (undeformed.symm_apply_apply a)⟩

omit [IsStrictOrderedRing K] in
/-- At zero deformation, the feasible region is the ordinary unit cube. -/
theorem feasibleSet_zero_eq_Icc (n : ℕ) :
    feasibleSet (0 : K) n = Icc 0 1 := by
  ext x
  rw [mem_feasibleSet, feasible_iff_bounds]
  have hlo (i : Fin n) : lowerBound (0 : K) i x = 0 := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      cases i using Fin.cases with
      | zero => rw [lowerBound_zero]
      | succ i => rw [lowerBound_succ, lowerEndpointOver, zero_mul]
  simp only [hlo, sub_zero, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]

/-- The full geometric face order, including the empty face, is the face
order of the ordinary unit cube. -/
theorem unitCube_faceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Nonempty (ConvexFaceOf K (Icc (0 : Fin n → K) 1) ≃o ConvexFaceOf K (feasibleSet ε n)) := by
  rw [← feasibleSet_zero_eq_Icc]
  obtain ⟨e, _⟩ := exists_faceOrderIso_undeformed (n := n) hε₀ hε
  exact ⟨(withBotFaceOrderIso _).symm.trans (e.withBotCongr.trans (withBotFaceOrderIso _))⟩

/-- The geometric vertices of a face are the endpoint images of the vertices
of its Hamming subcube. -/
theorem extremePoints_subcubeFace_eq (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    ((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → K)).extremePoints K =
      endpointPointOver ε '' a.verts := by
  ext x
  rw [subcubeFaceOrderIso_apply, mem_extremePoints_coordinateFace_iff hε₀ hε]
  simp only [Set.mem_image, SimpleGraph.HammingSubcube.mem_verts_iff, and_comm]

/-- A face has exactly two choices at each free coordinate. -/
theorem ncard_extremePoints_subcubeFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    (((subcubeFaceOrderIso hε₀ hε a : NonemptyFace ε n) : Set (Fin n → K)).extremePoints K).ncard = 2 ^ a.dim := by
  rw [extremePoints_subcubeFace_eq hε₀ hε, ncard_image_of_injective _
    (endpointPoint_injective_of_lt_half hε₀ hε n), ← SimpleGraph.HammingSubcube.coe_vertFinset,
    ncard_coe_finset, SimpleGraph.HammingSubcube.card_vertFinset, Fintype.card_bool]

end UWCommons.KleeMinty.DeformedCube
