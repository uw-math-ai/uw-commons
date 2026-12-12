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
noncomputable def faceOrderIso_undeformed (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    NonemptyFace (0 : K) n ≃o NonemptyFace ε n :=
  (subcubeFaceOrderIso le_rfl (by simp)).symm.trans (subcubeFaceOrderIso hε₀ hε)

@[simp] theorem faceOrderIso_undeformed_apply (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    faceOrderIso_undeformed hε₀ hε (subcubeFaceOrderIso le_rfl (by simp) a) =
      subcubeFaceOrderIso hε₀ hε a := by
  simp [faceOrderIso_undeformed]

theorem exists_faceOrderIso_undeformed (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ e : NonemptyFace (0 : K) n ≃o NonemptyFace ε n,
      ∀ a : SimpleGraph.HammingSubcube (Fin n) Bool,
        e (subcubeFaceOrderIso le_rfl (by simp) a) = subcubeFaceOrderIso hε₀ hε a :=
  ⟨faceOrderIso_undeformed hε₀ hε, faceOrderIso_undeformed_apply hε₀ hε⟩

omit [IsStrictOrderedRing K] in
private def unitCubeFaceTypeIso (n : ℕ) :
    ConvexFaceOf K (Icc (0 : Fin n → K) 1) ≃o ConvexFaceOf K (feasibleSet (0 : K) n) where
  toEquiv := Equiv.subtypeEquivRight fun _ => by rw [feasibleSet_zero_eq_Icc]
  map_rel_iff' := Iff.rfl

omit [IsStrictOrderedRing K] in
private theorem unitCubeFaceTypeIso_apply {F : ConvexFaceOf K (Icc (0 : Fin n → K) 1)} :
    (unitCubeFaceTypeIso n F).val = F.val := rfl

/-- The full geometric face order, including the empty face, is the face
order of the ordinary unit cube. -/
noncomputable def unitCubeFaceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ConvexFaceOf K (Icc (0 : Fin n → K) 1) ≃o ConvexFaceOf K (feasibleSet ε n) :=
  (unitCubeFaceTypeIso n).trans
    ((withBotFaceOrderIso _).symm.trans
      ((faceOrderIso_undeformed hε₀ hε).withBotCongr.trans (withBotFaceOrderIso _)))

/-- The full face correspondence sends the empty face to the empty face. -/
theorem unitCubeFaceOrderIso_apply_empty (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : ConvexFaceOf K (Icc (0 : Fin n → K) 1)) (hF : F.val = ∅) :
    (unitCubeFaceOrderIso hε₀ hε F).val = ∅ := by
  have h : unitCubeFaceTypeIso n F = withBotFaceOrderIso (K := K) (feasibleSet (0 : K) n) ⊥ :=
    Subtype.ext (by rw [unitCubeFaceTypeIso_apply, withBotFaceOrderIso_bot, hF])
  simp only [unitCubeFaceOrderIso, OrderIso.trans_apply, h, OrderIso.symm_apply_apply]
  exact withBotFaceOrderIso_bot _

/-- Corresponding nonempty faces have the same prescribed endpoint choices. -/
theorem unitCubeFaceOrderIso_apply_coordinateFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool)
    (F : ConvexFaceOf K (Icc (0 : Fin n → K) 1)) (hF : F.val = coordinateFace 0 a) :
    (unitCubeFaceOrderIso hε₀ hε F).val = coordinateFace ε a := by
  let face := subcubeFaceOrderIso (ε := (0 : K)) le_rfl (by simp) a
  have h : unitCubeFaceTypeIso n F = withBotFaceOrderIso (K := K) (feasibleSet (0 : K) n) (↑face) := by
    apply Subtype.ext
    rw [unitCubeFaceTypeIso_apply, withBotFaceOrderIso_coe, hF]
    exact (subcubeFaceOrderIso_apply le_rfl (by simp) a).symm
  simp only [unitCubeFaceOrderIso, OrderIso.trans_apply, h, OrderIso.symm_apply_apply]
  have hcoe : (faceOrderIso_undeformed hε₀ hε).withBotCongr (↑face) =
      (↑(faceOrderIso_undeformed hε₀ hε face) : WithBot (NonemptyFace ε n)) := rfl
  simp only [hcoe, withBotFaceOrderIso_coe, face, faceOrderIso_undeformed_apply, subcubeFaceOrderIso_apply]

theorem unitCube_faceOrderIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Nonempty (ConvexFaceOf K (Icc (0 : Fin n → K) 1) ≃o ConvexFaceOf K (feasibleSet ε n)) :=
  ⟨unitCubeFaceOrderIso hε₀ hε⟩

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
