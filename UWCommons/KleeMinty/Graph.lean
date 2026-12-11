module

public import UWCommons.KleeMinty.Vertices
import Mathlib.Tactic.Linarith

/-!
# The graph of the deformed cube

The independently defined segment faces have extreme points at their ends.
Combining this fact with the active-bound characterization identifies the
whole geometric graph with the usual cube graph. The bridge to PaperLib's
graph API is in `UWCommons.KleeMinty.HypercubeGraph`.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

theorem Adjacent.symm {x y : Fin n → ℚ} (h : Adjacent ε x y) : Adjacent ε y x := by
  exact ⟨h.1.symm, segment_symm ℚ x y ▸ h.2⟩

private theorem left_mem_extremePoints_segment (x y : Fin n → ℚ) :
    x ∈ (segment ℚ x y).extremePoints ℚ := by
  refine ⟨left_mem_segment ℚ x y, ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · intro a ha _ _ _
    simpa only [segment_same, mem_singleton_iff] using ha
  · intro a ha b hb hseg
    rw [segment_eq_image'] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    obtain ⟨p, q, hp, hq, hpq, h⟩ := hseg
    have hs : (p * u + q * v) • (y - x) = 0 := by
      calc
        _ = (p • (x + u • (y - x)) + q • (x + v • (y - x))) - x := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
            ← add_smul p q x, hpq, one_smul, ← add_smul, add_sub_cancel_left]
        _ = 0 := by rw [h, sub_self]
    have hsum := (smul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hxy.symm)
    have hpu : p * u = 0 := by linarith [mul_nonneg hp.le hu.1, mul_nonneg hq.le hv.1]
    have hu₀ := (mul_eq_zero.mp hpu).resolve_left hp.ne'
    simp only [hu₀, zero_smul, add_zero]

/-- Both endpoints of a geometric edge are vertices. -/
theorem Adjacent.mem_extremePoints {x y : Fin n → ℚ} (h : Adjacent ε x y) :
    x ∈ (feasibleSet ε n).extremePoints ℚ ∧ y ∈ (feasibleSet ε n).extremePoints ℚ :=
  ⟨h.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment x y),
    h.symm.2.extremePoints_subset_extremePoints (left_mem_extremePoints_segment y x)⟩

/-- The entire adjacency relation is the graph on Boolean choices with edges given by
a change in exactly one coordinate. -/
theorem adjacent_iff_exists_choices (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x y : Fin n → ℚ} :
    Adjacent ε x y ↔ ∃ a b : Fin n → Bool, endpointPoint ε a = x ∧ endpointPoint ε b = y ∧
      ∃ i, a i ≠ b i ∧ ∀ j ≠ i, a j = b j := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := h.mem_extremePoints
    obtain ⟨a, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hy
    exact ⟨a, b, rfl, rfl, (adjacent_endpointPoint_iff hε₀ hε a b).mp h⟩
  · rintro ⟨a, b, rfl, rfl, h⟩
    exact (adjacent_endpointPoint_iff hε₀ hε a b).mpr h

/-- Flip the choice at `i` and leave every other choice as it was. -/
@[expose] def flipChoice (a : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update a i (!a i)

@[simp] theorem flipChoice_same (a : Fin n → Bool) (i : Fin n) : flipChoice a i i = !a i := by
  simp [flipChoice]

@[simp] theorem flipChoice_of_ne (a : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipChoice a i j = a j := by
  simp [flipChoice, h]

/-- Flipping any one choice moves from an endpoint point to an adjacent vertex. -/
theorem adjacent_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) (i : Fin n) :
    Adjacent ε (endpointPoint ε a) (endpointPoint ε (flipChoice a i)) :=
  (adjacent_endpointPoint_iff hε₀ hε _ _).mpr
    ⟨i, by simpa only [flipChoice_same] using (Bool.not_ne_self (a i)).symm,
      fun _ hj => (flipChoice_of_ne a hj).symm⟩

end UWCommons.KleeMinty.DeformedCube
