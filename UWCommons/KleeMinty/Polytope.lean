module

public import Mathlib.Analysis.Convex.Hull
public import UWCommons.KleeMinty.Faces
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex hulls of the Klee–Minty faces

In §4, pp. 162–163 of *How Good Is the Simplex Algorithm?*, Klee and Minty
construct the next polytope by taking the convex hull of two lifts of each
vertex of the previous polytope. The two lifts are affine in the old point.
For the successive interval model, this proves that every nonempty geometric
face is the convex hull of its endpoint vertices.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- The lower end of the interval to be appended, as a function of the prefix. -/
private def appendLower (ε : ℚ) : (n : ℕ) → Module.Dual ℚ (Fin n → ℚ)
  | 0 => 0
  | n + 1 => ε • LinearMap.proj (Fin.last n)

private theorem appendLower_init (x : Fin (n + 1) → ℚ) :
    appendLower ε n (Fin.init x) = lowerBound ε (Fin.last n) x := by
  cases n with
  | zero => simp [appendLower, Fin.last_zero]
  | succ n =>
    rw [← Fin.succ_last, lowerBound_succ]
    rfl

/-- The two affine lifts of Klee and Minty's §4 construction append the lower
or upper end of the last interval to a prefix. -/
def endpointLift (ε : ℚ) (b : Bool) : (Fin n → ℚ) →ᵃ[ℚ] (Fin (n + 1) → ℚ) :=
  AffineMap.pi (Fin.lastCases
    (if b then AffineMap.const ℚ (Fin n → ℚ) 1 - (appendLower ε n).toAffineMap
     else (appendLower ε n).toAffineMap)
    (fun i => (LinearMap.proj i).toAffineMap))

@[simp] theorem endpointLift_castSucc (b : Bool) (x : Fin n → ℚ) (i : Fin n) :
    endpointLift ε b x i.castSucc = x i := by
  simp [endpointLift]

private theorem endpointLift_last_init (b : Bool) (x : Fin (n + 1) → ℚ) :
    endpointLift ε b (Fin.init x) (Fin.last n) =
      if b then 1 - lowerBound ε (Fin.last n) x else lowerBound ε (Fin.last n) x := by
  cases b <;> simp [endpointLift, appendLower_init]

/-- Lifting a prefix vertex appends its endpoint choice. -/
theorem endpointLift_endpointPoint (b : Bool) (a : Fin n → Bool) :
    endpointLift ε b (endpointPoint ε a) = endpointPoint ε (Fin.snoc a b) := by
  let x := endpointPoint ε (Fin.snoc a b)
  have hprefix : Fin.init x = endpointPoint ε a := by
    funext i
    have hchoices : Fin.snoc a b ∘ Fin.castSucc = a := Fin.init_snoc _ _
    change endpointPoint ε (Fin.snoc a b) i.castSucc = _
    rw [endpointPoint_castSucc, hchoices]
  rw [← hprefix]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [endpointLift_last_init]
    simpa only [x, Fin.snoc_last] using (endpointPoint_eq_bound (ε := ε) (Fin.snoc a b) (Fin.last n)).symm
  | cast i => rw [endpointLift_castSucc, Fin.init]

private theorem mem_segment_endpointLift {x : Fin (n + 1) → ℚ} (hx : Feasible ε x) :
    x ∈ segment ℚ (endpointLift ε false (Fin.init x)) (endpointLift ε true (Fin.init x)) := by
  have hb := feasible_iff_bounds.mp hx (Fin.last n)
  obtain ⟨r, s, hr, hs, hrs, hlast⟩ := (Icc_subset_segment (𝕜 := ℚ)) hb
  refine ⟨r, s, hr, hs, hrs, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  induction i using Fin.lastCases with
  | last => simpa only [endpointLift_last_init, Bool.false_eq_true, ite_false, ite_true,
      smul_eq_mul] using hlast
  | cast i => rw [endpointLift_castSucc, endpointLift_castSucc, ← add_mul, hrs, one_mul, Fin.init]

/-- The two affine lifts in §4 generate the feasible region from the endpoint
points of the preceding cube. -/
theorem feasibleSet_eq_convexHull_endpointPoints (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    feasibleSet ε n = convexHull ℚ (range (endpointPoint ε (n := n))) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_feasibleSet ε n))
  · induction n with
    | zero =>
      intro x _
      exact subset_convexHull ℚ _ ⟨Fin.elim0, Subsingleton.elim _ _⟩
    | succ n ih =>
      intro x hx
      have hprefix := ih (Feasible.init hx)
      have hlift (b : Bool) :
          endpointLift ε b (Fin.init x) ∈ convexHull ℚ (range (endpointPoint ε)) := by
        refine convexHull_mono (s := endpointLift ε b '' range (endpointPoint ε)) ?_ ?_
        · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨Fin.snoc a b, (endpointLift_endpointPoint b a).symm⟩
        · rw [← (endpointLift ε b).image_convexHull]
          exact ⟨Fin.init x, hprefix, rfl⟩
      exact (convex_convexHull ℚ _).segment_subset (hlift false) (hlift true)
        (mem_segment_endpointLift hx)
  · rintro _ ⟨a, rfl⟩
    exact endpointPoint_feasible_of_lt_half hε₀ hε a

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
    coordinateFace ε a = convexHull ℚ (endpointPoint ε '' {b | ∀ i c, a i = some c → b i = c}) := by
  rw [← range_endpointPoint_inter_coordinateFace hε₀ hε a]
  have hface := isExtreme_coordinateFace ε a
  have hhull := feasibleSet_eq_convexHull_endpointPoints (n := n) hε₀ hε
  refine Subset.antisymm ?_ (convexHull_min inter_subset_right (convex_coordinateFace ε a))
  intro x hx
  exact hface.convexHull_inter_subset hhull.symm.subset ⟨hhull.subset (hface.subset hx), hx⟩

/-- A nonempty geometric face is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_nonemptyFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) : convexHull ℚ (F.val.extremePoints ℚ) = F.val := by
  obtain ⟨a, hF, _⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε F.val).mp F.property
  rw [hF]
  refine Eq.trans ?_ (coordinateFace_eq_convexHull hε₀ hε a).symm
  congr 1
  ext x
  rw [mem_extremePoints_coordinateFace_iff hε₀ hε]
  simp only [Set.mem_image, Set.mem_ofPred_eq, and_comm]

end UWCommons.KleeMinty.DeformedCube
