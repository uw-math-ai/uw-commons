module

public import Mathlib.Analysis.Convex.Hull
public import UWCommons.KleeMinty.Convex
import Mathlib.Data.Fin.Tuple.Basic

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Convex hull of the Klee–Minty endpoint points

Each dimension is obtained by taking the convex hull of two lifts of each
vertex of the preceding polytope. The lifts are affine in the original point.
The convex hull of the lifted vertices is the full feasible region of the
successive interval model.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- The lower end of the interval to be appended, as a function of the prefix. -/
private def appendLower (ε : K) : (n : ℕ) → Module.Dual K (Fin n → K)
  | 0 => 0
  | n + 1 => ε • LinearMap.proj (Fin.last n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem appendLower_init (x : Fin (n + 1) → K) :
    appendLower ε n (Fin.init x) = lowerBound ε (Fin.last n) x := by
  cases n with
  | zero => simp [appendLower, Fin.last_zero]
  | succ n =>
    rw [← Fin.succ_last, lowerBound_succ]
    rfl

/-- The two affine lifts append the lower
or upper end of the last interval to a prefix. -/
def endpointLift (ε : K) (b : Bool) : (Fin n → K) →ᵃ[K] (Fin (n + 1) → K) :=
  AffineMap.pi (Fin.lastCases
    (if b then AffineMap.const K (Fin n → K) 1 - (appendLower ε n).toAffineMap
     else (appendLower ε n).toAffineMap)
    (fun i => (LinearMap.proj i).toAffineMap))

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem endpointLift_castSucc (b : Bool) (x : Fin n → K) (i : Fin n) :
    endpointLift ε b x i.castSucc = x i := by
  simp [endpointLift]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluate the appended coordinate at the prefix of a point using its last interval. -/
theorem endpointLift_last_init (b : Bool) (x : Fin (n + 1) → K) :
    endpointLift ε b (Fin.init x) (Fin.last n) =
      if b then 1 - lowerBound ε (Fin.last n) x else lowerBound ε (Fin.last n) x := by
  cases b <;> simp [endpointLift, appendLower_init]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluate the appended coordinate of the lift at any prefix. The lower
bound ignores the placeholder `0` at the new coordinate. -/
theorem endpointLift_last (b : Bool) (x : Fin n → K) :
    endpointLift ε b x (Fin.last n) =
      if b then 1 - lowerBound ε (Fin.last n) (Fin.snoc x 0)
      else lowerBound ε (Fin.last n) (Fin.snoc x 0) := by
  simpa only [Fin.init_snoc] using endpointLift_last_init (ε := ε) b (Fin.snoc x 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lifting a prefix vertex appends its endpoint choice. -/
theorem endpointLift_endpointPoint (b : Bool) (a : Fin n → Bool) :
    endpointLift ε b (endpointPointOver ε a) = endpointPointOver ε (Fin.snoc a b) := by
  let x := endpointPointOver ε (Fin.snoc a b)
  have hprefix : Fin.init x = endpointPointOver ε a := by
    funext i
    have hchoices : Fin.snoc a b ∘ Fin.castSucc = a := Fin.init_snoc _ _
    change endpointPointOver ε (Fin.snoc a b) i.castSucc = _
    rw [endpointPoint_castSucc, hchoices]
  rw [← hprefix]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [endpointLift_last_init]
    simpa only [x, Fin.snoc_last] using (endpointPoint_eq_bound (ε := ε) (Fin.snoc a b) (Fin.last n)).symm
  | cast i => rw [endpointLift_castSucc, Fin.init]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem endpointLift_image_endpointPoints_subset (b : Bool) :
    endpointLift ε b '' range (endpointPointOver ε (n := n)) ⊆ range (endpointPointOver ε) := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨Fin.snoc a b, (endpointLift_endpointPoint b a).symm⟩

private theorem mem_segment_endpointLift {x : Fin (n + 1) → K} (hx : FeasibleOver ε x) :
    x ∈ segment K (endpointLift ε false (Fin.init x)) (endpointLift ε true (Fin.init x)) := by
  have hb := feasible_iff_bounds.mp hx (Fin.last n)
  obtain ⟨r, s, hr, hs, hrs, hlast⟩ := (Icc_subset_segment (𝕜 := K)) hb
  refine ⟨r, s, hr, hs, hrs, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  induction i using Fin.lastCases with
  | last => simpa only [endpointLift_last_init, Bool.false_eq_true, ite_false, ite_true,
      smul_eq_mul] using hlast
  | cast i => rw [endpointLift_castSucc, endpointLift_castSucc, ← add_mul, hrs, one_mul, Fin.init]

/-- The two affine lifts generate the feasible region from the endpoint
points of the preceding cube. -/
theorem feasibleSet_eq_convexHull_endpointPoints (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    feasibleSet ε n = convexHull K (range (endpointPointOver ε (n := n))) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_feasibleSet ε n))
  · induction n with
    | zero =>
      intro x _
      exact subset_convexHull K _ ⟨Fin.elim0, Subsingleton.elim _ _⟩
    | succ n ih =>
      intro x hx
      have hprefix := ih (FeasibleOver.init hx)
      have hlift (b : Bool) :
          endpointLift ε b (Fin.init x) ∈ convexHull K (range (endpointPointOver ε)) := by
        apply convexHull_mono (endpointLift_image_endpointPoints_subset b)
        rw [← (endpointLift ε b).image_convexHull]
        exact ⟨Fin.init x, hprefix, rfl⟩
      exact (convex_convexHull K _).segment_subset (hlift false) (hlift true)
        (mem_segment_endpointLift hx)
  · rintro _ ⟨a, rfl⟩
    exact endpointPoint_feasible_of_le_half hε₀ hε a

/-- Each affine lift maps the entire prefix cube into the larger cube. -/
theorem mapsTo_endpointLift_feasibleSet (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (b : Bool) :
    MapsTo (endpointLift ε b) (feasibleSet ε n) (feasibleSet ε (n + 1)) := by
  rw [feasibleSet_eq_convexHull_endpointPoints hε₀ hε (n := n),
    feasibleSet_eq_convexHull_endpointPoints hε₀ hε (n := n + 1)]
  intro x hx
  apply convexHull_mono (endpointLift_image_endpointPoints_subset b)
  rw [← (endpointLift ε b).image_convexHull]
  exact ⟨x, hx, rfl⟩

/-- Klee and Minty, §7, p. 173. The larger cube is the convex hull of the
lower and upper affine images of the entire prefix cube. -/
theorem feasibleSet_eq_convexHull_endpointLifts (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    feasibleSet ε (n + 1) =
      convexHull K (endpointLift ε false '' feasibleSet ε n ∪
        endpointLift ε true '' feasibleSet ε n) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_feasibleSet ε (n + 1)))
  · intro x hx
    have hprefix := FeasibleOver.init hx
    exact (convex_convexHull K _).segment_subset
      (subset_convexHull K _ (Or.inl ⟨_, hprefix, rfl⟩))
      (subset_convexHull K _ (Or.inr ⟨_, hprefix, rfl⟩))
      (mem_segment_endpointLift hx)
  · exact union_subset (mapsTo_endpointLift_feasibleSet hε₀ hε false).image_subset
      (mapsTo_endpointLift_feasibleSet hε₀ hε true).image_subset

end UWCommons.KleeMinty.DeformedCube
