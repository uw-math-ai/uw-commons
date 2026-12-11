module

public import Mathlib.Analysis.Convex.Hull
public import UWCommons.KleeMinty.Faces
import Mathlib.Data.Fin.Tuple.Basic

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

/-- The bounds on coordinates in the prefix agree with those in the larger cube. -/
theorem lowerBound_castSucc (x : Fin (n + 1) → ℚ) (i : Fin n) :
    lowerBound ε i.castSucc x = lowerBound ε i (Fin.init x) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, lowerBound_zero, lowerBound_zero]
    | succ i => rw [Fin.castSucc_succ, lowerBound_succ, lowerBound_succ, Fin.init]

/-- Removing the final coordinate preserves feasibility. -/
theorem Feasible.init {x : Fin (n + 1) → ℚ} (hx : Feasible ε x) : Feasible ε (Fin.init x) := by
  rw [feasible_iff_bounds] at hx ⊢
  intro i
  simpa only [← lowerBound_castSucc, Fin.init] using hx i.castSucc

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

private theorem mem_coordinateFace_init {a : SimpleGraph.HammingSubcube (Fin (n + 1)) Bool}
    {x : Fin (n + 1) → ℚ} (hx : x ∈ coordinateFace ε a) :
    Fin.init x ∈ coordinateFace ε (Fin.init a) := by
  refine ⟨Feasible.init hx.1, ?_⟩
  rintro ⟨i, b⟩ hi
  have ht := hx.2 (mem_specifiedBounds.mpr (mem_specifiedBounds.mp hi) :
    (i.castSucc, b) ∈ specifiedBounds a)
  rw [mem_activeSet_iff_bound] at ht ⊢
  simpa only [← lowerBound_castSucc, Fin.init] using ht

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

/-- Every point of a nonempty face is a convex combination of the lifts of
endpoint vertices. The inductive step takes both affine lifts when the last
coordinate is free and the specified lift when it is fixed. -/
theorem coordinateFace_eq_convexHull (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : SimpleGraph.HammingSubcube (Fin n) Bool) :
    coordinateFace ε a = convexHull ℚ (endpointPoint ε '' a.verts) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_coordinateFace ε a))
  · induction n with
    | zero =>
      intro x _
      apply subset_convexHull ℚ
      refine ⟨Fin.elim0, SimpleGraph.HammingSubcube.mem_verts_iff.mpr ?_, Subsingleton.elim _ _⟩
      exact fun i => i.elim0
    | succ n ih =>
      intro x hx
      let p : SimpleGraph.HammingSubcube (Fin n) Bool := ⟨Fin.init a⟩
      have hp : Fin.init x ∈ convexHull ℚ (endpointPoint ε '' p.verts) :=
        ih p (mem_coordinateFace_init hx)
      have hlift (b : Bool) (hb : ∀ c, a (Fin.last n) = some c → b = c) :
          endpointLift ε b (Fin.init x) ∈ convexHull ℚ (endpointPoint ε '' a.verts) := by
        refine convexHull_mono (s := endpointLift ε b '' (endpointPoint ε '' p.verts)) ?_ ?_
        · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          refine ⟨Fin.snoc v b, ?_, (endpointLift_endpointPoint b v).symm⟩
          rw [SimpleGraph.HammingSubcube.mem_verts_iff] at hv ⊢
          intro i c hi
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]; exact hb c hi
          | cast i => rw [Fin.snoc_castSucc]; exact hv i c hi
        · rw [← (endpointLift ε b).image_convexHull]
          exact ⟨Fin.init x, hp, rfl⟩
      cases hlast : a (Fin.last n) with
      | none =>
        exact (convex_convexHull ℚ _).segment_subset
          (hlift false (fun c hc => by simp [hlast] at hc))
          (hlift true (fun c hc => by simp [hlast] at hc)) (mem_segment_endpointLift hx.1)
      | some b =>
        have ht := mem_activeSet_iff_bound.mp (hx.2 (mem_specifiedBounds.mpr hlast))
        have hx' : endpointLift ε b (Fin.init x) = x := by
          funext i
          induction i using Fin.lastCases with
          | last => rw [endpointLift_last_init, ht]
          | cast i => rw [endpointLift_castSucc, Fin.init]
        rw [← hx']
        exact hlift b (fun c hc => Option.some.inj (hlast.symm.trans hc))
  · rintro _ ⟨b, hb, rfl⟩
    exact (endpointPoint_mem_coordinateFace_iff hε₀ hε a b).mpr
      (SimpleGraph.HammingSubcube.mem_verts_iff.mp hb)

/-- A nonempty geometric face is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_nonemptyFace (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (F : NonemptyFace ε n) : convexHull ℚ (F.val.extremePoints ℚ) = F.val := by
  obtain ⟨a, rfl⟩ := (subcubeFaceOrderIso hε₀ hε).surjective F
  rw [extremePoints_subcubeFace_eq, subcubeFaceOrderIso_apply, ← coordinateFace_eq_convexHull hε₀ hε]

/-- The feasible region is the convex hull of the finite family of endpoint points. -/
theorem feasibleSet_eq_convexHull_endpointPoints (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    feasibleSet ε n = convexHull ℚ (range (endpointPoint ε (n := n))) := by
  let a : SimpleGraph.HammingSubcube (Fin n) Bool := ⊤
  have hface : coordinateFace ε a = feasibleSet ε n := by
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨i, b⟩ hi
    have heq := mem_specifiedBounds.mp hi
    change (⊤ : SimpleGraph.HammingSubcube (Fin n) Bool) i = some b at heq
    rw [SimpleGraph.HammingSubcube.top_apply] at heq
    cases heq
  simpa only [hface, a, SimpleGraph.HammingSubcube.verts_top, image_univ] using
    coordinateFace_eq_convexHull hε₀ hε a

end UWCommons.KleeMinty.DeformedCube
