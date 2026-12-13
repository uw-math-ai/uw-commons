module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
public import UWCommons.KleeMinty.EndpointGeometry
public import UWCommons.KleeMinty.Faces
import Mathlib.Analysis.Convex.Hull
import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import UWCommons.KleeMinty.ConvexGeometry.PathLength
import UWCommons.KleeMinty.Polytope

/-!
# The graph of the deformed cube

The independently defined segment faces have extreme points at their ends.
Combining this fact with the active-bound characterization identifies the
whole geometric graph with the usual cube graph. The bridge to PaperLib's
graph API is in `UWCommons.KleeMinty.HypercubeGraph`.
For the motivating construction, see Klee and Minty, *How Good Is the
Simplex Algorithm?* ([source scan][KleeMinty]).

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set UWCommons.ConvexGeometry

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- The vertices `x` and `y` are adjacent if their segment is a nondegenerate face of the cube.
A segment is convex, so Mathlib's open-segment face condition suffices. -/
abbrev Adjacent (ε : K) (x y : Fin n → K) : Prop :=
  SegmentAdjacent K (feasibleSet ε n) x y

/-- The geometric graph, with extreme points as vertices and segment faces as edges. -/
@[expose] def vertexGraph (ε : K) (n : ℕ) :
    SimpleGraph ((feasibleSet ε n).extremePoints K) where
  Adj x y := Adjacent ε x.val y.val
  symm := ⟨fun _ _ h => SegmentAdjacent.symm h⟩
  loopless := ⟨fun _ h => And.left h rfl⟩

@[simp] theorem vertexGraph_adj (x y : (feasibleSet ε n).extremePoints K) :
    (vertexGraph ε n).Adj x y ↔ Adjacent ε x.val y.val := Iff.rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem choices_agreeing_off_eq_pair {a b : Fin n → Bool} {k : Fin n}
    (hk : a k ≠ b k) (hsame : ∀ i ≠ k, a i = b i) :
    {c : Fin n → Bool | ∀ i u, (if i = k then none else some (a i)) = some u → c i = u}
      = {a, b} := by
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have hoff (i : Fin n) (hi : i ≠ k) : c i = a i := h i (a i) (ite_eq_right hi)
    by_cases hc : c k = a k
    · exact Or.inl (funext fun i => if hi : i = k then hi ▸ hc else hoff i hi)
    · have hb : c k = b k := (Bool.eq_not_of_ne hc).trans (Bool.eq_not_of_ne hk.symm).symm
      exact Or.inr (funext fun i => if hi : i = k then hi ▸ hb else (hoff i hi).trans (hsame i hi))
  · rintro (rfl | rfl) i u h <;> by_cases hi : i = k
    · simp [hi] at h
    · exact Option.some.inj ((ite_eq_right hi).symm.trans h)
    · simp [hi] at h
    · exact (hsame i hi).symm.trans (Option.some.inj ((ite_eq_right hi).symm.trans h))

/-- For endpoint points whose choices differ only at `k`, their segment consists of
the feasible points at which each shared endpoint constraint is active. -/
theorem segment_eq_of_one_choice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Bool} {k : Fin n} (hk : a k ≠ b k)
    (hsame : ∀ i ≠ k, a i = b i) :
    segment K (endpointPointOver ε a) (endpointPointOver ε b) =
      coordinateFace ε (fun i => if i = k then none else some (a i)) := by
  rw [coordinateFace_eq_convexHull hε₀ hε, choices_agreeing_off_eq_pair hk hsame,
    image_insert_eq, image_singleton, convexHull_pair]

/-- Endpoint vertices are adjacent exactly when their endpoint choices differ at one index. -/
theorem adjacent_endpointPoint_iff (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a b : Fin n → Bool) :
    Adjacent ε (endpointPointOver ε a) (endpointPointOver ε b) ↔
      ∃ k, a k ≠ b k ∧ ∀ i ≠ k, a i = b i := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  have hinj := endpointPoint_injective_of_lt_half hε₀ hε n
  change Adjacent ε x y ↔ _
  constructor
  · intro hadj
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! h
      exact hadj.1 (congrArg (endpointPointOver ε) (funext h))
    refine ⟨k, hk, fun i hi => ?_⟩
    by_contra hne
    let c := Function.update a k (b k)
    let w := endpointPointOver ε c
    have hwx : w ≠ x := hinj.ne fun h => hk (by simpa [c] using (congrFun h k).symm)
    have hwy : w ≠ y := hinj.ne fun h => hne (by simpa [c, hi] using congrFun h i)
    obtain ⟨f, hf, -⟩ := (nonempty_convex_face_iff_existsUnique hε₀ hε (segment K x y)).mp
      ⟨⟨x, left_mem_segment K x y⟩, convex_segment x y, hadj.2⟩
    have ha := (endpointPoint_mem_coordinateFace_iff hε₀ hε f a).mp
      (hf ▸ left_mem_segment K x y)
    have hb := (endpointPoint_mem_coordinateFace_iff hε₀ hε f b).mp
      (hf ▸ right_mem_segment K x y)
    have hwmem : w ∈ segment K x y := by
      rw [hf]
      apply (endpointPoint_mem_coordinateFace_iff hε₀ hε f c).mpr
      intro j d hd
      by_cases hj : j = k
      · simpa [c, hj] using hb j d hd
      · simpa [c, hj] using ha j d hd
    have hext := (mem_extremePoints_iff hε₀ hε).mpr ⟨c, rfl⟩
    exact hwx (hext.2 hx hy (mem_openSegment_of_ne_left_right hwx.symm hwy.symm hwmem)).symm
  · rintro ⟨k, hk, hsame⟩
    refine ⟨hinj.ne (fun h => hk (congrFun h k)), ?_⟩
    rw [segment_eq_of_one_choice hε₀ hε hk hsame]
    exact isExtreme_coordinateFace ε _

theorem Adjacent.symm {x y : Fin n → K} (h : Adjacent ε x y) : Adjacent ε y x := by
  exact SegmentAdjacent.symm h

/-- Both endpoints of a geometric edge are vertices. -/
theorem Adjacent.mem_extremePoints {x y : Fin n → K} (h : Adjacent ε x y) :
    x ∈ (feasibleSet ε n).extremePoints K ∧ y ∈ (feasibleSet ε n).extremePoints K :=
  SegmentAdjacent.mem_extremePoints h

/-- The entire adjacency relation is the graph on Boolean choices with edges given by
a change in exactly one coordinate. -/
theorem adjacent_iff_exists_choices (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {x y : Fin n → K} :
    Adjacent ε x y ↔ ∃ a b : Fin n → Bool, endpointPointOver ε a = x ∧ endpointPointOver ε b = y ∧
      ∃ i, a i ≠ b i ∧ ∀ j ≠ i, a j = b j := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := h.mem_extremePoints
    obtain ⟨a, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hy
    exact ⟨a, b, rfl, rfl, (adjacent_endpointPoint_iff hε₀ hε a b).mp h⟩
  · rintro ⟨a, b, rfl, rfl, h⟩
    exact (adjacent_endpointPoint_iff hε₀ hε a b).mpr h

private theorem adjacent_endpointPoint_iff_hypercubeGraph_adj (hε₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) (a b : Fin n → Bool) :
    Adjacent ε (endpointPointOver ε a) (endpointPointOver ε b) ↔
      (SimpleGraph.hypercubeGraph n).Adj a b :=
  (adjacent_endpointPoint_iff hε₀ hε a b).trans SimpleGraph.hypercubeGraph_adj.symm

/-- Flipping any one choice moves from an endpoint point to an adjacent vertex. -/
theorem adjacent_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) (i : Fin n) :
    Adjacent ε (endpointPointOver ε a) (endpointPointOver ε (Function.update a i (!a i))) :=
  (adjacent_endpointPoint_iff_hypercubeGraph_adj hε₀ hε _ _).mpr
    (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩)

/-- The neighbors of an endpoint vertex are precisely its single-choice flips. -/
theorem adjacent_endpointPoint_iff_exists_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (y : Fin n → K) :
    Adjacent ε (endpointPointOver ε a) y ↔
      ∃ i, endpointPointOver ε (Function.update a i (!a i)) = y := by
  constructor
  · intro hy
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hy.mem_extremePoints.2
    obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp
      ((adjacent_endpointPoint_iff_hypercubeGraph_adj hε₀ hε a b).mp hy)
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact adjacent_flipChoice hε₀ hε a i

end UWCommons.KleeMinty.DeformedCube

namespace UWCommons.KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open DeformedCube

variable {n : ℕ} {ε : K}

/-- A path whose vertices strictly increase the
objective. The length counts edges, so a vertex alone has length zero. -/
@[expose] def IncreasingEdgePath (ε : K) (objective : (Fin n → K) →ₗ[K] K) {k : ℕ}
    (p : Fin (k + 1) → Fin n → K) : Prop :=
  (∀ i, p i ∈ (feasibleSet ε n).extremePoints K) ∧
    StrictMono (fun i => objective (p i)) ∧
    ∀ i : Fin k, Adjacent ε (p i.castSucc) (p i.succ)

/-- Strict improvement makes the vertex map injective, so an increasing edge
path has at most one edge fewer than the cube has vertices. -/
theorem IncreasingEdgePath.length_le (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {objective : (Fin n → K) →ₗ[K] K} {k : ℕ} {p : Fin (k + 1) → Fin n → K}
    (hp : IncreasingEdgePath ε objective p) : k ≤ 2 ^ n - 1 := by
  have hcard := ConvexGeometry.PathLength.path_length_lt_ncard (finite_extremePoints hε₀ hε) hp.1 hp.2.1
  rw [ncard_extremePoints hε₀ hε] at hcard
  exact Nat.le_sub_one_of_lt hcard

end UWCommons.KleeMinty

namespace UWCommons.KleeMinty

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ε : K} {n : ℕ}

/-- The last-coordinate reflection preserves the geometric edges of the cube. -/
theorem DeformedCube.Adjacent.reflectLast (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x y : Fin (n + 1) → K}
    (h : Adjacent ε x y) : Adjacent ε (reflectLast x) (reflectLast y) := by
  obtain ⟨a, b, rfl, rfl, i, hi, hsame⟩ := (adjacent_iff_exists_choices hε₀ hε).mp h
  rw [reflectLast_endpointPoint, reflectLast_endpointPoint, adjacent_endpointPoint_iff hε₀ hε]
  have heq (j : Fin (n + 1)) : Function.update a (Fin.last n) (!a (Fin.last n)) j = Function.update b (Fin.last n) (!b (Fin.last n)) j ↔
      a j = b j := by
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp
    · simp only [Function.update_of_ne hj]
  exact ⟨i, hi ∘ (heq i).mp, fun j hj => (heq j).mpr (hsame j hj)⟩

end UWCommons.KleeMinty
