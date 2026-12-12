module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import UWCommons.KleeMinty.ConvexGeometry.SegmentAdjacent
public import UWCommons.KleeMinty.EndpointGeometry
public import UWCommons.KleeMinty.Faces
import Mathlib.Analysis.Convex.Segment
import UWCommons.KleeMinty.PathLength
import UWCommons.KleeMinty.Polyhedron.Face

/-!
# The graph of the deformed cube

The independently defined segment faces have extreme points at their ends.
Combining this fact with the active-bound characterization identifies the
whole geometric graph with the usual cube graph. The bridge to PaperLib's
graph API is in `UWCommons.KleeMinty.HypercubeGraph`.
For the motivating construction, see Klee and Minty, *How Good Is the
Simplex Algorithm?* ([proceedings scan][KleeMinty]).

[KleeMinty]: https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf
-/

public section

open Set UWCommons.KleeMinty.ConvexGeometry

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K]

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

variable [IsStrictOrderedRing K]

private abbrev Tight (ε : K) (x : Fin n → K) (i : Fin n) (c : Bool) : Prop :=
  (i, c) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold x

/-- A feasible point can be extended away from any point satisfying its active bounds.
This places it in the open segment from that point to a feasible point. -/
theorem exists_mem_openSegment_of_activeBounds_subset {x y : Fin n → K}
    (hx : x ∈ feasibleSet ε n)
    (hy : TauCeti.activeSet (constraintNormal ε) constraintThreshold x ⊆
      TauCeti.activeSet (constraintNormal ε) constraintThreshold y) :
    ∃ z ∈ feasibleSet ε n, x ∈ openSegment K y z := by
  rw [feasibleSet_eq_polyhedron] at hx ⊢
  exact UWCommons.KleeMinty.Polyhedron.exists_mem_openSegment_of_activeSet_subset hx hy

omit [IsStrictOrderedRing K] in
private theorem mem_coordinateFace_except_iff {a : Fin n → Bool} {k : Fin n} {z : Fin n → K} :
    z ∈ coordinateFace ε (fun i => if i = k then none else some (a i)) ↔
      z ∈ feasibleSet ε n ∧ ∀ i ≠ k, Tight ε z i (a i) := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun i hi => h (mem_specifiedBounds.mpr (ite_eq_right hi))⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    rintro ⟨i, c⟩ hc
    have hi : i ≠ k := by
      intro hi
      simpa [hi] using mem_specifiedBounds.mp hc
    have he : a i = c := by simpa [hi] using mem_specifiedBounds.mp hc
    exact he ▸ h i hi

/-- For endpoint points whose choices differ only at `k`, their segment consists of
the feasible points at which each shared endpoint constraint is active. -/
theorem segment_eq_of_one_choice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {a b : Fin n → Bool} {k : Fin n} (hk : a k ≠ b k)
    (hsame : ∀ i ≠ k, a i = b i) :
    segment K (endpointPointOver ε a) (endpointPointOver ε b) =
      coordinateFace ε (fun i => if i = k then none else some (a i)) := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  let f : Fin n → Option Bool := fun i => if i = k then none else some (a i)
  have hxf : x ∈ coordinateFace ε f := mem_coordinateFace_except_iff.mpr
    ⟨hx, fun i _ => endpointPoint_bound_active a i⟩
  have hyf : y ∈ coordinateFace ε f := mem_coordinateFace_except_iff.mpr
    ⟨hy, fun i hi => (hsame i hi).symm ▸ endpointPoint_bound_active b i⟩
  have hleft := (convex_coordinateFace ε f).segment_subset hxf hyf
  refine Subset.antisymm hleft ?_
  intro z hzmem
  obtain ⟨hz, htight⟩ := mem_coordinateFace_except_iff.mp hzmem
  change z ∈ segment K x y
  have hybound : lowerBound ε k y = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi => ⟨a i,
      (hsame i hi.ne).symm ▸ endpointPoint_bound_active b i, endpointPoint_bound_active a i⟩
  have hzbound : lowerBound ε k z = lowerBound ε k x :=
    lowerBound_eq_of_tight_before k fun i hi =>
      ⟨a i, htight i hi.ne, endpointPoint_bound_active a i⟩
  have hwidth : lowerBound ε k x ≤ 1 - lowerBound ε k x :=
    (lowerBound_lt_upperBound hε₀ hε hx k).le
  have hzk : z k ∈ segment K (x k) (y k) := by
    have hz' := feasible_iff_bounds.mp hz k
    rw [hzbound] at hz'
    have ha := endpointPoint_eq_bound (ε := ε) a k
    have hb := endpointPoint_eq_bound (ε := ε) b k
    change x k = (if a k then 1 - lowerBound ε k x else lowerBound ε k x) at ha
    change y k = (if b k then 1 - lowerBound ε k y else lowerBound ε k y) at hb
    rw [segment_eq_Icc', ha, hb, hybound]
    cases hka : a k <;> cases hkb : b k
    · exact (hk (hka.trans hkb.symm)).elim
    · simpa only [Bool.false_eq_true, ite_false, ite_true, min_eq_left hwidth, max_eq_right hwidth]
        using hz'
    · simpa only [Bool.false_eq_true, ite_false, ite_true, min_eq_right hwidth, max_eq_left hwidth]
        using hz'
    · exact (hk (hka.trans hkb.symm)).elim
  obtain ⟨r, s, hr, hs, hrs, hcoord⟩ := hzk
  let w : Fin n → K := r • x + s • y
  have hw : w ∈ segment K x y := ⟨r, s, hr, hs, hrs, rfl⟩
  have hzw : w = z := by
    funext i
    apply coord_eq_of_eq_or_activeBounds i
    intro j _
    obtain rfl | hj := eq_or_ne j k
    · exact Or.inl hcoord
    · exact Or.inr ⟨a j, (mem_coordinateFace_except_iff.mp (hleft hw)).2 j hj, htight j hj⟩
  exact hzw ▸ hw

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
    change IsExtreme K (feasibleSet ε n) (segment K x y)
    rw [segment_eq_of_one_choice hε₀ hε hk hsame]
    exact isExtreme_coordinateFace ε _

omit [IsStrictOrderedRing K] in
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

/-- Flipping any one choice moves from an endpoint point to an adjacent vertex. -/
theorem adjacent_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) (i : Fin n) :
    Adjacent ε (endpointPointOver ε a) (endpointPointOver ε (flipChoice a i)) :=
  (adjacent_endpointPoint_iff hε₀ hε _ _).mpr
    ⟨i, by simpa only [flipChoice_same] using (Bool.not_ne_self (a i)).symm,
      fun _ hj => (flipChoice_of_ne a hj).symm⟩

/-- The neighbors of an endpoint vertex are precisely its single-choice flips. -/
theorem adjacent_endpointPoint_iff_exists_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (y : Fin n → K) :
    Adjacent ε (endpointPointOver ε a) y ↔
      ∃ i, endpointPointOver ε (flipChoice a i) = y := by
  constructor
  · intro hy
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hy.mem_extremePoints.2
    obtain ⟨i, hi, hsame⟩ := (adjacent_endpointPoint_iff hε₀ hε a b).mp hy
    refine ⟨i, congrArg (endpointPointOver ε) (funext fun j => ?_)⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [flipChoice_same]
      exact (Bool.eq_not_iff.mpr hi.symm).symm
    · rw [flipChoice_of_ne a hj, hsame j hj]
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
  let : Finite ((feasibleSet ε n).extremePoints K) := finite_extremePoints hε₀ hε
  let visit (i : Fin (k + 1)) : (feasibleSet ε n).extremePoints K := ⟨p i, hp.1 i⟩
  have hmono : StrictMono ((fun x : (feasibleSet ε n).extremePoints K => objective x.val) ∘ visit) :=
    hp.2.1
  have hcard := path_length_lt_card hmono
  rw [Nat.card_coe_set_eq, ncard_extremePoints hε₀ hε] at hcard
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
  have heq (j : Fin (n + 1)) : flipChoice a (Fin.last n) j = flipChoice b (Fin.last n) j ↔
      a j = b j := by
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp
    · simp only [flipChoice_of_ne _ hj]
  exact ⟨i, hi ∘ (heq i).mp, fun j hj => (heq j).mpr (hsame j hj)⟩

end UWCommons.KleeMinty
