module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import UWCommons.KleeMinty.Faces
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import UWCommons.KleeMinty.PathLength
import UWCommons.KleeMinty.Polyhedron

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

open Set UWCommons.ConvexGeometry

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
  exact UWCommons.Polyhedron.exists_mem_openSegment_of_activeSet_subset hx hy

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem lowerBound_eq_of_tight_before {x y : Fin n → K} (i : Fin n)
    (h : ∀ j < i, ∃ c, Tight ε x j c ∧ Tight ε y j c) :
    lowerBound ε i x = lowerBound ε i y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simp only [lowerBound_zero]
    | succ i =>
      rw [lowerBound_succ, lowerBound_succ]
      exact congrArg (lowerEndpointOver ε) (coord_eq_of_eq_or_activeBounds i.castSucc
        (fun j hj => Or.inr (h j (hj.trans_lt Fin.castSucc_lt_succ))))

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
      {z ∈ feasibleSet ε n | ∀ i ≠ k,
        (i, a i) ∈ TauCeti.activeSet (constraintNormal ε) constraintThreshold z} := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε b
  have hx := endpointPoint_feasible_of_lt_half hε₀ hε a
  have hy := endpointPoint_feasible_of_lt_half hε₀ hε b
  let f : Fin n → Option Bool := fun i => if i = k then none else some (a i)
  have hxf : x ∈ coordinateFace ε f := mem_coordinateFace_except_iff.mpr
    ⟨hx, fun i _ => endpointPoint_bound_active a i⟩
  have hyf : y ∈ coordinateFace ε f := mem_coordinateFace_except_iff.mpr
    ⟨hy, fun i hi => (hsame i hi).symm ▸ endpointPoint_bound_active b i⟩
  have hleft {z : Fin n → K} (hz : z ∈ segment K x y) :
      z ∈ feasibleSet ε n ∧ ∀ i ≠ k, Tight ε z i (a i) :=
    mem_coordinateFace_except_iff.mp ((convex_coordinateFace ε f).segment_subset hxf hyf hz)
  refine Subset.antisymm (fun _ => hleft) ?_
  rintro z ⟨hz, htight⟩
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
    · exact Or.inr ⟨a j, (hleft hw).2 j hj, htight j hj⟩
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
    convert isExtreme_coordinateFace ε (fun i => if i = k then none else some (a i)) using 1
    rw [segment_eq_of_one_choice hε₀ hε hk hsame]
    exact Set.ext fun _ => mem_coordinateFace_except_iff.symm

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
    Adjacent ε (endpointPointOver ε a) (endpointPointOver ε (flipChoice a i)) :=
  (adjacent_endpointPoint_iff hε₀ hε _ _).mpr
    ⟨i, by simpa only [flipChoice_same] using (Bool.not_ne_self (a i)).symm,
      fun _ hj => (flipChoice_of_ne a hj).symm⟩

/-- The neighbors of an endpoint vertex are exactly its one-choice flips. -/
theorem adjacent_endpointPoint_iff_exists_flipChoice (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (y : Fin n → K) :
    Adjacent ε (endpointPointOver ε a) y ↔
      ∃ i, endpointPointOver ε (flipChoice a i) = y := by
  constructor
  · intro h
    obtain ⟨b, c, hb, rfl, i, hi, hoff⟩ := (adjacent_iff_exists_choices hε₀ hε).mp h
    obtain rfl : b = a := endpointPoint_injective_of_lt_half hε₀ hε n hb
    refine ⟨i, congrArg (endpointPointOver ε) ?_⟩
    funext j
    obtain rfl | hj := eq_or_ne j i
    · rw [flipChoice_same]
      exact (Bool.eq_not_iff.mpr hi.symm).symm
    · rw [flipChoice_of_ne _ hj, hoff j hj]
  · rintro ⟨i, rfl⟩
    exact adjacent_flipChoice hε₀ hε a i

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Flipping a choice leaves the interval at the flipped coordinate unchanged. -/
theorem lowerBound_endpointPoint_flipChoice (a : Fin n → Bool) (i : Fin n) :
    lowerBound ε i (endpointPointOver ε (flipChoice a i)) = lowerBound ε i (endpointPointOver ε a) := by
  apply lowerBound_eq_of_tight_before i
  intro j hj
  refine ⟨a j, ?_, endpointPoint_bound_active a j⟩
  simpa only [flipChoice_of_ne a hj.ne] using
    (endpointPoint_bound_active (ε := ε) (flipChoice a i) j)

/-- Beyond the flipped coordinate, each successive interval multiplies the
absolute change by the deformation parameter. -/
theorem abs_sub_endpointPoint_flipChoice (hε : 0 ≤ ε) (a : Fin (n + 1) → Bool) (i j : Fin (n + 1))
    (hij : i ≤ j) :
    |endpointPointOver ε (flipChoice a i) j - endpointPointOver ε a j| =
      ε ^ ((j : ℕ) - i) *
        |endpointPointOver ε (flipChoice a i) i - endpointPointOver ε a i| := by
  let x := endpointPointOver ε a
  let y := endpointPointOver ε (flipChoice a i)
  change |y j - x j| = _ * |y i - x i|
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hij' : i ≤ j.castSucc := by
        have hj : (i : ℕ) < j.succ := hlt
        exact show (i : ℕ) ≤ j.castSucc from by simpa using Nat.lt_succ_iff.mp hj
      have hstep : |y j.succ - x j.succ| = ε * |y j.castSucc - x j.castSucc| := by
        have hx := endpointPoint_eq_bound (ε := ε) a j.succ
        have hy := endpointPoint_eq_bound (ε := ε) (flipChoice a i) j.succ
        rw [flipChoice_of_ne a hlt.ne', lowerBound_succ] at hy
        rw [lowerBound_succ] at hx
        change x j.succ = if a j.succ then 1 - ε * x j.castSucc
          else ε * x j.castSucc at hx
        change y j.succ = if a j.succ then 1 - ε * y j.castSucc
          else ε * y j.castSucc at hy
        rw [hx, hy]
        cases a j.succ
        · simp only [Bool.false_eq_true, ite_false, ← mul_sub, abs_mul]
          rw [abs_of_nonneg hε]
        · simp only [ite_true]
          rw [show 1 - ε * y j.castSucc - (1 - ε * x j.castSucc) =
            ε * (x j.castSucc - y j.castSucc) by ring, abs_mul, abs_sub_comm,
            abs_of_nonneg hε]
      rw [hstep, ih hij', show (j.succ : ℕ) - i = (j.castSucc : ℕ) - i + 1 by
        have hj : (i : ℕ) ≤ j.castSucc := hij'
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega, pow_succ', mul_assoc]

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
  let vertexEquiv := endpointVertexEquiv hε₀ hε (n := n)
  let : Finite ((feasibleSet ε n).extremePoints K) := Finite.of_equiv _ vertexEquiv
  let visit (i : Fin (k + 1)) : (feasibleSet ε n).extremePoints K := ⟨p i, hp.1 i⟩
  have hmono : StrictMono ((fun x : (feasibleSet ε n).extremePoints K => objective x.val) ∘ visit) :=
    hp.2.1
  have hcard := path_length_lt_card hmono
  rw [← Nat.card_congr vertexEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact Nat.le_sub_one_of_lt hcard

end UWCommons.KleeMinty

namespace UWCommons.KleeMinty

open DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ε : K} {n : ℕ}

/-- Reflect the last coordinate in its interval's midpoint, leaving the prefix fixed. -/
@[expose] def reflectLast (x : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.lastCases (1 - x (Fin.last n)) (x ∘ Fin.castSucc)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem reflectLast_last (x : Fin (n + 1) → K) :
    reflectLast x (Fin.last n) = 1 - x (Fin.last n) := Fin.lastCases_last ..

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem reflectLast_castSucc (x : Fin (n + 1) → K) (i : Fin n) :
    reflectLast x i.castSucc = x i.castSucc := Fin.lastCases_castSucc ..

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reflectLast_apply_of_ne (x : Fin (n + 1) → K) {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) : reflectLast x i = x i := by
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j => exact reflectLast_castSucc x j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reflectLast_involutive (n : ℕ) : Function.Involutive (reflectLast (K := K) (n := n)) := by
  intro x
  funext i
  induction i using Fin.lastCases <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem lowerBound_reflectLast (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    lowerBound ε i (reflectLast x) = lowerBound ε i x := by
  induction i using Fin.cases <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reflecting the last coordinate interchanges the last two endpoints. -/
theorem reflectLast_endpointPoint (a : Fin (n + 1) → Bool) :
    reflectLast (endpointPointOver ε a) = endpointPointOver ε (flipChoice a (Fin.last n)) := by
  apply eq_endpointPoint_of_eq_bound
  intro i
  rw [lowerBound_reflectLast]
  have h := endpointPoint_eq_bound (ε := ε) a i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [reflectLast_last, flipChoice_same, h]
    cases a (Fin.last n) <;> simp
  · rw [reflectLast_apply_of_ne _ hi, flipChoice_of_ne a hi, h]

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
