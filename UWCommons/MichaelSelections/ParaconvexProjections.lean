module

public import UWCommons.MichaelSelections.HausdorffSelections
public import UWCommons.MichaelSelections.ParaconvexSelections

/-!
# Approximate projections onto uniformly paraconvex families

Let `F` be a family of nonempty closed uniformly `α`-paraconvex subsets
of a real Banach space, with `0 ≤ α < 1`. Suppose that the distance from
each fixed point to the fiber varies continuously. When the product of
the parameter and target spaces is paracompact Hausdorff, there is a
jointly continuous choice of approximate nearest point for every
`K > (1 - α)⁻¹`. The choice fixes points in the fiber, so it gives a
fiberwise retraction. With a separable target it also gives a countable
family of continuous selections dense in every fiber.

The approximate projection also works for an upper semicontinuous
pointwise paraconvexity bound `a x < 1` and a continuous factor `K`
with `K x > (1 - a x)⁻¹`. A Hausdorff-continuous family with continuous
`a` and `K` admits such a projection over any parameter space. The universal
parameter space then includes the bound and the factor as real coordinates.

For Hausdorff-continuous families the parameter space can be arbitrary:
first construct the retraction on the Hausdorff space of closed sets.
These are applications of Ernest Michael, *Paraconvex Sets*,
Math. Scand. **7** (1959), 372–376, Theorem 2.1(b), p. 374,
<https://doi.org/10.7146/math.scand.a-10583>. The distance test for lower
semicontinuity comes from §2 of his *Continuous Selections. I*,
<https://doi.org/10.2307/1969615>.
-/

public section

open Set Topology TopologicalSpace

namespace UWCommons.MichaelSelections

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint approximate nearest-point projection with an upper
semicontinuous paraconvexity bound and a continuous error factor. -/
theorem exists_fiberwise_approxNearest_of_varyingParaconvex [T2Space X]
    [ParacompactSpace (X × E)] {F : X → Set E} (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) {a : X → ℝ} (hpara : ∀ x, IsParaconvex (a x) (F x))
    (ha : UpperSemicontinuous a) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x < 1)
    (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x)))
    {K : C(X, ℝ)} (hK : ∀ x, (1 - a x)⁻¹ < K x) :
    ∃ R : C(X × E, E),
      (∀ x y, R (x, y) ∈ F x ∧ dist (R (x, y)) y ≤ K x * Metric.infDist y (F x)) ∧
      (∀ x y, y ∈ F x → R (x, y) = y) := by
  obtain ⟨R, hR⟩ := exists_selection_dist_le_mul_infDist_of_varyingParaconvex
    ((lowerHemicontinuous_of_continuous_infDist hne hd).comp continuous_fst)
    (fun p : X × E ↦ hne p.1) (fun p ↦ hclosed p.1) (fun p ↦ hpara p.1)
    (ha.comp continuous_fst) (fun p ↦ ha0 p.1) (fun p ↦ ha1 p.1)
    ⟨Prod.snd, continuous_snd⟩ (continuous_infDist_prod_iff.mpr hd)
    (K := K.comp ⟨Prod.fst, continuous_fst⟩) (fun p ↦ hK p.1)
  refine ⟨R, fun x y ↦ hR (x, y), fun x y hy ↦ dist_le_zero.mp ?_⟩
  simpa [Metric.infDist_zero_of_mem hy] using (hR (x, y)).2

/-- Continuous distances from fixed centers give jointly continuous
approximate projections onto closed uniformly paraconvex fibers. -/
theorem exists_fiberwise_approxNearest_of_paraconvex [T2Space X] [ParacompactSpace (X × E)]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {α : ℝ} (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x)))
    {K : ℝ} (hK : (1 - α)⁻¹ < K) :
    ∃ R : C(X × E, E),
      (∀ x y, R (x, y) ∈ F x ∧ dist (R (x, y)) y ≤ K * Metric.infDist y (F x)) ∧
      (∀ x y, y ∈ F x → R (x, y) = y) :=
  exists_fiberwise_approxNearest_of_varyingParaconvex hne hclosed hpara upperSemicontinuous_const
    (fun _ ↦ hα0) (fun _ ↦ hα1) hd (K := ContinuousMap.const X K) (fun _ ↦ hK)

/-- A single approximate nearest-point map works for every nonempty
closed `α`-paraconvex set in the Hausdorff topology. -/
theorem exists_approxNearest_HausdorffClosedParaconvex {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {K : ℝ} (hK : (1 - α)⁻¹ < K) :
    let P := {S : Closeds E // (S : Set E).Nonempty ∧ IsParaconvex α (S : Set E)}
    ∃ R : C(P × E, E),
      (∀ S y, R (S, y) ∈ (S.val : Set E) ∧
        dist (R (S, y)) y ≤ K * Metric.infDist y (S.val : Set E)) ∧
      (∀ S y, y ∈ (S.val : Set E) → R (S, y) = y) :=
  exists_fiberwise_approxNearest_of_paraconvex (fun S ↦ S.property.1)
    (fun S ↦ S.val.isClosed) (fun S ↦ S.property.2) hα0 hα1
    (fun _ ↦ continuous_infDist_of_continuous_closeds continuous_const continuous_subtype_val
      (fun S ↦ S.property.1)) hK

/-- A Hausdorff-continuous family gives a jointly continuous approximate
projection even when its parameter space is arbitrary. -/
theorem exists_fiberwise_approxNearest_of_continuous_paraconvex_closeds
    (F : C(X, Closeds E)) (hne : ∀ x, (F x : Set E).Nonempty)
    {α : ℝ} (hpara : ∀ x, IsParaconvex α (F x : Set E)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {K : ℝ} (hK : (1 - α)⁻¹ < K) :
    ∃ R : C(X × E, E),
      (∀ x y, R (x, y) ∈ (F x : Set E) ∧ dist (R (x, y)) y ≤ K * Metric.infDist y (F x : Set E)) ∧
      (∀ x y, y ∈ (F x : Set E) → R (x, y) = y) := by
  obtain ⟨R, hR, hfix⟩ := exists_approxNearest_HausdorffClosedParaconvex (E := E) hα0 hα1 hK
  let G (x : X) : {S : Closeds E // (S : Set E).Nonempty ∧ IsParaconvex α (S : Set E)} :=
    ⟨F x, hne x, hpara x⟩
  have hG : Continuous G := F.continuous.subtype_mk (fun x ↦ ⟨hne x, hpara x⟩)
  let φ : C(X × E, _) :=
    ⟨fun p ↦ (G p.1, p.2), (hG.comp continuous_fst).prodMk continuous_snd⟩
  exact ⟨R.comp φ, fun x y ↦ hR (G x) y, fun x y ↦ hfix (G x) y⟩

/-- For Hausdorff-continuous fibers, a continuous choice of the bound and
error factor suffices on an arbitrary parameter space. -/
theorem exists_fiberwise_approxNearest_of_continuous_varyingParaconvex_closeds
    (F : C(X, Closeds E)) (hne : ∀ x, (F x : Set E).Nonempty)
    (a K : C(X, ℝ)) (hpara : ∀ x, IsParaconvex (a x) (F x : Set E))
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x < 1) (hK : ∀ x, (1 - a x)⁻¹ < K x) :
    ∃ R : C(X × E, E),
      (∀ x y, R (x, y) ∈ (F x : Set E) ∧ dist (R (x, y)) y ≤ K x * Metric.infDist y (F x : Set E)) ∧
      (∀ x y, y ∈ (F x : Set E) → R (x, y) = y) := by
  let P := {p : Closeds E × ℝ × ℝ // (p.1 : Set E).Nonempty ∧ IsParaconvex p.2.1 (p.1 : Set E) ∧
    0 ≤ p.2.1 ∧ p.2.1 < 1 ∧ (1 - p.2.1)⁻¹ < p.2.2}
  let S : C(P, Closeds E) := ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  let bound : C(P, ℝ) := ⟨fun p ↦ p.val.2.1, (continuous_fst.comp continuous_snd).comp
    continuous_subtype_val⟩
  let factor : C(P, ℝ) := ⟨fun p ↦ p.val.2.2, (continuous_snd.comp continuous_snd).comp
    continuous_subtype_val⟩
  obtain ⟨r, hr, hfix⟩ := exists_fiberwise_approxNearest_of_varyingParaconvex
    (fun p : P ↦ p.property.1) (fun p ↦ (S p).isClosed) (fun p ↦ p.property.2.1)
    bound.continuous.upperSemicontinuous (fun p ↦ p.property.2.2.1) (fun p ↦ p.property.2.2.2.1)
    (fun _ ↦ continuous_infDist_of_continuous_closeds continuous_const S.continuous
      (fun p ↦ p.property.1)) (K := factor) (fun p ↦ p.property.2.2.2.2)
  let G (x : X) : P := ⟨(F x, a x, K x), hne x, hpara x, ha0 x, ha1 x, hK x⟩
  have hG : Continuous G := (F.continuous.prodMk (a.continuous.prodMk K.continuous)).subtype_mk _
  let φ : C(X × E, P × E) :=
    ⟨fun p ↦ (G p.1, p.2), (hG.comp continuous_fst).prodMk continuous_snd⟩
  exact ⟨r.comp φ, fun x y ↦ hr (G x) y, fun x y ↦ hfix (G x) y⟩

/-- Applying a continuous retraction to a dense sequence in the target
gives a sequence of selections dense in each closed fiber. -/
theorem exists_dense_sequence_selections_of_paraconvex [SeparableSpace E]
    [T2Space X] [ParacompactSpace (X × E)] {F : X → Set E}
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {α : ℝ} (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hd : ∀ y : E, Continuous (fun x ↦ Metric.infDist y (F x))) :
    ∃ seq : ℕ → C(X, E), ∀ x, closure (range (fun n ↦ seq n x)) = F x := by
  obtain ⟨R, hR, hfix⟩ := exists_fiberwise_approxNearest_of_paraconvex hne hclosed hpara
    hα0 hα1 hd (lt_add_one ((1 - α)⁻¹))
  let seq (n : ℕ) : C(X, E) :=
    ⟨fun x ↦ R (x, denseSeq E n), R.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨seq, fun x ↦ le_antisymm (closure_minimal ?_ (hclosed x)) ?_⟩
  · rintro y ⟨n, rfl⟩
    exact (hR x (denseSeq E n)).1
  · intro y hy
    let r (z : E) := R (x, z)
    have hr : Continuous r := R.continuous.comp (continuous_const.prodMk continuous_id)
    have hymem := image_closure_subset_closure_image hr
      (mem_image_of_mem r (denseRange_denseSeq E y))
    rwa [← range_comp, show r y = y from hfix x y hy] at hymem

end UWCommons.MichaelSelections
