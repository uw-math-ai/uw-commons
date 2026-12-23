module

public import UWCommons.MichaelSelections.ContinuousSelectionsI
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Convex.TotallyBounded

/-!
# Paraconvex selections from closed-convex-hull selections

Ernest Michael, *Paraconvex Sets*, Math. Scand. **7** (1959), 372–376,
<https://doi.org/10.7146/math.scand.a-10583>, Theorem 2.1, pp. 373–375.
Let $X$ be paracompact Hausdorff, $E$ a real Banach space, and
$0 \le \alpha < 1$. Every lower semicontinuous $F : X \to \mathcal P(E)$
with nonempty closed $\alpha$-paraconvex values has a continuous selection.
If a continuous $g : X \to E$ satisfies $d(g(x),F(x)) < r$ for a fixed
$r > 0$ and every $x$, there is a continuous selection $f$ with
$d(g(x),f(x)) < (1 + (1-\alpha)^{-1})r$ for every $x$.
Corollary 2.2, p. 375, extends every continuous map from a closed subset
of $X$ into a nonempty closed paraconvex subset of $E$.

The proof uses footnote 7 and Proposition 2.5 of Michael's *Continuous
Selections. I*, Ann. of Math. **63** (1956), 361–382,
<https://doi.org/10.2307/1969615>. Take the convex hull of each fiber's
intersection with an open ball around the current approximation, and
select continuously in the closures of these hulls. The paraconvexity
bound gives a geometrically smaller error at each step. The radius may
vary continuously with the domain point. The estimates then give
locally uniform convergence, which also handles families whose fibers
have unbounded distance from the origin.

For the variable bound, let `a : X → ℝ` be upper semicontinuous with
`0 ≤ a x < 1` and let each `F x` be `a x`-paraconvex. A lower
hemicontinuous family of nonempty closed fibers then admits a continuous
selection extending any continuous selection prescribed on a closed
subset of a paracompact Hausdorff domain. On a normal countably paracompact
domain, a separable Banach target suffices. Given a continuous initial map
`g` with continuous point-to-fiber distance, and a continuous factor `K`
with `K x > (1 - a x)⁻¹`, the selection can satisfy
`dist (f x) (g x) ≤ K x * Metric.infDist (g x) (F x)` everywhere.

The distance bound in Theorem 2.1(b) also gives a relative approximation
result. Let `F` have nonempty closed uniformly `α`-paraconvex values in a
real Banach space on a paracompact Hausdorff domain, with `0 ≤ α < 1`.
If the distance from a continuous map `g` to `F` is continuous, then for
every `K > (1 - α)⁻¹` there is a continuous selection which moves each
`g x` by at most `K` times its distance to `F x`. In particular it fixes
`g` wherever `g` is already a selection. This will include a
jointly continuous approximate projection for any Wijsman-continuous
family when the domain times the target is paracompact.

The abstract hull version proves Theorem 3.1 of *Paraconvex Sets*, p. 376.
In a complete metric space, take a hereditary family and an extensive
hull preserving containment in open balls. If lower semicontinuous
correspondences valued in the family admit continuous selections in
their closed hulls, all such correspondences whose values are nonempty,
closed and uniformly $\alpha$-paraconvex for that hull admit selections.
The source assumes the closed-hull selection property on every closed
subspace of the paracompact domain. The continuous radius allows the
iteration to use just the property on the domain itself. In particular,
the countably paracompact normal case of closed-convex selection in a
separable target gives the same domain characterization by selections
in closed uniformly paraconvex values.

The compact-value equivalences of §3 of *Continuous Selections. I* also
hold for uniformly `α`-paraconvex fibers, for every fixed `0 ≤ α < 1`.
For arbitrary real Banach targets, the compact value property is
equivalent to normality and locally finite refinability of point-finite
open covers. Allowing either compact values or the entire Banach space
gives the characterization of collectionwise normality. For separable
real Banach targets, both properties characterize normality. These
correspondences have nonempty lower hemicontinuous fibers, and in each
case a prescribed continuous selection on a closed set extends.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped NNReal

namespace UWCommons.MichaelSelections

section Hull

variable {E : Type*} [MetricSpace E]

/-- Michael's paraconvexity bound relative to a hull operation. For a ball
meeting the set, all points in the hull of the intersection have distance
at most `α * r` from the set, where `r` is the radius of the ball. -/
@[expose] def IsParaconvexWith (hull : Set E → Set E) (α : ℝ) (S : Set E) : Prop :=
  ∀ (c : E) (r : ℝ), (S ∩ Metric.ball c r).Nonempty →
    ∀ y ∈ hull (S ∩ Metric.ball c r), Metric.infDist y S ≤ α * r

/-- Increasing the paraconvexity bound preserves paraconvexity. -/
theorem IsParaconvexWith.mono {hull : Set E → Set E} {α β : ℝ} {S : Set E}
    (hS : IsParaconvexWith hull α S) (hαβ : α ≤ β) : IsParaconvexWith hull β S := by
  intro c r h y hy
  have hr := Metric.nonempty_ball.mp (h.mono inter_subset_right)
  exact (hS c r h y hy).trans (mul_le_mul_of_nonneg_right hαβ hr.le)

/-- The bound on the hull persists on its closure by continuity of distance
to the fixed set. -/
theorem IsParaconvexWith.le_of_mem_closure {hull : Set E → Set E} {α : ℝ} {S : Set E}
    (hS : IsParaconvexWith hull α S) {c y : E} {r : ℝ}
    (h : (S ∩ Metric.ball c r).Nonempty) (hy : y ∈ closure (hull (S ∩ Metric.ball c r))) :
    Metric.infDist y S ≤ α * r := by
  have hsub : hull (S ∩ Metric.ball c r) ⊆ {z | Metric.infDist z S ≤ α * r} :=
    fun z hz ↦ hS c r h z hz
  exact closure_minimal hsub
    (isClosed_le (Metric.continuous_infDist_pt (s := S)) continuous_const) hy

end Hull

section Truncation

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E]

private noncomputable def truncateAt (F : X → Set E) (u : X → E) (r : X → ℝ) (x : X) : Set E :=
  if 0 < r x then F x ∩ Metric.ball (u x) (r x) else {u x}

/-- At a zero radius, all nearby truncated fibers are nonempty and lie
within a distance tending to zero of the center at that point. -/
private theorem lowerHemicontinuous_truncateAt {F : X → Set E} (hF : LowerHemicontinuous F)
    {u : X → E} (hu : Continuous u) {r : X → ℝ} (hr : Continuous r)
    (hne : ∀ x, (truncateAt F u r x).Nonempty) :
    LowerHemicontinuous (truncateAt F u r) := by
  let B (x : X) := Metric.ball (u x) (r x)
  have hB : HasOpenCGraph B :=
    isOpen_lt (continuous_snd.dist (hu.comp continuous_fst)) (hr.comp continuous_fst)
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change (truncateAt F u r x ∩ U).Nonempty at hx
  by_cases hxpos : 0 < r x
  · have hx' : ((F x ∩ B x) ∩ U).Nonempty := by
      simpa only [truncateAt, ite_eq_left hxpos] using hx
    have hopen := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
      (hF.inter_hasOpenCGraph hB) U hU
    filter_upwards [(isOpen_lt continuous_const hr).mem_nhds hxpos, hopen.mem_nhds hx']
      with y hy hyU
    simpa only [truncateAt, ite_eq_left hy] using hyU
  · have hUx : u x ∈ U := by simpa [truncateAt, hxpos] using hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (u x) hUx
    have hnear : ∀ᶠ y in 𝓝 x, dist (u y) (u x) < ε / 2 :=
      (Metric.isOpen_ball.preimage hu).mem_nhds (Metric.mem_ball_self (half_pos hε))
    have hsmall : ∀ᶠ y in 𝓝 x, r y < ε / 2 :=
      (isOpen_lt hr continuous_const).mem_nhds ((le_of_not_gt hxpos).trans_lt (half_pos hε))
    filter_upwards [hnear, hsmall] with y hy hyr
    obtain ⟨z, hz⟩ := hne y
    refine ⟨z, hz, hball (Metric.mem_ball.mpr ?_)⟩
    by_cases hypos : 0 < r y
    · rw [truncateAt, ite_eq_left hypos] at hz
      have hzy := Metric.mem_ball.mp hz.2
      exact (dist_triangle z (u y) (u x)).trans_lt (by linarith)
    · have hz' : z = u y := by simpa [truncateAt, hypos] using hz
      rw [hz']
      exact hy.trans (half_lt_self hε)

end Truncation

section Iteration

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] [CompleteSpace E]
  {𝒟 : Set (Set E)} {hull : Set E → Set E} {α : ℝ} {F : X → Set E}

private theorem exists_selection_dist_le_of_truncation
    (hball : ∀ (x : X) ⦃S : Set E⦄, S ⊆ F x → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ (u : C(X, E)) (r : C(X, ℝ)), (∀ x, 0 ≤ r x) →
      (∀ x, truncateAt F u r x ⊆ F x) → (∀ x, (truncateAt F u r x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (truncateAt F u r x)))
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {a : X → ℝ} (hpara : ∀ x, IsParaconvexWith hull (a x) (F x))
    {q : C(X, ℝ)} (hq : ∀ x, 0 < q x) (hαq : ∀ x, a x < q x) (hq1 : ∀ x, q x < 1)
    (g : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hg : ∀ x, 0 < r x → Metric.infDist (g x) (F x) < r x)
    (hgzero : ∀ x, r x = 0 → g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) ≤ r x / (1 - q x) := by
  let R (n : ℕ) (x : X) := r x * q x ^ n
  let P (n : ℕ) (u : C(X, E)) :=
    (∀ x, 0 < r x → Metric.infDist (u x) (F x) < R n x) ∧
      ∀ x, r x = 0 → u x ∈ F x
  have hstep (n : ℕ) (u : C(X, E)) (hu : P n u) :
      ∃ v : C(X, E), P (n + 1) v ∧ ∀ x, dist (u x) (v x) ≤ R n x := by
    let Rn : C(X, ℝ) := ⟨R n, r.continuous.mul (q.continuous.pow n)⟩
    let G := truncateAt F u Rn
    have hRpos (x : X) : 0 < R n x ↔ 0 < r x :=
      mul_pos_iff_of_pos_right (pow_pos (hq x) n)
    have hRnonneg (x : X) : 0 ≤ R n x := mul_nonneg (hr x) (pow_nonneg (hq x).le n)
    have hGv (x : X) : G x ⊆ F x ∩ Metric.closedBall (u x) (R n x) := by
      by_cases hx : 0 < R n x
      · rw [show G x = F x ∩ Metric.ball (u x) (R n x) from ite_eq_left hx]
        exact inter_subset_inter_right _ Metric.ball_subset_closedBall
      · have hzero : r x = 0 := le_antisymm (le_of_not_gt (mt (hRpos x).mpr hx)) (hr x)
        rw [show G x = {u x} from ite_eq_right hx, singleton_subset_iff]
        exact ⟨hu.2 x hzero, Metric.mem_closedBall_self (hRnonneg x)⟩
    have hGF (x : X) : G x ⊆ F x := (hGv x).trans inter_subset_left
    have hGne (x : X) : (G x).Nonempty := by
      by_cases hx : 0 < R n x
      · rw [show G x = F x ∩ Metric.ball (u x) (R n x) from ite_eq_left hx]
        obtain ⟨z, hz, hd⟩ := (Metric.infDist_lt_iff (hne x)).mp (hu.1 x ((hRpos x).mp hx))
        exact ⟨z, hz, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
      · rw [show G x = {u x} from ite_eq_right hx]
        exact singleton_nonempty _
    obtain ⟨v, hv⟩ := hselect u Rn hRnonneg hGF hGne
    have hvdist (x : X) : dist (u x) (v x) ≤ R n x := by
      rw [dist_comm]
      by_contra! h
      obtain ⟨s, hRs, hsv⟩ := exists_between h
      have hGs : G x ⊆ Metric.ball (u x) s :=
        ((hGv x).trans inter_subset_right).trans (Metric.closedBall_subset_ball hRs)
      have hvs := closure_minimal
        ((hball x (hGF x) ((hRnonneg x).trans_lt hRs) hGs).trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall (hv x)
      exact hsv.not_ge (Metric.mem_closedBall.mp hvs)
    refine ⟨v, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hvdist⟩
    · have hG : G x = F x ∩ Metric.ball (u x) (R n x) := ite_eq_left ((hRpos x).mpr hx)
      have hclose := (hpara x).le_of_mem_closure
        (hG ▸ hGne x) (show v x ∈ closure (hull (F x ∩ Metric.ball (u x) (R n x))) from
          hG ▸ hv x)
      refine hclose.trans_lt ?_
      calc
        a x * R n x < q x * R n x := mul_lt_mul_of_pos_right (hαq x) ((hRpos x).mpr hx)
        _ = R (n + 1) x := by simp only [R, pow_succ]; ring
    · have heq : u x = v x := dist_le_zero.mp (by simpa [R, hx] using hvdist x)
      exact heq ▸ hu.2 x hx
  choose! step hstep using hstep
  let u : ℕ → C(X, E) := Nat.rec g step
  have hu (n : ℕ) : P n (u n) := by
    induction n with
    | zero => exact ⟨by simpa [R, u] using hg, hgzero⟩
    | succ n ih => exact (hstep n (u n) ih).1
  have hd (x : X) (n : ℕ) : dist (u n x) (u (n + 1) x) ≤ r x * q x ^ n :=
    (hstep n (u n) (hu n)).2 x
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (q x) (r x) (hq1 x) (hd x))
  have htail (n : ℕ) (x : X) : dist (u n x) (f x) ≤ r x * q x ^ n / (1 - q x) :=
    dist_le_of_le_geometric_of_tendsto (q x) (r x) (hq1 x) (hd x) (hf x) n
  have hunif : TendstoLocallyUniformly (fun n x ↦ u n x) f atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x ↦ ?_
    let M := r x + 1
    obtain ⟨p, hxp, hp1⟩ := exists_between (hq1 x)
    have hp0 := (hq x).trans hxp
    have hlim : Tendsto (fun n : ℕ ↦ M * p ^ n / (1 - p)) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
      simpa using (hp.const_mul M).div_const (1 - p)
    refine ⟨{y | r y < M} ∩ {y | q y < p}, inter_mem
      ((isOpen_lt r.continuous continuous_const).mem_nhds (lt_add_one (r x)))
      ((isOpen_lt q.continuous continuous_const).mem_nhds hxp), ?_⟩
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn y hy
    rw [dist_comm]
    apply (htail n y).trans_lt
    have hpow := pow_le_pow_left₀ (hq y).le hy.2.le n
    have hnum := mul_le_mul hy.1.le hpow (pow_nonneg (hq y).le n)
      ((hr y).trans hy.1.le)
    calc
      r y * q y ^ n / (1 - q y) ≤ M * p ^ n / (1 - p) :=
        div_le_div₀ (mul_nonneg ((hr y).trans hy.1.le) (pow_nonneg hp0.le n)) hnum
          (sub_pos.mpr hp1) (sub_le_sub_left hy.2.le 1)
      _ < ε := hn
  refine ⟨⟨f, hunif.continuous (.of_forall fun n ↦ (u n).continuous)⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hqpow := tendsto_pow_atTop_nhds_zero_of_lt_one (hq x).le (hq1 x)
    have herr : Tendsto (fun n : ℕ ↦ r x * q x ^ n) atTop (𝓝 0) := by
      simpa using hqpow.const_mul (r x)
    have hdist : Tendsto (fun n ↦ Metric.infDist (u n x) (F x)) atTop
        (𝓝 (Metric.infDist (f x) (F x))) :=
      (Metric.continuous_infDist_pt (s := F x)).continuousAt.tendsto.comp (hf x)
    apply (IsClosed.mem_iff_infDist_zero (hclosed x) (hne x)).mpr
    have hle (n : ℕ) : Metric.infDist (u n x) (F x) ≤ r x * q x ^ n := by
      rcases (hr x).eq_or_lt with hzero | hpos
      · rw [Metric.infDist_zero_of_mem ((hu n).2 x hzero.symm), ← hzero, zero_mul]
      · exact ((hu n).1 x hpos).le
    exact le_antisymm (le_of_tendsto_of_tendsto' hdist herr hle) Metric.infDist_nonneg
  · simpa [u] using htail 0 x

/-- The geometric refinement of Michael's 1959 Theorem 3.1 with a
continuous contraction factor. The bound and the initial radius can vary
pointwise, and a zero radius fixes the initial value. -/
theorem exists_selection_dist_le_of_varyingParaconvexWith
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    {a : X → ℝ} (hpara : ∀ x, IsParaconvexWith hull (a x) (F x))
    {q : C(X, ℝ)} (hq : ∀ x, 0 < q x) (hαq : ∀ x, a x < q x) (hq1 : ∀ x, q x < 1)
    (g : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hg : ∀ x, 0 < r x → Metric.infDist (g x) (F x) < r x)
    (hgzero : ∀ x, r x = 0 → g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) ≤ r x / (1 - q x) :=
  exists_selection_dist_le_of_truncation
    (fun x _ hsub _ _ hp hB ↦ hball (hhered (hD x) hsub) hp hB)
    (fun u ρ _ hsubset hneG ↦ hselect _
      (lowerHemicontinuous_truncateAt hF u.continuous ρ.continuous hneG)
      (fun x ↦ hhered (hD x) (hsubset x)) hneG)
    hne hclosed hpara hq hαq hq1 g r hr hg hgzero

/-- Geometric refinement also allows the radius to vanish where the
initial approximation belongs to the fiber. At such points the selection
fixes the initial approximation. -/
theorem exists_selection_dist_le_of_paraconvexWith_nonneg
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvexWith hull α (F x))
    {q : ℝ} (hq : 0 < q) (hαq : α < q) (hq1 : q < 1)
    (g : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x)
    (hg : ∀ x, 0 < r x → Metric.infDist (g x) (F x) < r x)
    (hgzero : ∀ x, r x = 0 → g x ∈ F x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) ≤ r x / (1 - q) :=
  exists_selection_dist_le_of_varyingParaconvexWith hhered hball hselect hF hD hne hclosed hpara
    (q := ContinuousMap.const X q) (fun _ ↦ hq) (fun _ ↦ hαq) (fun _ ↦ hq1) g r hr hg hgzero

/-- Geometric refinement of a continuous approximate selection with
positive continuous radii. -/
theorem exists_selection_dist_le_of_paraconvexWith
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvexWith hull α (F x))
    {q : ℝ} (hq : 0 < q) (hαq : α < q) (hq1 : q < 1)
    (g : C(X, E)) (r : C(X, ℝ)) (hr : ∀ x, 0 < r x)
    (hg : ∀ x, Metric.infDist (g x) (F x) < r x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) ≤ r x / (1 - q) :=
  exists_selection_dist_le_of_paraconvexWith_nonneg hhered hball hselect hF hD hne hclosed hpara
    hq hαq hq1 g r (fun x ↦ (hr x).le) (fun x _ ↦ hg x)
    (fun x hx ↦ ((hr x).ne' hx).elim)

end Iteration

section Existence

variable {X E : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyParacompactSpace X]
  [MetricSpace E] [CompleteSpace E] {F : X → Set E}

omit [CompleteSpace E] in
/-- A lower hemicontinuous correspondence with nonempty values admits a
positive continuous majorant of the distance from any fixed point to
its fibers. The admissible radii are rays with open lower sections. -/
private theorem exists_continuous_radius (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (c : E) :
    ∃ r : C(X, ℝ), ∀ x, Metric.infDist c (F x) < r x := by
  let G (x : X) := Ioi (Metric.infDist c (F x))
  have hG : HasOpenLowerSections G := by
    rw [hasOpenLowerSections_iff_isOpen]
    intro r
    have heq : {x | r ∈ G x} = {x | (F x ∩ Metric.ball c r).Nonempty} := by
      ext x
      change Metric.infDist c (F x) < r ↔ (F x ∩ Metric.ball c r).Nonempty
      rw [Metric.infDist_lt_iff (hne x)]
      simp only [Set.Nonempty, mem_inter_iff, Metric.mem_ball, dist_comm c]
    rw [heq]
    exact lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ Metric.isOpen_ball
  exact exists_selection_of_openLowerSections_of_countable_range hG (fun x ↦ convex_Ioi _)
    Nat.cast (fun x ↦ exists_nat_gt (Metric.infDist c (F x)))

private theorem exists_selection_of_paraconvexWith_of_contraction
    {𝒟 : Set (Set E)} {hull : Set E → Set E} {a : X → ℝ}
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hpara : ∀ x, IsParaconvexWith hull (a x) (F x))
    {q : C(X, ℝ)} (hq : ∀ x, 0 < q x) (haq : ∀ x, a x < q x) (hq1 : ∀ x, q x < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  classical
  by_cases hX : Nonempty X
  · let c : E := (hne hX.some).some
    obtain ⟨r, hr⟩ := exists_continuous_radius hF hne c
    have hrpos (x : X) := Metric.infDist_nonneg.trans_lt (hr x)
    obtain ⟨f, hf, _⟩ := exists_selection_dist_le_of_varyingParaconvexWith hhered hball hselect
      hF hD hne hclosed hpara hq haq hq1 (ContinuousMap.const X c) r (fun x ↦ (hrpos x).le)
      (fun x _ ↦ hr x) (fun x hx ↦ ((hrpos x).ne' hx).elim)
    exact ⟨f, hf⟩
  · let : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim⟩

/-- Michael, *Paraconvex Sets*, Theorem 3.1. A closed-hull selection property
for a hereditary class with a ball-preserving hull gives exact selection
for closed uniformly paraconvex fibers of that class. -/
theorem exists_selection_of_paraconvexWith
    {𝒟 : Set (Set E)} {hull : Set E → Set E} {α : ℝ}
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hpara : ∀ x, IsParaconvexWith hull α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨q, hq, hq1⟩ := exists_between (max_lt hα zero_lt_one)
  exact exists_selection_of_paraconvexWith_of_contraction hhered hball hselect hF hD hne hclosed
    hpara (q := ContinuousMap.const X q) (fun _ ↦ (le_max_right α 0).trans_lt hq)
    (fun _ ↦ (le_max_left α 0).trans_lt hq) (fun _ ↦ hq1)

/-- An upper semicontinuous pointwise paraconvexity bound below one suffices
in Michael's closed-hull transfer theorem. Strict insertion supplies the
continuous contraction factor for the iteration. -/
theorem exists_selection_of_varyingParaconvexWith
    {𝒟 : Set (Set E)} {hull : Set E → Set E} {a : X → ℝ}
    (hhered : ∀ ⦃S T : Set E⦄, S ∈ 𝒟 → T ⊆ S → T ∈ 𝒟)
    (hball : ∀ ⦃S : Set E⦄, S ∈ 𝒟 → ∀ ⦃c : E⦄ ⦃r : ℝ⦄, 0 < r →
      S ⊆ Metric.ball c r → hull S ⊆ Metric.ball c r)
    (hselect : ∀ G : X → Set E, LowerHemicontinuous G →
      (∀ x, G x ∈ 𝒟) → (∀ x, (G x).Nonempty) →
        ∃ f : C(X, E), ∀ x, f x ∈ closure (hull (G x)))
    (hF : LowerHemicontinuous F) (hD : ∀ x, F x ∈ 𝒟) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hpara : ∀ x, IsParaconvexWith hull (a x) (F x))
    (ha : UpperSemicontinuous a) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  obtain ⟨q, hq⟩ := countablyParacompactNormal_iff_hasStrictRealInsertion.mp
    ⟨inferInstance, inferInstance⟩ a (fun _ ↦ 1) ha lowerSemicontinuous_const ha1
  exact exists_selection_of_paraconvexWith_of_contraction hhered hball hselect hF hD hne hclosed
    hpara (fun x ↦ (ha0 x).trans_lt (hq x).1) (fun x ↦ (hq x).1) (fun x ↦ (hq x).2)

omit [CompleteSpace E] in
/-- Local uniform paraconvexity gives a continuous choice of bounds below
one. The open sets of points with a neighborhood on which a fixed bound
works are increasing in that bound. A countable rational family covers the
domain and continuous selection in the corresponding intervals gives the
bound. -/
theorem exists_continuous_paraconvexBound {hull : Set E → Set E}
    (hlocal : ∀ x, ∃ a < 1, ∀ᶠ y in 𝓝 x, IsParaconvexWith hull a (F y)) :
    ∃ q : C(X, ℝ), ∀ x, (0 < q x ∧ q x < 1) ∧ IsParaconvexWith hull (q x) (F x) := by
  let U (b : ℝ) : Set X := interior {y | IsParaconvexWith hull b (F y)}
  have hmono : Monotone U := fun a b hab ↦ interior_mono (fun _ hy ↦ hy.mono hab)
  let G (x : X) : Set ℝ := {b | 0 < b ∧ b < 1 ∧ x ∈ U b}
  have hG : HasOpenLowerSections G := by
    rw [hasOpenLowerSections_iff_isOpen]
    intro b
    by_cases hb : 0 < b ∧ b < 1
    · convert (isOpen_interior : IsOpen (U b)) using 1
      ext x
      change (0 < b ∧ b < 1 ∧ x ∈ U b) ↔ x ∈ U b
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hb.1, hb.2, h⟩⟩
    · convert isOpen_empty (X := X) using 1
      ext x
      simp only [G, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hb ⟨h.1, h.2.1⟩
  have hconv (x : X) : Convex ℝ (G x) := by
    intro a ha b hb s t hs ht hst
    have hab (c : ℝ) (hc : c ≤ a) (hd : c ≤ b) : c ≤ s * a + t * b := by
      nlinarith only [mul_le_mul_of_nonneg_left hc hs, mul_le_mul_of_nonneg_left hd ht,
        congrArg (fun r ↦ r * c) hst]
    have hm : x ∈ U (min a b) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        exact ha.2.2
      · rw [min_eq_right h]
        exact hb.2.2
    change 0 < s * a + t * b ∧ s * a + t * b < 1 ∧ x ∈ U (s * a + t * b)
    have hsab : s * a + t * b ∈ Ioo (0 : ℝ) 1 :=
      (convex_Ioo (0 : ℝ) 1) (show a ∈ Ioo (0 : ℝ) 1 from ⟨ha.1, ha.2.1⟩)
        (show b ∈ Ioo (0 : ℝ) 1 from ⟨hb.1, hb.2.1⟩) hs ht hst
    exact ⟨hsab.1, hsab.2, hmono (hab _ (min_le_left a b) (min_le_right a b)) hm⟩
  have hrat (x : X) : ∃ b : ℚ, (b : ℝ) ∈ G x := by
    obtain ⟨a, ha, hxa⟩ := hlocal x
    obtain ⟨b, hb, hb1⟩ := exists_rat_btwn (max_lt zero_lt_one ha)
    exact ⟨b, (le_max_left 0 a).trans_lt hb, hb1,
      hmono ((le_max_right 0 a).trans hb.le) (mem_interior_iff_mem_nhds.mpr hxa)⟩
  obtain ⟨q, hq⟩ := exists_selection_of_openLowerSections_of_countable_range hG hconv Rat.cast hrat
  exact ⟨q, fun x ↦ ⟨⟨(hq x).1, (hq x).2.1⟩, interior_subset (hq x).2.2⟩⟩

end Existence

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Michael's metric paraconvexity for the ordinary real convex hull. -/
abbrev IsParaconvex (α : ℝ) (S : Set E) : Prop :=
  IsParaconvexWith (convexHull ℝ) α S

/-- Every convex subset is `α`-paraconvex for any nonnegative `α`. -/
theorem isParaconvex_of_convex {S : Set E} (hS : Convex ℝ S) {α : ℝ} (hα : 0 ≤ α) :
    IsParaconvex α S := by
  intro c r h y hy
  have hyS := convexHull_min inter_subset_left hS hy
  rw [Metric.infDist_zero_of_mem hyS]
  exact mul_nonneg hα (Metric.nonempty_ball.mp (h.mono inter_subset_right)).le

/-- A closed set is zero-paraconvex precisely when it is convex. -/
theorem isParaconvex_zero_iff_convex {S : Set E} (hS : IsClosed S) :
    IsParaconvex 0 S ↔ Convex ℝ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ isParaconvex_of_convex h le_rfl⟩
  intro x hx y hy a b ha hb hab
  let r := max (dist x (0 : E)) (dist y 0) + 1
  have hx' : x ∈ S ∩ Metric.ball (0 : E) r := ⟨hx, Metric.mem_ball.mpr
    ((le_max_left _ _).trans_lt (lt_add_one _))⟩
  have hy' : y ∈ S ∩ Metric.ball (0 : E) r := ⟨hy, Metric.mem_ball.mpr
    ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  have hz := (convex_convexHull ℝ (S ∩ Metric.ball (0 : E) r))
    (subset_convexHull ℝ _ hx') (subset_convexHull ℝ _ hy') ha hb hab
  have hle := h 0 r ⟨x, hx'⟩ _ hz
  rw [zero_mul] at hle
  exact (hS.mem_iff_infDist_zero ⟨x, hx⟩).mpr (le_antisymm hle Metric.infDist_nonneg)

end Normed

section CompactParaconvex

universe u v

variable {X : Type u} {E : Type v} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {F : X → Set E} {α : ℝ}

private theorem closedConvexHull_compact_of_subset {S K : Set E} (hK : IsCompact K)
    (hSK : S ⊆ K) : IsCompact (closure (convexHull ℝ S)) :=
  (hK.totallyBounded.subset hSK).convexHull.closure.isCompact_of_isClosed isClosed_closure

omit [CompleteSpace E] in
/-- A continuous initial radius for the compact-or-whole case.
The norm images have compact interval hulls on the compact fibers
and the half-line of nonnegative numbers on the whole-space fibers. -/
private theorem exists_radius_of_compact_or_whole [NormalSpace X] [Nontrivial E]
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ) :
    ∃ r : C(X, ℝ), ∀ x, Metric.infDist (0 : E) (F x) < r x := by
  let G (x : X) := closure (convexHull ℝ (norm '' F x))
  let S : Set X := {x | F x = univ}
  have hG : LowerHemicontinuous G :=
    (lowerHemicontinuous_image_of_continuous continuous_norm hF).convexHull.closure
  have hhalf (x : X) (hx : x ∈ S) : G x = Ici 0 := by
    have hx' : F x = univ := hx
    simp only [G, hx', image_univ, range_norm E, (convex_Ici (0 : ℝ)).convexHull_eq,
      isClosed_Ici.closure_eq]
  have hcompact (x : X) (hx : x ∉ S) : IsCompact (G x) :=
    closedConvexHull_compact_of_subset (((hcomp x).resolve_right hx).image continuous_norm)
      Subset.rfl
  let p : C(X × ℝ, ℝ) := ⟨fun z ↦ max z.2 0, continuous_snd.max continuous_const⟩
  obtain ⟨s, hs⟩ := exists_selection_of_normalSpace_of_nearest_on hG
    (fun x ↦ ((hne x).image norm).convexHull.mono subset_closure)
    (fun x ↦ (convex_convexHull ℝ (norm '' F x)).closure) (fun _ ↦ isClosed_closure)
    (S := S) hcompact p (fun x hx y ↦ by
      change max y 0 ∈ G x ∧ ∀ z ∈ G x, dist y (max y 0) ≤ dist y z
      rw [hhalf x hx]
      refine ⟨le_max_right _ _, fun z hz ↦ ?_⟩
      rcases le_total 0 y with h | h
      · simp [max_eq_left h]
      · change 0 ≤ z at hz
        rw [max_eq_right h, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h.trans hz))]
        linarith)
  refine ⟨s + ContinuousMap.const X 1, fun x ↦ ?_⟩
  have hsub : norm '' F x ⊆ Ici (Metric.infDist (0 : E) (F x)) := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [mem_Ici, dist_zero_left] using Metric.infDist_le_dist_of_mem hy (x := (0 : E))
  have hle : Metric.infDist (0 : E) (F x) ≤ s x :=
    closure_minimal (convexHull_min hsub (convex_Ici _)) isClosed_Ici (hs x)
  exact hle.trans_lt (lt_add_one _)

private theorem exists_selection_of_compact_or_whole_paraconvex
    [NormalSpace X]
    (select : ∀ (G : X → Set E), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, Convex ℝ (G x)) →
      ∀ (c : C(X, E)) (r : C(X, ℝ)), (∀ x, 0 ≤ r x) →
      (∀ x, IsCompact (G x) ∨ F x = univ ∧ G x = Metric.closedBall (c x) (r x)) →
        ∃ f : C(X, E), ∀ x, f x ∈ G x)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨ContinuousMap.const X 0, fun x ↦ by
      obtain ⟨y, hy⟩ := hne x
      rwa [Subsingleton.elim (0 : E) y]⟩
  obtain ⟨r, hr⟩ := exists_radius_of_compact_or_whole hF hne hcomp
  obtain ⟨q, hq, hq1⟩ := exists_between (max_lt hα zero_lt_one)
  have hclosed (x : X) : IsClosed (F x) :=
    (hcomp x).elim IsCompact.isClosed (fun h ↦ h ▸ isClosed_univ)
  have hrpos (x : X) : 0 < r x := Metric.infDist_nonneg.trans_lt (hr x)
  have htrunc (c : C(X, E)) (ρ : C(X, ℝ)) (hρ : ∀ x, 0 ≤ ρ x)
      (hsubset : ∀ x, truncateAt F c ρ x ⊆ F x)
      (hnonempty : ∀ x, (truncateAt F c ρ x).Nonempty) :
      ∃ f : C(X, E), ∀ x, f x ∈ closure (convexHull ℝ (truncateAt F c ρ x)) := by
    let G := truncateAt F c ρ
    have hG := lowerHemicontinuous_truncateAt hF c.continuous ρ.continuous hnonempty
    apply select _ hG.convexHull.closure (fun x ↦ (hnonempty x).convexHull.mono subset_closure)
      (fun x ↦ (convex_convexHull ℝ (G x)).closure) c ρ hρ
    intro x
    rcases hcomp x with hK | hwhole
    · exact Or.inl (closedConvexHull_compact_of_subset hK (hsubset x))
    refine Or.inr ⟨hwhole, ?_⟩
    change closure (convexHull ℝ (G x)) = Metric.closedBall (c x) (ρ x)
    rcases (hρ x).eq_or_lt with hzero | hpos
    · have hGx : G x = {c x} := by simp [G, truncateAt, ← hzero]
      rw [hGx, convexHull_singleton, closure_singleton, ← hzero, Metric.closedBall_zero]
    · have hGx : G x = Metric.ball (c x) (ρ x) := by simp [G, truncateAt, hpos, hwhole]
      rw [hGx, (convex_ball (c x) (ρ x)).convexHull_eq, closure_ball _ hpos.ne']
  obtain ⟨f, hf, _⟩ := exists_selection_dist_le_of_truncation
    (hull := convexHull ℝ) (F := F)
    (fun _ _ _ c s _ hsub ↦ convexHull_min hsub (convex_ball c s))
    htrunc hne hclosed hpara (q := ContinuousMap.const X q)
    (fun _ ↦ (le_max_right α 0).trans_lt hq) (fun _ ↦ (le_max_left α 0).trans_lt hq)
    (fun _ ↦ hq1)
    (ContinuousMap.const X 0) r (fun x ↦ (hrpos x).le) (fun x _ ↦ hr x)
    (fun x hx ↦ ((hrpos x).ne' hx).elim)
  exact ⟨f, hf⟩

/-- The compact-convex selection theorem on a normal domain with locally
finite refinements of point-finite covers extends to compact uniformly
paraconvex fibers. -/
theorem exists_selection_of_compact_paraconvex_of_pointFiniteCoverRefinements
    [NormalSpace X] (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_compact_or_whole_paraconvex
    (fun G hG hneG hconv _ _ _ hGcomp ↦
      exists_selection_of_pointFiniteCoverRefinements hX hG hneG hconv
        (fun x ↦ (hGcomp x).elim id fun h ↦ by
          have hE : IsCompact (univ : Set E) := h.1 ▸ hcomp x
          exact hE.of_isClosed_subset (h.2 ▸ Metric.isClosed_closedBall) (subset_univ _)))
    hF hne (fun x ↦ Or.inl (hcomp x)) hpara hα

/-- Collectionwise normality gives continuous selections of compact
uniformly paraconvex values with the whole target also allowed as a value. -/
theorem exists_selection_of_compact_or_whole_paraconvex_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_compact_or_whole_paraconvex
    (fun _ hG hneG hconv c r hr hGcomp ↦
      exists_selection_of_collectionwiseNormal_of_compact_or_movingClosedBall hX hG hneG hconv
        c r hr (fun x ↦ (hGcomp x).imp_right And.right))
    hF hne hcomp hpara hα

/-- For a separable Banach target, normality gives a continuous selection
of compact uniformly paraconvex fibers or the whole space. -/
theorem exists_selection_of_compact_or_whole_paraconvex_of_normalSpace
    [NormalSpace X] [SeparableSpace E] (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_compact_or_whole_paraconvex
    (fun _ hG hneG hconv c r hr hGcomp ↦
      exists_selection_of_normalSpace_of_compact_or_movingClosedBall hG hneG hconv c r hr
        (fun x ↦ (hGcomp x).imp_right And.right))
    hF hne hcomp hpara hα

omit [CompleteSpace E] in
private theorem exists_selection_extend_of_paraconvex_of_value_property
    {a : X → ℝ} {P : Set E → Prop} (hP : ∀ y, P {y})
    (select : ∀ G : X → Set E, LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
      (∀ x, P (G x)) → (∀ x, IsParaconvex (a x) (G x)) → ∃ f : C(X, E), ∀ x, f x ∈ G x)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hcomp : ∀ x, P (F x)) (hpara : ∀ x, IsParaconvex (a x) (F x)) (ha : ∀ x, 0 ≤ a x)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_value_property
    (P := fun x s ↦ s.Nonempty ∧ P s ∧ IsParaconvex (a x) s)
    (fun x y ↦ ⟨singleton_nonempty _, hP y, isParaconvex_of_convex (convex_singleton _) (ha x)⟩)
    (fun G hG hPG ↦ select G hG (fun x ↦ (hPG x).1) (fun x ↦ (hPG x).2.1)
      (fun x ↦ (hPG x).2.2)) hF (fun x ↦ ⟨hne x, hcomp x, hpara x⟩) hA hg

/-- Closed-set prescription for the compact paraconvex selection theorem
with locally finite refinements of point-finite covers. -/
theorem exists_selection_extend_of_compact_paraconvex_of_pointFiniteCoverRefinements
    [NormalSpace X] (hX : HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, v} X)
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_paraconvex_of_value_property (a := fun _ ↦ α) (P := IsCompact)
    (fun _ ↦ isCompact_singleton)
    (fun _ hG hneG hKG hparaG ↦
      exists_selection_of_compact_paraconvex_of_pointFiniteCoverRefinements hX hG hneG
        hKG hparaG hα₁) hF hne hcomp hpara (fun _ ↦ hα₀) hA hg

/-- Closed-set prescription for compact paraconvex or whole-space values
on a collectionwise normal domain. -/
theorem exists_selection_extend_of_compact_or_whole_paraconvex_of_collectionwiseNormal
    (hX : CollectionwiseNormalSpace X) (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hpara : ∀ x, IsParaconvex α (F x)) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_paraconvex_of_value_property (a := fun _ ↦ α)
    (P := fun s ↦ IsCompact s ∨ s = univ) (fun _ ↦ Or.inl isCompact_singleton)
    (fun _ hG hneG hKG hparaG ↦
      exists_selection_of_compact_or_whole_paraconvex_of_collectionwiseNormal hX hG hneG
        hKG hparaG hα₁) hF hne hcomp hpara (fun _ ↦ hα₀) hA hg

/-- Closed-set prescription for compact paraconvex or whole-space values
in a separable target on a normal domain. -/
theorem exists_selection_extend_of_compact_or_whole_paraconvex_of_normalSpace
    [NormalSpace X] [SeparableSpace E] (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x) ∨ F x = univ)
    (hpara : ∀ x, IsParaconvex α (F x)) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_paraconvex_of_value_property (a := fun _ ↦ α)
    (P := fun s ↦ IsCompact s ∨ s = univ) (fun _ ↦ Or.inl isCompact_singleton)
    (fun _ hG hneG hKG hparaG ↦
      exists_selection_of_compact_or_whole_paraconvex_of_normalSpace hG hneG hKG hparaG hα₁)
    hF hne hcomp hpara (fun _ ↦ hα₀) hA hg

variable {Y : Type u} [TopologicalSpace Y]

/-- Normality with locally finite refinements of point-finite covers is
equivalent to compact paraconvex selection with closed-set prescription. -/
theorem normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactParaconvexSelectionExtensions
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    NormalSpace Y ∧ HasLocallyFiniteRefinementsOfPointFiniteCovers.{u, u} Y ↔
      ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (G : Y → Set B), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
        (∀ x, IsCompact (G x)) → (∀ x, IsParaconvex α (G x)) →
        ∀ (A : Set Y), IsClosed A → ∀ g : C(A, B), (∀ a : A, g a ∈ G a.val) →
          ∃ f : C(Y, B), (∀ x, f x ∈ G x) ∧ f.restrict A = g := by
  constructor
  · rintro ⟨hN, hP⟩ B _ _ _ G hG hne hcomp hpara A hA g hg
    let : NormalSpace Y := hN
    exact exists_selection_extend_of_compact_paraconvex_of_pointFiniteCoverRefinements
      hP hG hne hcomp hpara hα₀ hα₁ hA hg
  · intro h
    apply normalSpace_and_pointFiniteCoverRefinements_iff_hasCompactConvexSelections.mpr
    intro B _ _ _ G hG hne hconv hcomp
    obtain ⟨f, hf, _⟩ := h B G hG hne hcomp (fun x ↦ isParaconvex_of_convex (hconv x) hα₀)
      ∅ isClosed_empty (ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩

/-- The compact-or-whole paraconvex selection extension property characterizes
collectionwise normality for every fixed paraconvexity constant in `[0, 1)`. -/
theorem collectionwiseNormal_iff_hasCompactOrWholeParaconvexSelectionExtensions
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    CollectionwiseNormalSpace Y ↔
      ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (G : Y → Set B), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
        (∀ x, IsCompact (G x) ∨ G x = univ) → (∀ x, IsParaconvex α (G x)) →
        ∀ (A : Set Y), IsClosed A → ∀ g : C(A, B), (∀ a : A, g a ∈ G a.val) →
          ∃ f : C(Y, B), (∀ x, f x ∈ G x) ∧ f.restrict A = g := by
  constructor
  · intro hN B _ _ _ G hG hne hcomp hpara A hA g hg
    exact exists_selection_extend_of_compact_or_whole_paraconvex_of_collectionwiseNormal
      hN hG hne hcomp hpara hα₀ hα₁ hA hg
  · intro h
    apply collectionwiseNormal_iff_hasCompactOrWholeConvexSelections.mpr
    intro B _ _ _ G hG hne hconv hcomp
    obtain ⟨f, hf, _⟩ := h B G hG hne hcomp (fun x ↦ isParaconvex_of_convex (hconv x) hα₀)
      ∅ isClosed_empty (ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩

/-- In separable Banach targets, the compact-or-whole paraconvex selection
extension property characterizes normality. -/
theorem normalSpace_iff_hasSeparableCompactOrWholeParaconvexSelectionExtensions
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    NormalSpace Y ↔
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace B]
        (G : Y → Set B), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
        (∀ x, IsCompact (G x) ∨ G x = univ) → (∀ x, IsParaconvex α (G x)) →
        ∀ (A : Set Y), IsClosed A → ∀ g : C(A, B), (∀ a : A, g a ∈ G a.val) →
          ∃ f : C(Y, B), (∀ x, f x ∈ G x) ∧ f.restrict A = g := by
  constructor
  · intro hN B _ _ _ _ G hG hne hcomp hpara A hA g hg
    let : NormalSpace Y := hN
    exact exists_selection_extend_of_compact_or_whole_paraconvex_of_normalSpace
      hG hne hcomp hpara hα₀ hα₁ hA hg
  · intro h
    apply normalSpace_iff_hasSeparableCompactOrWholeConvexSelections.mpr
    intro B _ _ _ _ G hG hne hconv hcomp
    obtain ⟨f, hf, _⟩ := h B G hG hne hcomp (fun x ↦ isParaconvex_of_convex (hconv x) hα₀)
      ∅ isClosed_empty (ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩

/-- On the separable-target characterization of normality, the converse
already follows by testing compact fibers. -/
theorem normalSpace_iff_hasSeparableCompactParaconvexSelectionExtensions
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    NormalSpace Y ↔
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace B]
        (G : Y → Set B), LowerHemicontinuous G → (∀ x, (G x).Nonempty) →
        (∀ x, IsCompact (G x)) → (∀ x, IsParaconvex α (G x)) →
        ∀ (A : Set Y), IsClosed A → ∀ g : C(A, B), (∀ a : A, g a ∈ G a.val) →
          ∃ f : C(Y, B), (∀ x, f x ∈ G x) ∧ f.restrict A = g := by
  constructor
  · intro hN B _ _ _ _ G hG hne hcomp hpara A hA g hg
    exact (normalSpace_iff_hasSeparableCompactOrWholeParaconvexSelectionExtensions
      hα₀ hα₁).mp hN B G hG hne (fun x ↦ Or.inl (hcomp x)) hpara A hA g hg
  · intro h
    apply normalSpace_iff_hasSeparableCompactConvexSelections.mpr
    intro B _ _ _ _ G hG hne hconv hcomp
    obtain ⟨f, hf, _⟩ := h B G hG hne hcomp (fun x ↦ isParaconvex_of_convex (hconv x) hα₀)
      ∅ isClosed_empty (ContinuousMap.const _ 0) (fun a ↦ a.property.elim)
    exact ⟨f, hf⟩

end CompactParaconvex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [CompleteSpace E]
  {F : X → Set E} {α : ℝ}

/-- Michael, *Paraconvex Sets*, Theorem 2.1(a), pp. 373–375. -/
theorem exists_selection_of_paraconvex (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_paraconvexWith (𝒟 := univ) (hull := convexHull ℝ)
    (by intros; exact mem_univ _)
    (by intro S _ c r _ hsub; exact convexHull_min hsub (convex_ball c r))
    (fun _ hG _ hneG ↦ exists_selection_in_closedConvexHull hG hneG)
    hF (fun _ ↦ mem_univ _) hne hclosed hpara hα

/-- Closed-set prescription for a lower hemicontinuous family of closed
paraconvex fibers with an upper semicontinuous pointwise bound below one. -/
theorem exists_selection_extend_of_varyingParaconvex {a : X → ℝ}
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex (a x) (F x))
    (ha : UpperSemicontinuous a) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x < 1)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g :=
  exists_selection_extend_of_paraconvex_of_value_property (P := IsClosed)
    (fun _ ↦ isClosed_singleton)
    (fun G hG hneG hclosedG hparaG ↦ exists_selection_of_varyingParaconvexWith
      (𝒟 := univ) (hull := convexHull ℝ) (by intros; exact mem_univ _)
      (by intro S _ c r _ hsub; exact convexHull_min hsub (convex_ball c r))
      (fun _ hK _ hneK ↦ exists_selection_in_closedConvexHull hK hneK)
      hG (fun _ ↦ mem_univ _) hneG hclosedG hparaG ha ha0 ha1)
    hF hne hclosed hpara ha0 hA hg

/-- Local uniform bounds below one suffice for relative selection.
Each neighborhood can have its own bound. -/
theorem exists_selection_extend_of_locallyParaconvex
    (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hlocal : ∀ x, ∃ a < 1, ∀ᶠ y in 𝓝 x, IsParaconvex a (F y))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨q, hq⟩ := exists_continuous_paraconvexBound hlocal
  exact exists_selection_extend_of_varyingParaconvex hF hne hclosed (fun x ↦ (hq x).2)
    q.continuous.upperSemicontinuous (fun x ↦ (hq x).1.1.le) (fun x ↦ (hq x).1.2) hA hg

/-- Quantitative refinement of Michael's *Paraconvex Sets*, Theorem 2.1(b).
Any factor strictly greater than `1 / (1 - α)` works. The initial radius
is allowed to vary continuously. -/
theorem exists_selection_dist_lt_of_paraconvex (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {K : ℝ} (hK : (1 - α)⁻¹ < K)
    (g : C(X, E)) (r : C(X, ℝ)) (hg : ∀ x, Metric.infDist (g x) (F x) < r x) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) < K * r x := by
  have hKpos : 0 < K := (inv_pos.mpr (sub_pos.mpr hα1)).trans hK
  have hbound : α < 1 - K⁻¹ := by
    have hinv : K⁻¹ < 1 - α := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (sub_pos.mpr hα1)) hK
    linarith
  obtain ⟨q, hαq, hqK⟩ := exists_between hbound
  have hq : 0 < q := hα0.trans_lt hαq
  have hq1 : q < 1 := hqK.trans (sub_lt_self _ (inv_pos.mpr hKpos))
  have hqbound : (1 - q)⁻¹ < K := by
    have hle : K⁻¹ < 1 - q := by linarith
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hKpos) hle
  have hr (x : X) : 0 < r x := Metric.infDist_nonneg.trans_lt (hg x)
  obtain ⟨f, hf, hdist⟩ := exists_selection_dist_le_of_paraconvexWith (𝒟 := univ)
    (hull := convexHull ℝ) (by intros; exact mem_univ _)
    (by intro S _ c r _ hsub; exact convexHull_min hsub (convex_ball c r))
    (fun _ hG _ hneG ↦ exists_selection_in_closedConvexHull hG hneG)
    hF (fun _ ↦ mem_univ _) hne hclosed hpara hq hαq hq1 g r hr hg
  refine ⟨f, hf, fun x ↦ (hdist x).trans_lt ?_⟩
  rw [div_eq_mul_inv, mul_comm (r x)]
  exact mul_lt_mul_of_pos_right hqbound (hr x)

/-- Michael, *Paraconvex Sets*, Theorem 2.1(b), p. 374, with the numerical
bound in the source and a constant initial radius. -/
theorem exists_selection_dist_lt_of_paraconvex_const (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g : C(X, E)) {r : ℝ} (hg : ∀ x, Metric.infDist (g x) (F x) < r) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ x, dist (g x) (f x) < (1 + (1 - α)⁻¹) * r :=
  exists_selection_dist_lt_of_paraconvex hF hne hclosed hpara hα0 hα1
    (by linarith) g (ContinuousMap.const X r) hg

/-- A continuously varying factor strictly above the geometric estimate
controls the correction of an approximate selection, including where the
point-to-fiber distance vanishes. -/
theorem exists_selection_dist_le_mul_infDist_of_varyingParaconvex {a : X → ℝ}
    (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex (a x) (F x))
    (ha : UpperSemicontinuous a) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x < 1)
    (g : C(X, E)) (hd : Continuous (fun x ↦ Metric.infDist (g x) (F x)))
    {K : C(X, ℝ)} (hK : ∀ x, (1 - a x)⁻¹ < K x) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∧ dist (f x) (g x) ≤ K x * Metric.infDist (g x) (F x) := by
  have hKpos (x : X) : 0 < K x := (inv_pos.mpr (sub_pos.mpr (ha1 x))).trans (hK x)
  have hupper : Continuous (fun x ↦ 1 - (K x)⁻¹) :=
    continuous_const.sub (K.continuous.inv₀ fun x ↦ (hKpos x).ne')
  have haK (x : X) : a x < 1 - (K x)⁻¹ := by
    have hinv : (K x)⁻¹ < 1 - a x := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (sub_pos.mpr (ha1 x))) (hK x)
    linarith
  obtain ⟨q, hq⟩ := countablyParacompactNormal_iff_hasStrictRealInsertion.mp
    ⟨inferInstance, inferInstance⟩ a _ ha hupper.lowerSemicontinuous haK
  have hq1 (x : X) : q x < 1 := (hq x).2.trans (sub_lt_self _ (inv_pos.mpr (hKpos x)))
  let factor (x : X) := K x * (1 - q x)
  have hfactor (x : X) : 1 < factor x := by
    have hbound := (hq x).2
    have hinv : (K x)⁻¹ < 1 - q x := by linarith
    rwa [inv_eq_one_div, div_lt_iff₀ (hKpos x), mul_comm] at hinv
  have hfactorCont : Continuous factor := K.continuous.mul (continuous_const.sub q.continuous)
  let r : C(X, ℝ) := ⟨fun x ↦ factor x * Metric.infDist (g x) (F x), hfactorCont.mul hd⟩
  have hfactorPos (x : X) : 0 < factor x := zero_lt_one.trans (hfactor x)
  have hr (x : X) : 0 ≤ r x := mul_nonneg (hfactorPos x).le Metric.infDist_nonneg
  have hstrict (x : X) (hx : 0 < r x) : Metric.infDist (g x) (F x) < r x := by
    have hdx : 0 < Metric.infDist (g x) (F x) :=
      pos_of_mul_pos_right hx (hfactorPos x).le
    change _ < factor x * _
    exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right (hfactor x) hdx)
  have hzero (x : X) (hx : r x = 0) : g x ∈ F x :=
    (IsClosed.mem_iff_infDist_zero (hclosed x) (hne x)).mpr
      ((mul_eq_zero.mp hx).resolve_left (hfactorPos x).ne')
  obtain ⟨f, hf, hbound⟩ := exists_selection_dist_le_of_varyingParaconvexWith
    (𝒟 := univ) (hull := convexHull ℝ) (by intros; exact mem_univ _)
    (by intro S _ c s _ hsub; exact convexHull_min hsub (convex_ball c s))
    (fun _ hG _ hneG ↦ exists_selection_in_closedConvexHull hG hneG)
    hF (fun _ ↦ mem_univ _) hne hclosed hpara
    (fun x ↦ (ha0 x).trans_lt (hq x).1) (fun x ↦ (hq x).1) hq1 g r hr hstrict hzero
  refine ⟨f, fun x ↦ ⟨hf x, ?_⟩⟩
  rw [dist_comm]
  refine (hbound x).trans_eq ?_
  change K x * (1 - q x) * Metric.infDist (g x) (F x) / (1 - q x) = _
  rw [mul_right_comm, mul_div_cancel_right₀ _ (sub_pos.mpr (hq1 x)).ne']

/-- If the distance from the center to the fibers is continuous, a
continuous choice within a factor `K > (1 - α)⁻¹` exists. Wherever the
center is in the fiber, the choice is the center itself. -/
theorem exists_selection_dist_le_mul_infDist_of_paraconvex (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g : C(X, E)) (hd : Continuous (fun x ↦ Metric.infDist (g x) (F x)))
    {K : ℝ} (hK : (1 - α)⁻¹ < K) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x ∧ dist (f x) (g x) ≤ K * Metric.infDist (g x) (F x) :=
  exists_selection_dist_le_mul_infDist_of_varyingParaconvex hF hne hclosed hpara
    upperSemicontinuous_const (fun _ ↦ hα0) (fun _ ↦ hα1) g hd
    (K := ContinuousMap.const X K) (fun _ ↦ hK)

/-- The paraconvex selection theorem extends a prescribed continuous
selection on a closed subset. -/
theorem exists_selection_extend_of_paraconvex (hF : LowerHemicontinuous F)
    (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hpara : ∀ x, IsParaconvex α (F x)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ a : A, g a ∈ F a.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  let H := prescribeOn F A g
  have hH (x : X) : (H x).Nonempty ∧ IsClosed (H x) ∧ IsParaconvex α (H x) := by
    by_cases hx : x ∈ A
    · rw [show H x = {g ⟨x, hx⟩} from prescribeOn_of_mem hx]
      exact ⟨singleton_nonempty _, isClosed_singleton, isParaconvex_of_convex (convex_singleton _) hα0⟩
    · rw [show H x = F x from prescribeOn_of_notMem hx]
      exact ⟨hne x, hclosed x, hpara x⟩
  obtain ⟨f, hf⟩ := exists_selection_of_paraconvex
    (lowerHemicontinuous_prescribeOn hF hA g.continuous hg)
    (fun x ↦ (hH x).1) (fun x ↦ (hH x).2.1) (fun x ↦ (hH x).2.2) hα1
  refine ⟨f, fun x ↦ prescribeOn_subset hg x (hf x), ContinuousMap.ext fun a ↦ ?_⟩
  have ha := hf a.val
  rwa [prescribeOn_of_mem a.property, mem_singleton_iff] at ha

/-- Michael, *Paraconvex Sets*, Corollary 2.2, p. 375. Continuous maps into
a nonempty closed paraconvex subset extend from any closed subset of a
paracompact Hausdorff domain. -/
theorem exists_extension_to_closedParaconvex {S : Set E} (hne : S.Nonempty)
    (hS : IsClosed S) (hpara : IsParaconvex α S) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Set X} (hA : IsClosed A) (g : C(A, S)) :
    ∃ f : C(X, S), f.restrict A = g := by
  let gE : C(A, E) := ⟨fun a ↦ (g a).val, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨f, hf, hfg⟩ := exists_selection_extend_of_paraconvex LowerHemicontinuous.const
    (fun _ ↦ hne) (fun _ ↦ hS) (fun _ ↦ hpara) hα0 hα1 hA (g := gE) (fun a ↦ (g a).property)
  exact ⟨⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩,
    ContinuousMap.ext fun a ↦ Subtype.ext (DFunLike.congr_fun hfg a)⟩

end Normed

section SeparableTargets

variable {X : Type*} [TopologicalSpace X]

/-- Normal countably paracompact domains admit continuous selections for
lower hemicontinuous closed uniformly paraconvex fibers in separable Banach
targets. The closed hulls used in each approximation have the same separable
target, so countable refinements suffice. -/
theorem exists_selection_of_paraconvex_of_countablyParacompactSpace
    [NormalSpace X] [CountablyParacompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) {α : ℝ} (hpara : ∀ x, IsParaconvex α (F x)) (hα : α < 1) :
    ∃ f : C(X, E), ∀ x, f x ∈ F x :=
  exists_selection_of_paraconvexWith (𝒟 := univ) (hull := convexHull ℝ)
    (by intros; exact mem_univ _)
    (by intro S _ c r _ hsub; exact convexHull_min hsub (convex_ball c r))
    (fun G hG _ hneG ↦ exists_selection_of_countablyParacompactSpace hG.convexHull.closure
      (fun x ↦ (hneG x).convexHull.mono subset_closure)
      (fun x ↦ (convex_convexHull ℝ (G x)).closure) (fun _ ↦ isClosed_closure))
    hF (fun _ ↦ mem_univ _) hne hclosed hpara hα

/-- For separable Banach targets, normality and countable paracompactness
suffice for closed-set prescription under locally uniform bounds. -/
theorem exists_selection_extend_of_locallyParaconvex_of_countablyParacompactSpace
    [NormalSpace X] [CountablyParacompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x))
    (hlocal : ∀ x, ∃ a < 1, ∀ᶠ y in 𝓝 x, IsParaconvex a (F y))
    {A : Set X} (hA : IsClosed A) {g : C(A, E)} (hg : ∀ x : A, g x ∈ F x.val) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ f.restrict A = g := by
  obtain ⟨q, hq⟩ := exists_continuous_paraconvexBound hlocal
  apply exists_selection_extend_of_paraconvex_of_value_property (P := IsClosed)
    (fun _ ↦ isClosed_singleton) ?_ hF hne hclosed (fun x ↦ (hq x).2) (fun x ↦ (hq x).1.1.le) hA hg
  intro G hG hneG hclosedG hparaG
  exact exists_selection_of_varyingParaconvexWith (𝒟 := univ) (hull := convexHull ℝ)
    (by intros; exact mem_univ _)
    (by intro S _ c r _ hsub; exact convexHull_min hsub (convex_ball c r))
    (fun K hK _ hneK ↦ exists_selection_of_countablyParacompactSpace hK.convexHull.closure
      (fun x ↦ (hneK x).convexHull.mono subset_closure)
      (fun x ↦ (convex_convexHull ℝ (K x)).closure) (fun _ ↦ isClosed_closure))
    hG (fun _ ↦ mem_univ _) hneG hclosedG hparaG q.continuous.upperSemicontinuous
    (fun x ↦ (hq x).1.1.le) (fun x ↦ (hq x).1.2)

/-- For each fixed `0 ≤ α < 1`, closed `α`-paraconvex selection in separable
Banach targets characterizes normality and countable paracompactness.
Closed convex subsets of the real line suffice for the converse. -/
theorem countablyParacompactNormal_iff_hasParaconvexSelections {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    NormalSpace X ∧ CountablyParacompactSpace X ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
        (F : X → Set E), LowerHemicontinuous F → (∀ x, (F x).Nonempty) →
          (∀ x, IsClosed (F x)) → (∀ x, IsParaconvex α (F x)) →
            ∃ f : C(X, E), ∀ x, f x ∈ F x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hN, hP⟩ E _ _ _ _ F hF hne hclosed hpara
    exact exists_selection_of_paraconvex_of_countablyParacompactSpace hF hne hclosed hpara hα1
  · intro select
    apply countablyParacompactNormal_iff_hasClosedRealSelections.mpr
    intro F hF hne hclosed hconv
    exact select ℝ F hF hne hclosed (fun x ↦ isParaconvex_of_convex (hconv x) hα0)

end SeparableTargets

section Retraction

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A nonempty closed paraconvex subset of a Banach space is a retract of
every paracompact Hausdorff space in which it is embedded as a closed subset.
This gives the absolute retract consequence of Corollary 2.2 for metrizable
ambient spaces. -/
theorem exists_retraction_of_closedParaconvex {S : Set E} (hne : S.Nonempty)
    (hS : IsClosed S) {α : ℝ} (hpara : IsParaconvex α S) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {e : S → X} (he : IsClosedEmbedding e) :
    ∃ r : C(X, S), Function.LeftInverse r e := by
  let j : S ≃ₜ range e := he.isEmbedding.toHomeomorph
  obtain ⟨r, hr⟩ := exists_extension_to_closedParaconvex hne hS hpara hα0 hα1
    he.isClosed_range ⟨j.symm, j.symm.continuous⟩
  exact ⟨r, fun z ↦ (DFunLike.congr_fun hr (j z)).trans (j.symm_apply_apply z)⟩

end Retraction

/-- Corollary 2.2 of *Paraconvex Sets*, p. 375, makes every nonempty closed
paraconvex subset of a Banach space an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_closedParaconvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hne : S.Nonempty) (hS : IsClosed S)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hpara : IsParaconvex α S) :
    IsAbsoluteRetractForMetrizable S := by
  refine ⟨inferInstance, fun X _ _ e he ↦ ?_⟩
  let : MetricSpace X := metrizableSpaceMetric X
  exact exists_retraction_of_closedParaconvex hne hS hpara hα.1 hα.2 he

section Examples

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In the maximum norm on a product, the graph of a Lipschitz function is
`2 * L`-paraconvex. A point of the local convex hull can be moved vertically
onto the graph. The vertical error is controlled because the first
coordinates of all the points lie within the same ball. -/
theorem isParaconvex_graph_of_lipschitzWith {g : E → Y} {L : ℝ≥0}
    (hg : LipschitzWith L g) :
    IsParaconvex (2 * (L : ℝ)) (range fun x ↦ (x, g x)) := by
  intro c r _ y hy
  let B := range (fun x ↦ (x, g x)) ∩ Metric.ball c r
  have hyball : y ∈ Metric.ball c r :=
    convexHull_min (show B ⊆ Metric.ball c r from inter_subset_right) (convex_ball c r) hy
  have hdist {w : E × Y} (hw : w ∈ Metric.ball c r) :
      dist w.1 y.1 ≤ 2 * r := by
    have hle : dist w.1 y.1 ≤ dist w y := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hwc := Metric.mem_ball.mp hw
    have hyc := Metric.mem_ball.mp hyball
    exact hle.trans ((dist_triangle_right w y c).trans (by linarith))
  have hsub : B ⊆ Prod.snd ⁻¹' Metric.closedBall (g y.1) (2 * (L : ℝ) * r) := by
    rintro w ⟨⟨x, rfl⟩, hw⟩
    change dist (g x) (g y.1) ≤ 2 * (L : ℝ) * r
    refine (hg.dist_le_mul x y.1).trans ?_
    simpa only [mul_comm 2 (L : ℝ), mul_assoc] using
      mul_le_mul_of_nonneg_left (hdist hw) L.coe_nonneg
  have hconv :
      Convex ℝ (Prod.snd ⁻¹' Metric.closedBall (g y.1) (2 * (L : ℝ) * r)) :=
    (convex_closedBall _ _).linear_preimage (LinearMap.snd ℝ E Y)
  have hclose := convexHull_min hsub hconv hy
  refine (Metric.infDist_le_dist_of_mem (mem_range_self y.1)).trans ?_
  change dist (y.1, y.2) (y.1, g y.1) ≤ _
  rw [dist_prod_same_left]
  exact hclose

/-- A V with two slopes of magnitude one quarter is a closed, nonconvex,
one-half-paraconvex set in the maximum norm on the plane. This gives an
explicit instance of the V-shaped examples in Michael, *Paraconvex Sets*,
Example 1.1, p. 373. -/
theorem closed_paraconvex_not_convex_v :
    let S := range (fun t : ℝ ↦ (t, |t| / 4))
    IsClosed S ∧ IsParaconvex (1 / 2) S ∧ ¬ Convex ℝ S := by
  let g (t : ℝ) := |t| / 4
  let S := range (fun t : ℝ ↦ (t, g t))
  change IsClosed S ∧ IsParaconvex (1 / 2) S ∧ ¬ Convex ℝ S
  have hg : LipschitzWith (1 / 4) g := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    have hab : g a - g b = (|a| - |b|) / 4 := by dsimp [g]; ring
    rw [hab, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    convert div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub a b)
      (show (0 : ℝ) ≤ 4 by norm_num) using 1
    norm_num [div_eq_mul_inv, mul_comm]
  have heq : S = {p : ℝ × ℝ | p.2 = g p.1} := by
    ext p
    exact ⟨by rintro ⟨t, rfl⟩; rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩
  refine ⟨heq ▸ isClosed_eq continuous_snd (hg.continuous.comp continuous_fst), ?_, ?_⟩
  · convert isParaconvex_graph_of_lipschitzWith hg using 1
    norm_num
  · intro h
    have ha : (-1, (1 : ℝ) / 4) ∈ S := ⟨-1, by norm_num [g]⟩
    have hb : (1, (1 : ℝ) / 4) ∈ S := ⟨1, by norm_num [g]⟩
    have hc := h ha hb (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hmid : (0, (1 : ℝ) / 4) ∈ S := by
      convert hc using 1
      norm_num [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [heq] at hmid
    norm_num [g] at hmid

/-- Every subset of the real line is one-paraconvex. If the radius bound
failed, all points of the fiber inside the ball would lie strictly on one
side of the proposed point in their convex hull. -/
theorem isParaconvex_one_real (S : Set ℝ) : IsParaconvex 1 S := by
  intro c r h y hy
  rw [one_mul]
  by_contra! hyDist
  have hout (z : ℝ) (hz : z ∈ S ∩ Metric.ball c r) : r < |y - z| := by
    rw [← Real.dist_eq]
    exact hyDist.trans_le (Metric.infDist_le_dist_of_mem hz.1)
  have hball (z : ℝ) (hz : z ∈ S ∩ Metric.ball c r) :
      c - r < z ∧ z < c + r := by
    have hz' := Metric.mem_ball.mp hz.2
    rw [Real.dist_eq, abs_lt] at hz'
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hr : 0 < r := Metric.nonempty_ball.mp (h.mono inter_subset_right)
  rcases le_total c y with hcy | hyc
  · have hsub : S ∩ Metric.ball c r ⊆ Iio (y - r) := by
      intro z hz
      rcases lt_abs.mp (hout z hz) with h₁ | h₂
      · exact show z < y - r by linarith
      · exact (show False by linarith [(hball z hz).2]).elim
    have hy' : y < y - r := convexHull_min hsub (convex_Iio _) hy
    linarith
  · have hsub : S ∩ Metric.ball c r ⊆ Ioi (y + r) := by
      intro z hz
      rcases lt_abs.mp (hout z hz) with h₁ | h₂
      · exact (show False by linarith [(hball z hz).1]).elim
      · exact show y + r < z by linarith
    have hy' : y + r < y := convexHull_min hsub (convex_Ioi _) hy
    linarith

/-- The restriction `α < 1` in the paraconvex extension theorem is sharp.
The two endpoints have no continuous retraction from the real line, even
though the endpoint set is closed and one-paraconvex. -/
theorem closed_oneParaconvex_endpoints_no_retraction :
    let S : Set ℝ := {-1, 1}
    IsClosed S ∧ IsParaconvex 1 S ∧
      ¬ ∃ r : C(ℝ, S), Function.LeftInverse r (Subtype.val : S → ℝ) := by
  let S : Set ℝ := {-1, 1}
  have ha : (-1 : ℝ) ∈ S := by simp [S]
  have hb : (1 : ℝ) ∈ S := by simp [S]
  have hS : IsClosed S := isClosed_singleton.union isClosed_singleton
  refine ⟨hS, isParaconvex_one_real S, ?_⟩
  rintro ⟨r, hr⟩
  let f (x : ℝ) := (r x).val
  have hf : Continuous f := continuous_subtype_val.comp r.continuous
  have hfa : f (-1) = -1 := congrArg Subtype.val (hr ⟨-1, ha⟩)
  have hfb : f 1 = 1 := congrArg Subtype.val (hr ⟨1, hb⟩)
  have hz : (0 : ℝ) ∈ Icc (f (-1)) (f 1) := by rw [hfa, hfb]; norm_num
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) hf.continuousOn hz
  have hmem : f x ∈ S := (r x).property
  rw [hx] at hmem
  norm_num [S] at hmem

end Examples

end UWCommons.MichaelSelections
