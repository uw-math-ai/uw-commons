module

public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.UnitInterval
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Topology.Metrizable.Bing

/-!
# Jointly continuous parametrizations of closed convex fibers

Ernest Michael, *Continuous Selections. I*, Annals of Mathematics **63** (1956),
361–382, §3 and Example 1.3*, <https://doi.org/10.2307/1969615>.

The separable Banach selection result in §3 asserts that on a normal,
countably paracompact space, every lower semicontinuous correspondence into a
separable real Banach space with nonempty closed convex fibers has a
continuous selection. Conversely, the selection property for all such
correspondences implies normality and countable paracompactness.
The prescribed-singleton construction in Example 1.3* gives the relative
selection theorem on a closed subset.

As an application, if the complements of open hitting sets are `Gδ`, a
separable Banach-valued correspondence has a jointly continuous family of
selections indexed by Baire space whose values exhaust each fiber. This
condition is necessary as well. A code is a sequence of indices into a
countable dense family of selections. At each step a radial projection
bounds the displacement by a geometric error. For every point in a fiber,
there is a code for which the successive selected points already satisfy
the displacement bounds, and their limit is the specified point.

For a metrizable domain and any real Banach target, a lower hemicontinuous
correspondence with nonempty closed convex values has a countable fiberwise
dense sequence of continuous selections if and only if each fiber is
separable. Equivalently, it admits a jointly continuous family of selections
indexed by Baire space that exhausts each fiber. On every closed subset,
any prescribed dense sequence extends with the same indices and remains
dense in all fibers. This application of §3 and Example 1.3* uses discrete
layers of the base topology to impose countably many local requirements.
-/

public section

open Filter Set Topology

namespace UWCommons.MichaelSelections

section Normed

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Advance from `c` toward `z` by at most `r`, using the pinned radial
projection about the origin translated to `c`. -/
private noncomputable def boundedStep (r : ℝ) (c z : E) : E :=
  c + TauCeti.projClosedBall (0 : E) r (z - c)

private theorem continuous_boundedStep {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : E × E ↦ boundedStep r p.1 p.2) :=
  continuous_fst.add ((TauCeti.continuous_projClosedBall 0 hr).comp
    (continuous_snd.sub continuous_fst))

private theorem boundedStep_eq_of_dist_le {r : ℝ} {c z : E} (h : dist z c ≤ r) :
    boundedStep r c z = z := by
  have hz : ‖(z - c) - 0‖ ≤ r := by simpa only [sub_zero, ← dist_eq_norm] using h
  rw [boundedStep, TauCeti.projClosedBall_of_norm_sub_le hz, add_comm, sub_add_cancel]

private theorem dist_boundedStep_le {r : ℝ} (hr : 0 ≤ r) (c z : E) :
    dist c (boundedStep r c z) ≤ r := by
  rw [dist_comm, dist_eq_norm, boundedStep, add_sub_cancel_left]
  simpa only [sub_zero] using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hr (z - c)

private theorem boundedStep_mem {S : Set E} (hS : Convex ℝ S) {r : ℝ} (hr : 0 ≤ r)
    {c z : E} (hc : c ∈ S) (hz : z ∈ S) : boundedStep r c z ∈ S := by
  by_cases hd : dist z c ≤ r
  · rwa [boundedStep_eq_of_dist_le hd]
  · have hn : r < ‖(z - c) - 0‖ := by simpa only [sub_zero, ← dist_eq_norm] using lt_of_not_ge hd
    rw [boundedStep, TauCeti.projClosedBall_of_lt_norm_sub hn, sub_zero, zero_add]
    let t := r / ‖z - c‖
    have hn' : r < ‖z - c‖ := by simpa only [sub_zero] using hn
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr (norm_nonneg _), (div_le_one (hr.trans_lt hn')).mpr hn'.le⟩
    apply hS.segment_subset hc hz
    rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module', add_comm]

/-- Choices from discrete spaces at successive geometric accuracies determine
points in the fibers by a uniformly convergent sequence of bounded steps. -/
private theorem exists_parametrization_of_discrete_choices
    {F : X → Set E} (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {ι : ℕ → Type*} [∀ n, TopologicalSpace (ι n)] [∀ n, DiscreteTopology (ι n)]
    {s : (n : ℕ) → ι n → C(X, E)} (hs : ∀ n i x, s n i x ∈ F x)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (happrox : ∀ x y, y ∈ F x → ∀ n, ∃ i, dist y (s n i x) < q ^ n / 2) :
    ∃ f : C(X × ((n : ℕ) → ι n), E), ∀ x, range (fun p ↦ f (x, p)) = F x := by
  let value (n : ℕ) (p : X × ((j : ℕ) → ι j)) := s n (p.2 n) p.1
  have hv (n : ℕ) : Continuous (value n) := by
    have heval : Continuous (fun x : X × ι n ↦ s n x.2 x.1) :=
      continuous_prod_of_discrete_right.mpr fun i ↦ (s n i).continuous
    exact heval.comp (continuous_fst.prodMk ((continuous_apply n).comp continuous_snd))
  let u : ℕ → (X × ((j : ℕ) → ι j)) → E := fun n ↦
    Nat.rec (value 0) (fun j a p ↦ boundedStep (q ^ j) (a p) (value (j + 1) p)) n
  have hu (n : ℕ) : Continuous (u n) := by
    induction n with
    | zero => exact hv 0
    | succ n ih => exact (continuous_boundedStep (pow_nonneg hq.le n)).comp (ih.prodMk (hv (n + 1)))
  have hmem (n : ℕ) (p : X × ((j : ℕ) → ι j)) : u n p ∈ F p.1 := by
    induction n with
    | zero => exact hs 0 (p.2 0) p.1
    | succ n ih =>
      exact boundedStep_mem (hconv p.1) (pow_nonneg hq.le n) ih (hs (n + 1) (p.2 (n + 1)) p.1)
  have hdist (p : X × ((j : ℕ) → ι j)) (n : ℕ) : dist (u n p) (u (n + 1) p) ≤ 1 * q ^ n := by
    rw [one_mul]
    exact dist_boundedStep_le (pow_nonneg hq.le n) _ _
  choose f hf hlim using fun p ↦ cauchySeq_tendsto_of_isComplete
    (hcomplete p.1) (fun n ↦ hmem n p) (cauchySeq_of_le_geometric q 1 hq1 (hdist p))
  have htail (p : X × ((j : ℕ) → ι j)) (n : ℕ) : dist (u n p) (f p) ≤ 1 * q ^ n / (1 - q) :=
    dist_le_of_le_geometric_of_tendsto q 1 hq1 (hdist p) (hlim p) n
  have hqpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hunif : TendstoUniformly u f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    have hbound : Tendsto (fun n : ℕ ↦ 1 * q ^ n / (1 - q)) atTop (𝓝 0) := by
      simpa only [one_mul, zero_div] using hqpow.div_const (1 - q)
    filter_upwards [(tendsto_order.mp hbound).2 ε hε] with n hn p
    rw [dist_comm]
    exact (htail p n).trans_lt hn
  refine ⟨⟨f, hunif.continuous (.of_forall hu)⟩, fun x ↦ subset_antisymm ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hf (x, p)
  · intro y hy
    choose p hp using happrox x y hy
    have heq (n : ℕ) : u n (x, p) = s n (p n) x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change boundedStep (q ^ n) (u n (x, p)) (s (n + 1) (p (n + 1)) x) = s (n + 1) (p (n + 1)) x
        rw [ih]
        apply boundedStep_eq_of_dist_le
        have hnext : dist (s (n + 1) (p (n + 1)) x) y < q ^ n / 2 := by
          calc
            dist (s (n + 1) (p (n + 1)) x) y = dist y (s (n + 1) (p (n + 1)) x) := dist_comm _ _
            _ < q ^ (n + 1) / 2 := hp (n + 1)
            _ ≤ q ^ n / 2 := by
              rw [pow_succ]
              exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hq.le n) hq1.le)
                (by norm_num)
        linarith [dist_triangle (s (n + 1) (p (n + 1)) x) y (s n (p n) x), hp n]
    have hpy : Tendsto (fun n ↦ u n (x, p)) atTop (𝓝 y) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hsmall : Tendsto (fun n : ℕ ↦ q ^ n / 2) atTop (𝓝 0) := by
        simpa only [zero_div] using hqpow.div_const 2
      filter_upwards [(tendsto_order.mp hsmall).2 ε hε] with n hn
      rw [heq n, dist_comm]
      exact (hp n).trans hn
    exact ⟨p, tendsto_nhds_unique (hlim (x, p)) hpy⟩

/-- A countable fiberwise dense family of continuous selections of complete
convex sets in a normed space gives a jointly continuous parametrization of
the entire fibers by `ℕ → ℕ` with the product topology. -/
theorem exists_baireParametrization_of_seq_dense_selections
    {F : X → Set E} (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {s : ℕ → C(X, E)} (hs : ∀ n x, s n x ∈ F x)
    (hsdense : ∀ x, closure (range fun n ↦ s n x) = F x) :
    ∃ f : C(X × (ℕ → ℕ), E), ∀ x, range (fun p ↦ f (x, p)) = F x := by
  refine exists_parametrization_of_discrete_choices hcomplete hconv (ι := fun _ ↦ ℕ)
    (s := fun _ ↦ s) (fun _ ↦ hs) (q := 1 / 2) (by norm_num) (by norm_num) ?_
  intro x y hy n
  have hy' : y ∈ closure (range fun i ↦ s i x) := (hsdense x).symm ▸ hy
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hy' ((1 / 2 : ℝ) ^ n / 2) (by positivity)
  exact ⟨i, hi⟩

end Normed

section MetrizableDomains

open TopologicalSpace

/-- Apply PaperLib's strong-development theorem to metric balls. The
development generalizes `TopologicalSpace.isStrongDevelopment_real`. -/
private theorem exists_sigmaDiscrete_basis (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
      ∀ n, IsDiscreteCollection (B n) := by
  let : MetricSpace X := metrizableSpaceMetric X
  let U (n : ℕ) : Set (Set X) := range fun x : X ↦ Metric.ball x (1 / ((n : ℝ) + 1))
  have hU : IsStrongDevelopment U := by
    refine ⟨fun n ↦ ⟨?_, ?_⟩, fun x W hxW ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact Metric.isOpen_ball
    · exact eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr
        ⟨Metric.ball x _, mem_range_self x, Metric.mem_ball_self (by positivity)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hxW
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
      refine ⟨Metric.ball x (1 / ((n : ℝ) + 1)), Metric.ball_mem_nhds x (by positivity), n,
        fun w hw ↦ hball ?_⟩
      rcases mem_sUnion.mp hw with ⟨_, ⟨⟨y, rfl⟩, z, hzx, hzy⟩, hwy⟩
      rw [Metric.mem_ball] at hzx hzy hwy ⊢
      linarith [dist_triangle w z x, dist_triangle w y z, dist_comm y z]
  obtain ⟨_, hbasis, B, rfl, hB⟩ :=
    exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment hU
  exact ⟨B, hbasis, hB⟩

variable {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Impose one open convex target constraint on each member of a locally
finite disjoint closed family. The separate selections define a continuous
prescription on the closed union, so Michael's extension applies. -/
private theorem exists_selection_mem_closure_on_disjoint_family
    {ι : Type*} {K : ι → Set X} (hKc : ∀ i, IsClosed (K i)) (hKlf : LocallyFinite K)
    (hKd : Pairwise (fun i j ↦ Disjoint (K i) (K j)))
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {D : ι → Set E} (hDo : ∀ i, IsOpen (D i)) (hDconv : ∀ i, Convex ℝ (D i))
    (hmeet : ∀ i x, x ∈ K i → (F x ∩ D i).Nonempty) :
    ∃ f : C(X, E), (∀ x, f x ∈ F x) ∧ ∀ i x, x ∈ K i → f x ∈ closure (D i) := by
  classical
  choose s hs hD using fun i ↦ exists_selection_mem_closure_on_closed_of_isComplete
    hF hne (fun x ↦ (hclosed x).isComplete) hconv (hKc i)
    ((hDo i).preimage continuous_snd) (fun _ ↦ hDconv i) (hmeet i)
  let A := ⋃ i, K i
  let g (x : X) : E := if h : x ∈ A then s (mem_iUnion.mp h).choose x else 0
  have hg (i : ι) (x : X) (hx : x ∈ K i) : g x = s i x := by
    have hxA : x ∈ A := mem_iUnion_of_mem i hx
    simp only [g, dite_eq_left hxA]
    have he : (mem_iUnion.mp hxA).choose = i := by
      by_contra hne'
      exact disjoint_left.mp (hKd hne') (mem_iUnion.mp hxA).choose_spec hx
    rw [he]
  have hgcont : ContinuousOn g A :=
    hKlf.continuousOn_iUnion hKc (fun i ↦ (s i).continuous.continuousOn.congr (hg i))
  obtain ⟨f, hf, hfg⟩ := exists_continuous_selection_extend hF hne hclosed hconv
    (hKlf.isClosed_iUnion hKc) (g := ⟨fun a ↦ g a, hgcont.domRestrict⟩) (fun a ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp a.property
      change g a ∈ F a
      rw [hg i a hi]
      exact hs i a)
  refine ⟨f, hf, fun i x hx ↦ ?_⟩
  have he : f x = g x := DFunLike.congr_fun hfg ⟨x, mem_iUnion_of_mem i hx⟩
  rw [he, hg i x hx]
  exact hD i x hx

/-- Separable fibers of a lower hemicontinuous closed convex correspondence
over a metrizable space admit a countable fiberwise dense sequence of
continuous selections, in an arbitrary real Banach target. -/
theorem exists_seq_dense_selections_of_metrizableSpace_of_isSeparable
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hsep : ∀ x, IsSeparable (F x)) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  classical
  obtain ⟨B, hB, hBdiscrete⟩ := exists_sigmaDiscrete_basis X
  let ι (n : ℕ) := {U : Set X // U ∈ B n ∧ U.Nonempty}
  have hBo (n : ℕ) (i : ι n) : IsOpen i.val := hB.isOpen (mem_iUnion_of_mem n i.property.1)
  have hBlf (n : ℕ) : LocallyFinite (fun i : ι n ↦ i.val) := by
    intro x
    obtain ⟨U, hU, hsub⟩ := hBdiscrete n x
    refine ⟨U, hU, Set.Subsingleton.finite fun i hi j hj ↦ Subtype.ext ?_⟩
    exact hsub ⟨i.property.1, by simpa only [Set.mem_ofPred_eq, inter_comm] using hi⟩
      ⟨j.property.1, by simpa only [Set.mem_ofPred_eq, inter_comm] using hj⟩
  have hBdisj (n : ℕ) : Pairwise (fun i j : ι n ↦ Disjoint i.val j.val) :=
    fun i j hij ↦ (hBdiscrete n).pairwiseDisjoint i.property.1 j.property.1
      (fun he ↦ hij (Subtype.ext he))
  have hpieces (n : ℕ) (i : ι n) :
      ∃ K : ℕ → Set X, (∀ k, IsClosed (K k)) ∧ (⋃ k, K k) = i.val := by
    obtain ⟨V, hVo, hV⟩ := (hBo n i).isClosed_compl.isGδ.eq_iInter_nat
    exact ⟨fun k ↦ (V k)ᶜ, fun k ↦ (hVo k).isClosed_compl,
      by rw [← compl_iInter, ← hV, compl_compl]⟩
  choose K hKc hKcover using hpieces
  have hKsub (n : ℕ) (i : ι n) (k : ℕ) : K n i k ⊆ i.val :=
    fun _ hx ↦ hKcover n i ▸ mem_iUnion_of_mem k hx
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  choose V hVo hVcover hVlf hVball using fun m ↦ precise_refinement
    (fun z : E ↦ Metric.ball z (r m)) (fun _ ↦ Metric.isOpen_ball)
    (iUnion_eq_univ_iff.mpr fun y ↦ ⟨y, Metric.mem_ball_self (hr m)⟩)
  let eligible (m n : ℕ) (i : ι n) := {z : E | ∀ x ∈ i.val, (F x ∩ V m z).Nonempty}
  have hcount (m n : ℕ) (i : ι n) : (eligible m n i).Countable := by
    obtain ⟨x, hx⟩ := i.property.2
    exact (countable_hit_of_isSeparable (hVlf m) (hVo m) (hsep x)).mono fun _ hz ↦ hz x hx
  choose label hlabel using fun m n (i : ι n) ↦
    (((hcount m n i).image some).insert (none : Option E)).exists_eq_range
      (insert_nonempty _ _)
  let D (m n k : ℕ) (i : ι n) := (label m n i k).elim univ (fun z ↦ Metric.ball z (r m))
  have hD (m n k : ℕ) (i : ι n) :
      IsOpen (D m n k i) ∧ Convex ℝ (D m n k i) ∧ ∀ x ∈ i.val, (F x ∩ D m n k i).Nonempty := by
    have hmem : label m n i k ∈ insert none (some '' eligible m n i) :=
      (hlabel m n i).symm ▸ mem_range_self k
    cases he : label m n i k with
    | none => simpa only [D, he, Option.elim_none, inter_univ] using
        ⟨isOpen_univ, convex_univ, fun x _ ↦ hne x⟩
    | some z =>
      have hz : z ∈ eligible m n i := by simpa [he] using hmem
      exact ⟨by simp [D, he, Metric.isOpen_ball], by simp [D, he, convex_ball],
        fun x hx ↦ by simpa only [D, he, Option.elim_some] using
          (hz x hx).mono (inter_subset_inter_right _ (hVball m z))⟩
  choose g hg hgD using fun m n k l ↦ exists_selection_mem_closure_on_disjoint_family
    (fun i ↦ hKc n i l) ((hBlf n).subset fun i ↦ hKsub n i l)
    (fun i j hij ↦ (hBdisj n hij).mono (hKsub n i l) (hKsub n j l)) hF hne hclosed hconv
    (fun i ↦ (hD m n k i).1) (fun i ↦ (hD m n k i).2.1)
    (fun i x hx ↦ (hD m n k i).2.2 x (hKsub n i l hx))
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  let f (j : ℕ) := g (p j).1 (p j).2.1 (p j).2.2.1 (p j).2.2.2
  refine ⟨f, fun _ ↦ hg _ _ _ _, fun x ↦ ?_⟩
  apply Subset.antisymm (closure_minimal (range_subset_iff.mpr fun _ ↦ hg _ _ _ _ _) (hclosed x))
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  obtain ⟨z, hz⟩ := iUnion_eq_univ_iff.mp (hVcover m) y
  let H := {x | (F x ∩ V m z).Nonempty}
  have hH : IsOpen H := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF _ (hVo m z)
  obtain ⟨W, hW, hxW, hWH⟩ := hB.exists_subset_of_mem_open (show x ∈ H from ⟨y, hy, hz⟩) hH
  obtain ⟨n, hn⟩ := mem_iUnion.mp hW
  let i : ι n := ⟨W, hn, ⟨x, hxW⟩⟩
  have hzi : z ∈ eligible m n i := fun a ha ↦ hWH (show a ∈ W from ha)
  have hzlabel : some z ∈ range (label m n i) := hlabel m n i ▸
    mem_insert_of_mem _ (mem_image_of_mem _ hzi)
  obtain ⟨k, hk⟩ := hzlabel
  have hxi : x ∈ i.val := hxW
  obtain ⟨l, hl⟩ := mem_iUnion.mp ((hKcover n i).symm ▸ hxi)
  obtain ⟨j, hj⟩ := hp (m, n, k, l)
  have hmem : f j x ∈ Metric.closedBall z (r m) := by
    apply closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    simpa only [f, hj, D, hk, Option.elim_some] using hgD m n k l i x hl
  refine ⟨f j x, mem_range_self j, ?_⟩
  have hyz := Metric.mem_ball.mp (hVball m z hz)
  have hfz := Metric.mem_closedBall.mp hmem
  exact (dist_triangle y z (f j x)).trans_lt (by rw [dist_comm z]; dsimp [r] at hyz hfz; linarith)

end MetrizableDomains

section DenseParameters

variable {X E P : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace P]

private theorem selectionGraph_eq_range_of_parametrization {F : X → Set E}
    (f : C(X × P, E)) (hf : ∀ x, range (fun p ↦ f (x, p)) = F x) :
    selectionGraph F = range (fun p : X × P ↦ (p.1, f p)) := by
  ext ⟨x, y⟩
  constructor
  · intro hy
    obtain ⟨p, hp⟩ := (hf x).symm ▸ (show y ∈ F x from hy)
    exact ⟨(x, p), Prod.ext rfl hp⟩
  · rintro ⟨⟨z, p⟩, hp⟩
    rw [← hp]
    change f (z, p) ∈ F z
    exact (hf z) ▸ mem_range_self p

/-- Jointly continuous parametrization by any fixed parameter space gives
lower hemicontinuity, since projection to the base is open. -/
theorem lowerHemicontinuous_of_parametrization {F : X → Set E}
    (f : C(X × P, E)) (hf : ∀ x, range (fun p ↦ f (x, p)) = F x) : LowerHemicontinuous F := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro V hV
  have hHit : {x | (F x ∩ V).Nonempty} = Prod.fst '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hVy⟩
      obtain ⟨p, rfl⟩ := (hf x).symm ▸ hy
      exact ⟨(x, p), hVy, rfl⟩
    · rintro ⟨⟨z, p⟩, hp, rfl⟩
      exact ⟨f (z, p), (hf z) ▸ mem_range_self p, hp⟩
  rw [hHit]
  exact isOpenMap_fst _ (hV.preimage f.continuous)

/-- Evaluating a jointly continuous parametrization at a countable dense set
of parameters gives a family of selections dense in each closed fiber. -/
theorem exists_seq_dense_selections_of_parametrization
    [Nonempty P] [TopologicalSpace.SeparableSpace P]
    {F : X → Set E} (hclosed : ∀ x, IsClosed (F x))
    (f : C(X × P, E)) (hf : ∀ x, range (fun p ↦ f (x, p)) = F x) :
    ∃ s : ℕ → C(X, E), (∀ n x, s n x ∈ F x) ∧
      ∀ x, closure (range fun n ↦ s n x) = F x := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq P
  let s (n : ℕ) : C(X, E) := ⟨fun x ↦ f (x, d n), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hs (n : ℕ) (x : X) : s n x ∈ F x := (hf x) ▸ mem_range_self (d n)
  refine ⟨s, hs, fun x ↦ subset_antisymm (closure_minimal (range_subset_iff.mpr fun n ↦ hs n x)
    (hclosed x)) ?_⟩
  intro y hy
  obtain ⟨p, rfl⟩ := (hf x).symm ▸ hy
  have hc : Continuous (fun p : P ↦ f (x, p)) := f.continuous.comp (continuous_const.prodMk continuous_id)
  have hp := image_closure_subset_closure_image hc (mem_image_of_mem (fun p ↦ f (x, p)) (hd p))
  change f (x, p) ∈ closure (range fun n ↦ f (x, d n))
  rwa [← range_comp' (fun p : P ↦ f (x, p)) d] at hp

end DenseParameters

section MetrizableParametrizations

open TopologicalSpace

variable {X E : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fiberwise separability is both necessary and sufficient for dense
sequences of continuous selections over a metrizable base. -/
theorem exists_seq_dense_selections_iff_isSeparable_of_metrizableSpace
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x) ↔ ∀ x, IsSeparable (F x) := by
  refine ⟨?_, exists_seq_dense_selections_of_metrizableSpace_of_isSeparable hF hne hclosed hconv⟩
  rintro ⟨f, _, hf⟩ x
  rw [← hf x]
  exact (countable_range (fun n ↦ f n x)).isSeparable.closure

/-- A prescribed dense sequence of selections on a closed subset extends
to a dense sequence, with agreement at every index. -/
theorem exists_seq_dense_selections_extend_of_metrizableSpace_of_isSeparable
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) (hsep : ∀ x, IsSeparable (F x))
    {A : Set X} (hA : IsClosed A) {g : ℕ → C(A, E)}
    (hg : ∀ a : A, closure (range fun n ↦ g n a) = F a) :
    ∃ f : ℕ → C(X, E), (∀ n x, f n x ∈ F x) ∧ (∀ n, (f n).restrict A = g n) ∧
      ∀ x, closure (range fun n ↦ f n x) = F x := by
  obtain ⟨s, hs, hsdense⟩ :=
    exists_seq_dense_selections_of_metrizableSpace_of_isSeparable hF hne hclosed hconv hsep
  exact exists_seq_dense_selections_extend_of_isGDelta hclosed hconv hs hsdense hA hA.isGδ hg
    (fun n ↦ exists_continuous_selection_extend hF hne hclosed hconv hA
      (fun a ↦ hg a ▸ subset_closure (mem_range_self n)))

/-- Over a metrizable domain, a lower hemicontinuous closed convex
correspondence has a jointly continuous exhaustive parametrization by
Baire space exactly when every fiber is separable. -/
theorem exists_baireParametrization_iff_isSeparable_of_metrizableSpace
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : C(X × (ℕ → ℕ), E), ∀ x, range (fun p ↦ f (x, p)) = F x) ↔
      ∀ x, IsSeparable (F x) := by
  rw [← exists_seq_dense_selections_iff_isSeparable_of_metrizableSpace hF hne hclosed hconv]
  refine ⟨fun ⟨f, hf⟩ ↦ exists_seq_dense_selections_of_parametrization hclosed f hf, ?_⟩
  rintro ⟨s, hs, hsdense⟩
  exact exists_baireParametrization_of_seq_dense_selections (fun x ↦ (hclosed x).isComplete)
    hconv hs hsdense

/-- A continuous surjection onto a metrizable space with separable convex
fibers is open exactly when a jointly continuous Baire-space family of
sections exhausts all preimages. -/
theorem isOpenMap_iff_exists_baire_family_of_sections_of_isSeparable
    {p : E → X} (hp : Continuous p) (hps : Function.Surjective p)
    (hconv : ∀ x, Convex ℝ (p ⁻¹' ({x} : Set X)))
    (hsep : ∀ x, IsSeparable (p ⁻¹' ({x} : Set X))) :
    IsOpenMap p ↔ ∃ s : C(X × (ℕ → ℕ), E), (∀ x t, p (s (x, t)) = x) ∧
      ∀ y, ∃ t, s (p y, t) = y := by
  let F (x : X) := p ⁻¹' ({x} : Set X)
  have hclosed (x : X) : IsClosed (F x) := isClosed_singleton.preimage hp
  constructor
  · intro hpo
    have hne (x : X) : (F x).Nonempty := by
      obtain ⟨y, hy⟩ := hps x
      exact ⟨y, hy⟩
    obtain ⟨s, hs⟩ := (exists_baireParametrization_iff_isSeparable_of_metrizableSpace
      (isOpenMap_iff_lowerHemicontinuous.mp hpo) hne hclosed hconv).mpr hsep
    refine ⟨s, fun x t ↦ ?_, fun y ↦ ?_⟩
    · change s (x, t) ∈ p ⁻¹' ({x} : Set X)
      exact hs x ▸ mem_range_self t
    · have hy : y ∈ p ⁻¹' ({p y} : Set X) := rfl
      rw [← hs (p y)] at hy
      exact hy
  · rintro ⟨s, hs, hsurj⟩
    have hF (x : X) : range (fun t ↦ s (x, t)) = F x := by
      refine subset_antisymm (range_subset_iff.mpr (hs x)) ?_
      intro y (hy : p y = x)
      exact hy ▸ hsurj y
    exact isOpenMap_iff_lowerHemicontinuous.mpr (lowerHemicontinuous_of_parametrization s hF)

end MetrizableParametrizations

section Banach

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormalSpace X] [CountablyParacompactSpace X] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- On a normal countably paracompact space, a separable Banach-valued lower
hemicontinuous correspondence with nonempty closed convex values admits a
jointly continuous parametrization by Baire space exactly when every open
hitting set is a countable union of closed sets. -/
theorem exists_baireParametrization_iff_hit_compl_isGDelta
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : C(X × (ℕ → ℕ), E), ∀ x, range (fun p ↦ f (x, p)) = F x) ↔
      ∀ U : Set E, IsOpen U → IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X) := by
  rw [← exists_seq_dense_selections_iff_hit_compl_isGDelta hF hne hclosed hconv]
  constructor
  · rintro ⟨f, hf⟩
    exact exists_seq_dense_selections_of_parametrization hclosed f hf
  · rintro ⟨s, hs, hsdense⟩
    exact exists_baireParametrization_of_seq_dense_selections (fun x ↦ (hclosed x).isComplete)
      hconv hs hsdense

/-- A prescribed jointly continuous parametrization over a closed `Gδ`
subset extends to an exhaustive parametrization of the original fibers.
The closed-set selection theorem on the product first gives an extension
with values in the fibers. A separate choice of the first code coordinate
makes the new family exhaustive over each point of the complement. -/
theorem exists_baireParametrization_extend
    [NormalSpace (X × (ℕ → ℕ))] [CountablyParacompactSpace (X × (ℕ → ℕ))]
    {F : X → Set E} (hF : LowerHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hHit : ∀ U : Set E, IsOpen U → IsGδ ({x | (F x ∩ U).Nonempty}ᶜ : Set X))
    {A : Set X} (hA : IsClosed A) (hAg : IsGδ A) {g : C(A × (ℕ → ℕ), E)}
    (hg : ∀ a : A, range (fun p ↦ g (a, p)) = F a) :
    ∃ f : C(X × (ℕ → ℕ), E), (∀ x, range (fun p ↦ f (x, p)) = F x) ∧
      ∀ (a : A) p, f (a.val, p) = g (a, p) := by
  obtain ⟨f₀, hf₀⟩ := (exists_baireParametrization_iff_hit_compl_isGDelta hF hne hclosed hconv).mpr hHit
  let B : Set (X × (ℕ → ℕ)) := Prod.fst ⁻¹' A
  let toA : C(B, A × (ℕ → ℕ)) :=
    ⟨fun p ↦ (⟨p.val.1, p.property⟩, p.val.2),
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  have hpartial (p : B) : g.comp toA p ∈ F p.val.1 := (hg (toA p).1) ▸ mem_range_self (toA p).2
  obtain ⟨e, he, heB⟩ := exists_selection_extend_of_countablyParacompactSpace
    (hF.comp continuous_fst) (fun p ↦ hne p.1) (fun p ↦ hconv p.1) (fun p ↦ hclosed p.1)
    (A := B) (hA.preimage continuous_fst) hpartial
  obtain ⟨w, hwA, hw, hw₁⟩ := exists_seq_separators_of_isClosed_isGDelta hA hAg
  let weight (p : X × (ℕ → ℕ)) := w (p.2 0) p.1
  have hwc : Continuous weight := by
    have h : Continuous (fun p : X × ℕ ↦ w p.2 p.1) :=
      continuous_prod_of_discrete_right.mpr fun i ↦ (w i).continuous
    exact h.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  let tail (p : X × (ℕ → ℕ)) : ℕ → ℕ := fun j ↦ p.2 (j + 1)
  have htail : Continuous tail := continuous_pi fun j ↦ (continuous_apply (j + 1)).comp continuous_snd
  let f₁ : C(X × (ℕ → ℕ), E) :=
    ⟨fun p ↦ f₀ (p.1, tail p), f₀.continuous.comp (continuous_fst.prodMk htail)⟩
  let f : C(X × (ℕ → ℕ), E) :=
    ⟨fun p ↦ (1 - weight p) • e p + weight p • f₁ p,
      ((continuous_const.sub hwc).smul e.continuous).add (hwc.smul f₁.continuous)⟩
  have hfA (a : A) (p : ℕ → ℕ) : f (a.val, p) = g (a, p) := by
    have hea : e (a.val, p) = g (a, p) := DFunLike.congr_fun heB ⟨(a.val, p), a.property⟩
    change (1 - w (p 0) a.val) • e (a.val, p) + w (p 0) a.val • f₁ (a.val, p) = g (a, p)
    simpa only [hwA (p 0) a.property, Pi.zero_apply, sub_zero, one_smul, zero_smul, add_zero] using hea
  refine ⟨f, fun x ↦ subset_antisymm ?_ ?_, hfA⟩
  · rintro _ ⟨p, rfl⟩
    have hf₁ : f₁ (x, p) ∈ F x := (hf₀ x) ▸ mem_range_self (tail (x, p))
    exact hconv x (he (x, p)) hf₁ (sub_nonneg.mpr (hw (p 0) x).2) (hw (p 0) x).1 (sub_add_cancel _ _)
  · intro y hy
    by_cases hx : x ∈ A
    · let a : A := ⟨x, hx⟩
      obtain ⟨p, hp⟩ := (hg a).symm ▸ hy
      exact ⟨p, (hfA a p).trans hp⟩
    · obtain ⟨m, hm⟩ := hw₁ x hx
      obtain ⟨p, hp⟩ := (hf₀ x).symm ▸ hy
      let code : ℕ → ℕ
        | 0 => m
        | n + 1 => p n
      refine ⟨code, ?_⟩
      change (1 - w m x) • e (x, code) + w m x • f₀ (x, p) = y
      simpa only [hm, sub_self, zero_smul, one_smul, zero_add] using hp

end Banach

section CompactGraph

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact graph covered by continuous selections of complete convex
fibers has a jointly continuous parametrization by a countable product of
finite discrete spaces. At each scale compactness leaves only finitely many
choices of approximating selection, even in a nonseparable target. -/
theorem exists_compactParametrization_of_isCompact_graph
    {F : X → Set E} (hG : IsCompact (selectionGraph F))
    (hcomplete : ∀ x, IsComplete (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hselect : ∀ x y, y ∈ F x → ∃ f : C(X, E), (∀ z, f z ∈ F z) ∧ f x = y) :
    ∃ k : ℕ → ℕ, ∃ f : C(X × ((n : ℕ) → Fin (k n)), E),
      ∀ x, range (fun p ↦ f (x, p)) = F x := by
  let S := {s : C(X, E) // ∀ x, s x ∈ F x}
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n / 2
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let U (n : ℕ) (s : S) : Set (X × E) := {p | dist p.2 (s.val p.1) < r n}
  have hUo (n : ℕ) (s : S) : IsOpen (U n s) :=
    isOpen_lt (continuous_snd.dist (s.val.continuous.comp continuous_fst)) continuous_const
  have hcover (n : ℕ) : selectionGraph F ⊆ ⋃ s : S, U n s := by
    intro p hp
    obtain ⟨f, hf, hfp⟩ := hselect p.1 p.2 hp
    refine mem_iUnion.mpr ⟨⟨f, hf⟩, ?_⟩
    change dist p.2 (f p.1) < r n
    simpa only [hfp, dist_self] using hr n
  choose K hK using fun n ↦ hG.elim_finite_subcover (U n) (hUo n) (hcover n)
  classical
  let e (n : ℕ) : ↥(K n) ≃ Fin (K n).card := (K n).equivFin
  let s (n : ℕ) (i : Fin (K n).card) : C(X, E) := ((e n).symm i).val.val
  refine ⟨fun n ↦ (K n).card, exists_parametrization_of_discrete_choices hcomplete hconv
    (s := s) (fun n i ↦ ((e n).symm i).val.property) (q := 1 / 2) (by norm_num) (by norm_num) ?_⟩
  intro x y hy n
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hK n (show (x, y) ∈ selectionGraph F from hy))
  refine ⟨e n ⟨i, hi⟩, ?_⟩
  change dist y (i.val x) < r n at hp
  simpa only [s, Equiv.symm_apply_apply] using hp

/-- For nonempty closed convex Banach-valued fibers over a compact Hausdorff
domain, a joint parametrization by a product of finite discrete spaces
exists exactly when the graph is compact and the correspondence is lower
hemicontinuous. -/
theorem exists_compactParametrization_iff_isCompact_graph_and_lowerHemicontinuous
    [CompactSpace X] [T2Space X] [CompleteSpace E]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty) (hclosed : ∀ x, IsClosed (F x))
    (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ k : ℕ → ℕ, ∃ f : C(X × ((n : ℕ) → Fin (k n)), E),
      ∀ x, range (fun p ↦ f (x, p)) = F x) ↔
    IsCompact (selectionGraph F) ∧ LowerHemicontinuous F := by
  constructor
  · rintro ⟨k, f, hf⟩
    exact ⟨(selectionGraph_eq_range_of_parametrization f hf).symm ▸
      isCompact_range (continuous_fst.prodMk f.continuous), lowerHemicontinuous_of_parametrization f hf⟩
  · rintro ⟨hG, hF⟩
    exact exists_compactParametrization_of_isCompact_graph hG (fun x ↦ (hclosed x).isComplete)
      hconv ((lowerHemicontinuous_iff_exists_selection_at_value hne hclosed hconv).mp hF)

/-- One can use the fixed Hilbert cube `[0, 1]^ℕ` to parametrize exactly
the fibers of every lower hemicontinuous correspondence with compact graph
and nonempty closed convex Banach-valued fibers over a compact Hausdorff
domain. Embed the finite-choice parameters as a closed subset of the cube
and extend the joint parametrization using Example 1.3*. -/
theorem exists_hilbertCubeParametrization_iff_isCompact_graph_and_lowerHemicontinuous
    [CompactSpace X] [T2Space X] [CompleteSpace E]
    {F : X → Set E} (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x)) :
    (∃ f : C(X × (ℕ → unitInterval), E), ∀ x, range (fun p ↦ f (x, p)) = F x) ↔
      IsCompact (selectionGraph F) ∧ LowerHemicontinuous F := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨(selectionGraph_eq_range_of_parametrization f hf).symm ▸
      isCompact_range (continuous_fst.prodMk f.continuous), lowerHemicontinuous_of_parametrization f hf⟩
  · rintro ⟨hG, hF⟩
    have hclosed (x : X) : IsClosed (F x) :=
      hG.isClosed.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨k, g, hg⟩ :=
      (exists_compactParametrization_iff_isCompact_graph_and_lowerHemicontinuous hne hclosed hconv).mpr
        ⟨hG, hF⟩
    let coord (n : ℕ) (i : Fin (k n)) : unitInterval :=
      ⟨(i.val : ℝ) / (k n + 1), div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le.trans (Nat.le_succ _))⟩
    let j (p : (n : ℕ) → Fin (k n)) (n : ℕ) := coord n (p n)
    have hj : Function.Injective j := by
      intro p q hpq
      funext n
      apply Fin.ext
      have hval := congrArg Subtype.val (congrFun hpq n)
      change ((p n).val : ℝ) / (k n + 1) = ((q n).val : ℝ) / (k n + 1) at hval
      exact_mod_cast (div_left_inj₀ (show (k n : ℝ) + 1 ≠ 0 by positivity)).mp hval
    let J (p : X × ((n : ℕ) → Fin (k n))) : X × (ℕ → unitInterval) := (p.1, j p.2)
    have hJc : Continuous J := continuous_fst.prodMk
      ((continuous_pi fun n ↦ (continuous_of_discreteTopology (f := coord n)).comp
        (continuous_apply n)).comp continuous_snd)
    have hJ : IsClosedEmbedding J := hJc.isClosedEmbedding fun p q h ↦
      Prod.ext (congrArg (fun z : X × (ℕ → unitInterval) ↦ z.1) h) (hj (congrArg Prod.snd h))
    let e := hJ.isEmbedding.toHomeomorph
    let gA : C(range J, E) := ⟨fun a ↦ g (e.symm a), g.continuous.comp e.symm.continuous⟩
    have hgA (a : range J) : gA a ∈ F a.val.1 := by
      obtain ⟨p, rfl⟩ := e.surjective a
      change g (e.symm (e p)) ∈ F p.1
      rw [e.symm_apply_apply]
      exact (hg p.1) ▸ mem_range_self p.2
    obtain ⟨f, hf, hfA⟩ := exists_continuous_selection_extend_frechet (hF.comp continuous_fst)
      (fun p ↦ hne p.1) (fun p ↦ hclosed p.1) (fun p ↦ hconv p.1) hJ.isClosed_range hgA
    refine ⟨f, fun x ↦ subset_antisymm ?_ ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact hf (x, p)
    · intro y hy
      obtain ⟨p, hp⟩ := (hg x).symm ▸ hy
      have hfg : f (x, j p) = g (x, p) := by
        have h := DFunLike.congr_fun hfA (e (x, p))
        change f (x, j p) = g (e.symm (e (x, p))) at h
        rwa [e.symm_apply_apply] at h
      exact ⟨j p, hfg.trans hp⟩

/-- A continuous surjection from a compact subset of a real Banach space
onto a Hausdorff space, with convex fibers, is open exactly when it admits
a jointly continuous Hilbert-cube family of sections that covers its source. -/
theorem isOpenMap_iff_exists_hilbertCube_family_of_sections [T2Space X] [CompleteSpace E]
    {D : Set E} (hD : IsCompact D) {p : D → X} (hp : Continuous p)
    (hps : Function.Surjective p) (hconv : ∀ x, Convex ℝ (Subtype.val '' p ⁻¹' ({x} : Set X))) :
    IsOpenMap p ↔ ∃ s : C(X × (ℕ → unitInterval), D), (∀ x t, p (s (x, t)) = x) ∧
      ∀ d, ∃ t, s (p d, t) = d := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have : CompactSpace X := hps.compactSpace hp
  constructor
  · intro hpo
    let F (x : X) := Subtype.val '' p ⁻¹' ({x} : Set X)
    have hF : LowerHemicontinuous F :=
      lowerHemicontinuous_image_of_continuous continuous_subtype_val
        (isOpenMap_iff_lowerHemicontinuous.mp hpo)
    have hne (x : X) : (F x).Nonempty := by
      obtain ⟨d, hd⟩ := hps x
      exact ⟨d.val, ⟨d, hd, rfl⟩⟩
    have hG : IsCompact (selectionGraph F) := by
      have hgraph : selectionGraph F = range (fun d : D ↦ (p d, d.val)) := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact ⟨d, Prod.ext hd rfl⟩
        · rintro ⟨d, hd⟩
          exact ⟨d, congrArg Prod.fst hd, congrArg Prod.snd hd⟩
      rw [hgraph]
      exact isCompact_range (hp.prodMk continuous_subtype_val)
    obtain ⟨f, hf⟩ :=
      (exists_hilbertCubeParametrization_iff_isCompact_graph_and_lowerHemicontinuous hne hconv).mpr
        ⟨hG, hF⟩
    have hfD (u : X × (ℕ → unitInterval)) : f u ∈ D := by
      obtain ⟨d, _, hd⟩ := (hf u.1) ▸ (mem_range_self u.2 : f u ∈ range fun t ↦ f (u.1, t))
      exact hd ▸ d.property
    let s : C(X × (ℕ → unitInterval), D) := ⟨fun u ↦ ⟨f u, hfD u⟩, f.continuous.subtype_mk _⟩
    refine ⟨s, ?_, ?_⟩
    · intro x t
      obtain ⟨d, hpd, hd⟩ := (hf x) ▸ mem_range_self t
      have hsd : s (x, t) = d := Subtype.ext hd.symm
      rw [hsd]
      exact hpd
    · intro d
      have hd : d.val ∈ F (p d) := ⟨d, rfl, rfl⟩
      obtain ⟨t, ht⟩ := (hf (p d)).symm ▸ hd
      exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨s, hs, hsurj⟩
    refine (isOpenMap_iff_exists_section_at_each_point hD.isClosed hp hps hconv).mpr fun d ↦ ?_
    obtain ⟨t, ht⟩ := hsurj d
    exact ⟨⟨fun x ↦ s (x, t), s.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun x ↦ hs x t, ht⟩

end CompactGraph

end UWCommons.MichaelSelections
