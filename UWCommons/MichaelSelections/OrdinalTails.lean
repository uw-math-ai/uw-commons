module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Topology.Cardinal.ProductWeightCellularity

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.Compact
import PaperLib.Topology.Metrizable.ProductWeight

/-!
# Ordinal tails in Michael's extension theorem

Ernest Michael, *Some extension theorems for continuous functions*, Pacific J.
Math. **3** (1953), 789–806, Lemma 5.2, pp. 798–799,
<https://doi.org/10.2140/pjm.1953.3.789>.

Let $Q = [0,\xi]$ be the ordinal interval with its order topology and
$Q_a = (a,\xi]$. Let $Y$ be a subspace of a product of $\kappa$ real lines,
where $\max(\aleph_0,\kappa) < \operatorname{cf}(\xi)$. Then:

* For $a < \xi$, every continuous $f : Q_a \to Y$ is equal to $f(\xi)$
  on $Q_b$ for some $a < b < \xi$.
* Every neighborhood of $\{\xi\} \times Y$ in $Q \times Y$ contains
  $Q_a \times Y$ for some $a < \xi$.

Both arguments use cofinality of the ordinal. These are the tail bounds
used in Proposition 5.3. We first prove them for an arbitrary linear
order with a top point.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology

namespace UWCommons.MichaelSelections

universe u v w

section OrderTop

variable {Q : Type u} [LinearOrder Q] [OrderTop Q]

private theorem exists_tail_bound {I : Type v} (a : Iio (⊤ : Q))
    (b : I → Iio (⊤ : Q))
    (hI : lift.{u} #I < lift.{v} (Order.cof (Iio (⊤ : Q)))) :
    ∃ c : Iio (⊤ : Q), a ≤ c ∧ ∀ i, b i < c := by
  have hn : ¬ IsCofinal (range b) := fun h ↦
    hI.not_ge ((lift_le.mpr (Order.cof_le h)).trans mk_range_le_lift)
  obtain ⟨c, hc⟩ := not_isCofinal_iff.mp hn
  exact ⟨max a c, le_max_left _ _, fun i ↦ (hc _ (mem_range_self i)).trans_le (le_max_right _ _)⟩

private theorem exists_lt_bound_of_cof (hQ : ℵ₀ < Order.cof (Iio (⊤ : Q)))
    (a : Iio (⊤ : Q)) : ∃ b : Iio (⊤ : Q), a < b := by
  have hI : lift.{u} #Unit < lift.{0} (Order.cof (Iio (⊤ : Q))) := by
    simpa using one_lt_aleph0.trans hQ
  obtain ⟨b, _, hb⟩ := exists_tail_bound a (fun _ : Unit ↦ a) hI
  exact ⟨b, hb ()⟩

variable [TopologicalSpace Q] [OrderTopology Q]

private theorem exists_tail_subset_nhds {U : Set Q} (hU : U ∈ 𝓝 (⊤ : Q))
    (hQ : Nonempty (Iio (⊤ : Q))) :
    ∃ a : Iio (⊤ : Q), Ioi (a : Q) ⊆ U := by
  let ⟨a⟩ := hQ
  let : Nontrivial Q := ⟨⟨a, ⊤, ne_of_lt a.property⟩⟩
  obtain ⟨b, hb, hbs⟩ := nhds_top_basis.mem_iff.mp hU
  exact ⟨⟨b, hb⟩, hbs⟩

private theorem exists_tail_eq_real (hQ : ℵ₀ < Order.cof (Iio (⊤ : Q)))
    (a : Iio (⊤ : Q)) {f : Q → ℝ} (hf : ContinuousAt f ⊤) :
    ∃ b : Iio (⊤ : Q), a ≤ b ∧ ∀ q : Q, (b : Q) < q → f q = f ⊤ := by
  have hsmall (n : ℕ) :
      ∃ b : Iio (⊤ : Q), ∀ q : Q, (b : Q) < q →
        dist (f q) (f ⊤) < (1 : ℝ) / (n + 1) := by
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨b, hb⟩ := exists_tail_subset_nhds
      (hf.preimage_mem_nhds (Metric.ball_mem_nhds (f ⊤) hpos)) ⟨a⟩
    exact ⟨b, fun q hq ↦ hb hq⟩
  choose b hb using hsmall
  have hN : lift.{u} #ℕ < lift.{0} (Order.cof (Iio (⊤ : Q))) := by simpa using hQ
  obtain ⟨c, hac, hc⟩ := exists_tail_bound a b hN
  refine ⟨c, hac, fun q hq ↦ dist_eq_zero.mp ?_⟩
  apply le_antisymm _ dist_nonneg
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact (not_lt_of_ge hn.le) (hb n q (lt_trans (hc n) hq))

/-- Michael's Lemma 5.2(a) with a cofinality hypothesis. Any map into a
subspace of a small real power that is continuous on a top interval
is constant on a smaller interval. -/
theorem exists_tail_eq_of_continuousOn_of_embedding_realPower {I : Type v}
    {Y : Type w} [TopologicalSpace Y] {e : Y → I → ℝ} (he : IsEmbedding e)
    (hQ : ℵ₀ < Order.cof (Iio (⊤ : Q)))
    (hI : lift.{u} #I < lift.{v} (Order.cof (Iio (⊤ : Q))))
    (a : Iio (⊤ : Q)) {f : Q → Y} (hf : ContinuousOn f (Ioi (a : Q))) :
    ∃ b : Iio (⊤ : Q), a < b ∧ ∀ q : Q, (b : Q) < q → f q = f ⊤ := by
  have hft : ContinuousAt f ⊤ := hf.continuousAt (Ioi_mem_nhds a.property)
  have hcoord (i : I) : ContinuousAt (fun q ↦ e (f q) i) ⊤ :=
    (continuous_apply i).continuousAt.comp (he.continuous.continuousAt.comp hft)
  choose c _ hc using fun i ↦ exists_tail_eq_real hQ a (hcoord i)
  obtain ⟨d, had⟩ := exists_lt_bound_of_cof hQ a
  obtain ⟨b, hdb, hb⟩ := exists_tail_bound d c hI
  refine ⟨b, had.trans_le hdb, fun q hq ↦ he.injective (funext fun i ↦ ?_)⟩
  exact hc i q (lt_trans (show (c i : Q) < (b : Q) from hb i) hq)

private theorem exists_open_rectangle_at_top {Y : Type v} [TopologicalSpace Y]
    (a₀ : Iio (⊤ : Q)) {U : Set (Q × Y)} {y : Y} (hU : U ∈ 𝓝 (⊤, y)) :
    ∃ a : Iio (⊤ : Q), ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ Ioi (a : Q) ×ˢ V ⊆ U := by
  rw [nhds_prod_eq] at hU
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp hU
  obtain ⟨a, ha⟩ := exists_tail_subset_nhds hs ⟨a₀⟩
  obtain ⟨V, hVt, hVo, hyV⟩ := mem_nhds_iff.mp ht
  exact ⟨a, V, hVo, hyV, (prod_mono ha hVt).trans hst⟩

/-- A neighborhood of the top slice contains a uniform top tail when the
weight of the other factor is strictly below the cofinality of the order
below its top. -/
theorem exists_tail_prod_subset_of_topologicalWeight {Y : Type v} [TopologicalSpace Y]
    (a₀ : Iio (⊤ : Q))
    (hY : lift.{u} (topologicalWeight Y) < lift.{v} (Order.cof (Iio (⊤ : Q))))
    {U : Set (Q × Y)} (hU : ∀ y : Y, U ∈ 𝓝 (⊤, y)) :
    ∃ a : Iio (⊤ : Q), Ioi (a : Q) ×ˢ (univ : Set Y) ⊆ U := by
  classical
  choose a V hVo hyV hVU using fun y ↦ exists_open_rectangle_at_top a₀ (hU y)
  obtain ⟨B, hB, hcardB⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  let D := {W ∈ B | ∃ y, W ⊆ V y}
  have hD (W : D) : ∃ y, W.val ⊆ V y := W.property.2
  choose y hy using hD
  have hcardD : lift.{u} #D < lift.{v} (Order.cof (Iio (⊤ : Q))) := by
    apply lt_of_le_of_lt (lift_le.mpr (mk_le_mk_of_subset (show D ⊆ B from fun _ h ↦ h.1)))
    rwa [hcardB]
  obtain ⟨b, _, hb⟩ := exists_tail_bound a₀ (a ∘ y) hcardD
  refine ⟨b, fun p hp ↦ ?_⟩
  obtain ⟨W, hWB, hpW, hWV⟩ := hB.exists_subset_of_mem_open (hyV p.2) (hVo p.2)
  let W' : D := ⟨W, hWB, ⟨p.2, hWV⟩⟩
  exact hVU (y W') ⟨lt_trans (show (a (y W') : Q) < (b : Q) from hb W') hp.1, hy W' hpW⟩

/-- Michael's Lemma 5.2(b) for a subspace of a small real power. -/
theorem exists_tail_prod_subset_of_embedding_realPower {I Y : Type v} [TopologicalSpace Y]
    {e : Y → I → ℝ} (he : IsEmbedding e) (a₀ : Iio (⊤ : Q))
    (hQ : ℵ₀ < Order.cof (Iio (⊤ : Q)))
    (hI : lift.{u} #I < lift.{v} (Order.cof (Iio (⊤ : Q))))
    {U : Set (Q × Y)} (hU : ∀ y : Y, U ∈ 𝓝 (⊤, y)) :
    ∃ a : Iio (⊤ : Q), Ioi (a : Q) ×ˢ (univ : Set Y) ⊆ U := by
  refine exists_tail_prod_subset_of_topologicalWeight a₀ ?_ hU
  have hw := (topologicalWeight_le_of_isEmbedding he).trans
    (topologicalWeight_pi_real_le_max_aleph0 I)
  refine (lift_le.mpr hw).trans_lt ?_
  rw [lift_max, max_lt_iff, lift_aleph0]
  exact ⟨by simpa only [lift_aleph0] using Cardinal.lift_lt.{u, v}.mpr hQ, hI⟩

/-- The top point is Gδ exactly when the order strictly below it has a
countable cofinal subset. -/
theorem isGDelta_singleton_top_iff_cof_le_aleph0 :
    IsGδ ({⊤} : Set Q) ↔ Order.cof (Iio (⊤ : Q)) ≤ ℵ₀ := by
  constructor
  · intro hG
    by_contra! hc
    have hne : Nonempty (Iio (⊤ : Q)) := Order.cof_ne_zero_iff.1 (aleph0_pos.trans hc).ne'
    obtain ⟨U, hUo, hU⟩ := hG.eq_iInter_nat
    have htop (n : ℕ) : (⊤ : Q) ∈ U n := mem_iInter.mp (hU ▸ mem_singleton ⊤) n
    choose b hb using fun n ↦ exists_tail_subset_nhds ((hUo n).mem_nhds (htop n)) hne
    obtain ⟨a⟩ := hne
    have hN : lift.{u} #ℕ < lift.{0} (Order.cof (Iio (⊤ : Q))) := by simpa using hc
    obtain ⟨c, _, hbc⟩ := exists_tail_bound a b hN
    have hct : (c : Q) ∈ ⋂ n, U n :=
      mem_iInter.mpr fun n ↦ hb n (hbc n)
    exact (ne_of_lt c.property) (mem_singleton_iff.mp (hU.symm ▸ hct))
  · intro hc
    obtain ⟨C, hC, hcard⟩ := Order.exists_cof_eq (Iio (⊤ : Q))
    have : Countable C := Cardinal.mk_le_aleph0_iff.1 (hcard.trans_le hc)
    have heq : ({⊤} : Set Q) = ⋂ c : C, Ioi (c.val : Q) := by
      ext q
      refine ⟨?_, ?_⟩
      · rintro (rfl : q = ⊤)
        exact mem_iInter.mpr fun c ↦ c.val.property
      · intro hq
        by_contra hne
        have hqtop : q ≠ ⊤ := fun h ↦ hne (mem_singleton_iff.mpr h)
        obtain ⟨c, hcC, hqc⟩ := hC ⟨q, lt_of_le_of_ne le_top hqtop⟩
        exact (not_lt_of_ge hqc) (mem_iInter.mp hq ⟨c, hcC⟩)
    rw [heq]
    exact .iInter_of_isOpen fun c ↦ isOpen_Ioi

end OrderTop

private def initialIntervalBelowTop (ξ : Ordinal.{u}) :
    Iio (⊤ : Iic ξ) ≃o Iio ξ :=
  { toFun := fun q ↦ ⟨q.val.val, q.property⟩
    invFun := fun q ↦ ⟨⟨q.val, le_of_lt (mem_Iio.mp q.property)⟩, q.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

private theorem cof_below_top_Iic (ξ : Ordinal.{u}) :
    Order.cof (Iio (⊤ : Iic ξ)) = Cardinal.lift.{u + 1} ξ.cof := by
  rw [(initialIntervalBelowTop ξ).cof_congr, Ordinal.cof_Iio, ← Ordinal.lift_cof]

private theorem aleph0_lt_cof_below_top_Iic {ξ : Ordinal.{u}} (hξ : ℵ₀ < ξ.cof) :
    ℵ₀ < Order.cof (Iio (⊤ : Iic ξ)) := by
  rw [cof_below_top_Iic]
  simpa only [lift_aleph0] using Cardinal.lift_lt.{u, u + 1}.2 hξ

private theorem lift_mk_lt_cof_below_top_Iic {I : Type v} {ξ : Ordinal.{u}}
    (hI : Cardinal.lift.{u} #I < Cardinal.lift.{v} ξ.cof) :
    Cardinal.lift.{u + 1} #I < Cardinal.lift.{v} (Order.cof (Iio (⊤ : Iic ξ))) := by
  rw [cof_below_top_Iic]
  simpa only [lift_lift] using Cardinal.lift_lt.{max u v, u + 1}.2 hI

/-- The two assertions of Lemma 5.2 on the closed ordinal interval with
endpoint `ξ`, in terms of the cofinality bound used in their proofs. -/
theorem ordinal_tail_stabilization_and_neighborhood {ξ : Ordinal.{u}}
    {I Y : Type v} [TopologicalSpace Y] {e : Y → I → ℝ} (he : IsEmbedding e)
    (hξ : ℵ₀ < ξ.cof) (hI : Cardinal.lift.{u} #I < Cardinal.lift.{v} ξ.cof) :
    (∀ (a : Iio (⊤ : Iic ξ)) (f : C(Ioi (a : Iic ξ), Y)),
      ∃ b : Iio (⊤ : Iic ξ), a < b ∧
        ∀ q : Ioi (a : Iic ξ), (b : Iic ξ) < q.val → f q = f ⟨⊤, a.property⟩) ∧
    (∀ {U : Set (Iic ξ × Y)}, (∀ y : Y, U ∈ 𝓝 (⊤, y)) →
      ∃ a : Iio (⊤ : Iic ξ), Ioi (a : Iic ξ) ×ˢ (univ : Set Y) ⊆ U) := by
  have hc : ℵ₀ < Order.cof (Iio (⊤ : Iic ξ)) := aleph0_lt_cof_below_top_Iic hξ
  have hi := lift_mk_lt_cof_below_top_Iic hI
  constructor
  · intro a f
    let z : Y := f ⟨⊤, a.property⟩
    let g : Iic ξ → Y := Function.extend Subtype.val f (fun _ ↦ z)
    have hg : g ∘ Subtype.val = f := Function.extend_comp Subtype.val_injective _ _
    have hgc : ContinuousOn g (Ioi (a : Iic ξ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (g ∘ Subtype.val)
      rw [hg]
      exact f.continuous
    obtain ⟨b, hab, hb⟩ := exists_tail_eq_of_continuousOn_of_embedding_realPower he hc hi a hgc
    exact ⟨b, hab, fun q hq ↦ (congrFun hg q).symm.trans
      ((hb q.val hq).trans (congrFun hg ⟨⊤, a.property⟩))⟩
  · intro U hU
    have hξ₀ : 0 < ξ := Ordinal.cof_pos.mp (aleph0_pos.trans hξ)
    exact exists_tail_prod_subset_of_embedding_realPower he ⟨⟨0, le_of_lt hξ₀⟩, hξ₀⟩ hc hi hU

/-- The endpoint of a closed ordinal interval is Gδ exactly when the
endpoint ordinal has countable cofinality. -/
theorem isGDelta_singleton_top_Iic_iff_cof_le_aleph0 (ξ : Ordinal.{u}) :
    IsGδ ({⊤} : Set (Iic ξ)) ↔ ξ.cof ≤ ℵ₀ := by
  rw [isGDelta_singleton_top_iff_cof_le_aleph0, cof_below_top_Iic]
  exact Cardinal.lift_le_aleph0

/-- The terminal point at the first uncountable ordinal in the closed
ordinal interval is not a Gδ. -/
theorem not_isGDelta_singleton_top_Iic_omegaOne :
    ¬ IsGδ ({⊤} : Set (Iic (Ordinal.omega 1 : Ordinal.{u}))) := by
  rw [isGDelta_singleton_top_Iic_iff_cof_le_aleph0, cof_omega_one]
  exact not_le.mpr (aleph0_lt_aleph_one)

/-- Adding a terminal copy of the natural numbers changes cofinality
even when the ordinal remains uncountable. -/
theorem isGDelta_singleton_top_Iic_omegaOne_add_omega :
    IsGδ ({⊤} : Set (Iic (Ordinal.omega 1 + Ordinal.omega 0 : Ordinal.{u}))) := by
  rw [isGDelta_singleton_top_Iic_iff_cof_le_aleph0, Ordinal.cof_add _ (Ordinal.omega_pos 0).ne']
  rw [Ordinal.omega_zero, Ordinal.cof_omega0]

end UWCommons.MichaelSelections
