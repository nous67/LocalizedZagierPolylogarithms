import PairWeakTransport

/-!
# Finite partitions with positive mass and null frontier

For a compactly supported probability measure, cover its support by
closures of small balls whose boundaries have measure zero. Take an
irredundant finite subcover and choose one of the covering sets by the
vector of memberships. Each retained ball has a private point. A whole
neighborhood of this point meets the support only in that cell, ensuring
positive mass even for measures without a positive lower density bound.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve TileScales FreePairs PairCondition CellTransport
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

section Partition
open Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]

private theorem cover (K : Set X) (hk : IsCompact K) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ (s : Finset X) (A : X → Set X), (∀ a, IsClosed (A a)) ∧
      (∀ a, ν (frontier (A a)) = 0) ∧
      (∀ a, ∀ x ∈ A a, ∀ y ∈ A a, dist x y ≤ ρ) ∧
      (K ⊆ ⋃ a ∈ s, A a) ∧
      ∀ a ∈ s, ∃ x ∈ K, x ∉ ⋃ b ∈ s.erase a, A b := by
  choose r hr hn using fun x : X =>
    exists_null_frontier_thickening ν {x} (show 0 < ρ/2 by positivity)
  let A := fun x => closure (ball x (r x))
  have hc : K ⊆ ⋃ x, ball x (r x) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,mem_ball_self (hr x).1⟩
  obtain ⟨u,hu⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  let family := u.powerset.filter fun s => K ⊆ ⋃ a ∈ s, A a
  have hne : family.Nonempty := by
    refine ⟨u,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩⟩
    intro z hz
    obtain ⟨a,ha,hza⟩ := Set.mem_iUnion₂.mp (hu hz)
    exact Set.mem_iUnion₂.mpr ⟨a,ha,subset_closure hza⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image family Finset.card hne
  obtain ⟨hsub,hcover⟩ := mem_filter.mp hs
  refine ⟨s,A,fun _ => isClosed_closure,?_,?_,hcover,?_⟩
  · intro a
    apply measure_mono_null frontier_closure_subset
    simpa only [thickening_singleton] using hn a
  · intro a x hx y hy
    have h₁ := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    have h₂ := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    exact (dist_triangle_right x y a).trans (by linarith [(hr a).2])
  · intro a ha
    apply Set.not_subset.mp
    intro hc'
    have hg : s.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)), hc'⟩
    exact (card_erase_lt_of_mem ha).not_ge (hmin _ hg)

omit [OpensMeasurableSpace X] [IsProbabilityMeasure ν] in
private theorem frontier_code {B : Type*} [Finite B] (A : B → Set X)
    (hA : ∀ a, IsClosed (A a)) (hn : ∀ a, ν (frontier (A a)) = 0)
    (d : (B → Prop) → B) (b : B) :
    ν (frontier {x | d (fun i => x ∈ A i) = b}) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro x hx
  by_contra hh
  have he : ∀ᶠ y in 𝓝 x, ∀ i, (y ∈ A i) = (x ∈ A i) := by
    rw [eventually_all]
    intro i
    have hn' : x ∉ frontier (A i) := fun h => hh (Set.mem_iUnion.mpr ⟨i,h⟩)
    by_cases h : x ∈ A i
    · have hi : x ∈ interior (A i) := by
        by_contra h'
        exact hn' ⟨subset_closure h,h'⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      exact propext (iff_of_true hy h)
    · filter_upwards [(hA i).isOpen_compl.mem_nhds h] with y hy
      exact propext (iff_of_false hy h)
  obtain ⟨y,hy,heq⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually he).exists
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he] with z hz
  exact (congrArg d ((funext hz).trans (funext heq).symm)).trans hy

variable [SecondCountableTopology X]

theorem partition (hk : IsCompact ν.support) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ (s : Finset X) (c : X → ↥s), (∀ j, MeasurableSet {z | c z = j}) ∧
      (∀ j, 0 < ν.real {z | c z = j}) ∧
      (∀ j, ν (frontier {z | c z = j}) = 0) ∧
      ∀ x ∈ ν.support, ∀ y ∈ ν.support, c x = c y → dist x y ≤ ρ := by
  obtain ⟨s,A,hA,hn,hd,hc,hw⟩ := cover ν _ hk hp
  obtain ⟨x,hx⟩ := Measure.nonempty_support_iff.mpr (IsProbabilityMeasure.ne_zero ν)
  obtain ⟨u,hu,_⟩ := Set.mem_iUnion₂.mp (hc hx)
  let d : (↥s → Prop) → ↥s := fun f => if h : ∃ i, f i then h.choose else ⟨u,hu⟩
  let v : X → (↥s → Prop) := fun x i => x ∈ A i.val
  let c : X → ↥s := d ∘ v
  have inside (z) (hz : z ∈ ν.support) : z ∈ A (c z).val := by
    have h : ∃ i, v z i := by
      obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hc hz)
      exact ⟨⟨i,hi⟩,he⟩
    change v z (d (v z))
    rw [show d (v z) = h.choose by exact dif_pos h]
    exact h.choose_spec
  refine ⟨s,c,?_,?_,?_,?_⟩
  · intro j
    have hv : Measurable v := measurable_pi_iff.mpr fun i =>
      measurableSet_setOf.mp (hA i.val).measurableSet
    exact hv (Set.toFinite {w | d w = j}).measurableSet
  · intro j
    obtain ⟨y,hy,hprivate⟩ := hw j.val j.property
    let U := (⋃ b ∈ s.erase j.val, A b)ᶜ
    have hu' : U ∈ 𝓝 y :=
      (isClosed_biUnion_finset (fun b _ => hA b)).isOpen_compl.mem_nhds hprivate
    have hpos := (Measure.mem_support_iff_forall y).mp hy U hu'
    have hsub : U ≤ᵐ[ν] {z | c z = j} := by
      filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz hzU
      by_contra hne
      exact hzU (Set.mem_iUnion₂.mpr ⟨(c z).val,mem_erase.mpr
        ⟨fun h => hne (Subtype.ext h),(c z).property⟩, inside z hz⟩)
    exact ENNReal.toReal_pos (hpos.trans_le (measure_mono_ae hsub)).ne' (measure_ne_top _ _)
  · exact frontier_code ν (fun j : ↥s => A j.val) (fun j => hA _) (fun j => hn _) d
  · intro y hy z hz he
    exact hd _ y (inside _ hy) z (he.symm ▸ inside _ hz)
end Partition

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)

theorem support_eq (hs : ∀ j, P.Z j ⊆ (P.μ j).support) (j : C) :
    (P.μ j).support = P.Z j :=
  Set.Subset.antisymm (Measure.support_subset_of_isClosed (P.compact j).isClosed
    (GridIntegral.ae_support P j)) (hs _)

theorem pair_support_eq (hs : ∀ j, P.Z j ⊆ (P.μ j).support) (i : ι) :
    (μ P p i).support = region P p i := by
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed (compact_region P p i).isClosed
    (ae_region P p i)) ?_
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  letI := P.prob (p.right i)
  rw [μ,limitLaw_eq,Measure.support_eq_forall_isOpen]
  intro U hz hU
  rw [Measure.map_apply (continuous_pair F).measurable hU.measurableSet]
  have hn := (continuous_pair F).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hn
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp (hs _ hx) A hA).ne'
    ((Measure.mem_support_iff_forall y).mp (hs _ hy) B hB).ne'

variable [Fintype C] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Fully quantified transport for a fixed pair frame. No partition is given as input. -/
theorem paired_transport (G : ArcLaws.System F P S w)
    (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support) {ρ ε : ℝ} (hp : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ T : ∀ i, Vec F → Choice p i (S t),
      (∀ i, Measurable (T i)) ∧
      (∀ i, ∀ z ∈ region P p i, dist (point p i S t (T i z)) z ≤ ρ) ∧
      Measurable (joint T) ∧
      (∀ y, 0 < ((Measure.pi (μ P p)).map (joint T)).real {y}) ∧
      ∀ (s : Finset ι) (y : ∀ i, Choice p i (S t)),
        |(∏ i ∈ s, weight p i S w t (y i)) /
          ((Measure.pi (μ P p)).map (joint T)).real (cylinder s y) - 1| ≤ ε := by
  have hk (i) : IsCompact (μ P p i).support := by
    rw [pair_support_eq P p hs]
    exact compact_region P p i
  choose s c hc pos bdry diam using fun i => partition (μ P p i) (hk i) hp
  simp only [pair_support_eq P p hs] at diam
  exact transport P p G hu (B := fun i => ↥(s i)) c hc pos bdry diam he

end PairWeak
#print axioms PairWeak.partition
#print axioms PairWeak.pair_support_eq
#print axioms PairWeak.paired_transport
