import DirectDensityContinuous

/-!
# Strict positivity from an interior parameter value
-/
noncomputable section
open MeasureTheory Filter Metric
open scoped Classical Topology
namespace DirectBox
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

theorem support_prod {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {x : X} {y : Y} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (μ.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hu
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hsub : ball x r ×ˢ ball y r ⊆ U := by
    intro p hp
    exact hs (mem_ball.mpr (max_lt hp.1 hp.2))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds _ hr)).ne'
    ((Measure.mem_support_iff_forall _).mp hy _ (ball_mem_nhds _ hr)).ne'

theorem support_pi {X I : Type*} [Fintype I] [MetricSpace X] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]
    (x : I → X) (hx : ∀ i, x i ∈ (μ i).support) : x ∈ (Measure.pi μ).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hu
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hsub : Set.univ.pi (fun i => ball (x i) r) ⊆ U := fun z hz =>
    hs (mem_ball.mpr ((dist_pi_lt_iff hr).mpr (Set.mem_univ_pi.mp hz)))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (hx i) _ (ball_mem_nhds _ hr)).ne')

section
variable {X Y Z I J : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J)
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  [IsFiniteMeasure α] [IsFiniteMeasure β]
  [MetricSpace X] [BorelSpace X]
  [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [MetricSpace I] [BorelSpace I] [SecondCountableTopology I]
  [MetricSpace J] [BorelSpace J] [SecondCountableTopology J]
  {K : Set X} {L : Set Y} {M : Set Z} {A : Set I} {B : Set J}

theorem nested_positive (hK : IsCompact K) (hL : IsCompact L) (hM : IsCompact M)
    (hA : IsCompact A) (hB : IsCompact B)
    (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) (hm : ∀ᵐ z ∂ρ, z ∈ M)
    (ha : ∀ᵐ i ∂α, i ∈ A) (hb : ∀ᵐ j ∂β, j ∈ B)
    (f : X × Y × Z × I × J → ℂ) (hf : ContinuousOn f (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))
    (hn : ∀ p, 0 ≤ (f p).re) (p : X × Y × Z × I × J)
    (hp : p ∈ interior (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))
    (hs : p ∈ (μ.prod (ν.prod (ρ.prod (α.prod β)))).support) (hpos : 0 < (f p).re) :
    0 < (∫ x, ∫ y, ∫ z, ∫ i, ∫ j, f (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ).re := by
  have hi := JointIntegral.integrable μ ν ρ α β hK hL hM hA hB hk hl hm ha hb hf
  rw [← JointIntegral.nested μ ν ρ α β hi]
  refine (show 0 < ∫ x, RCLike.re (f x) ∂μ.prod (ν.prod (ρ.prod (α.prod β))) from ?_).trans_eq
    (integral_re hi)
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi.re).mpr
  apply (Measure.mem_support_iff_forall _).mp hs
  have hc := (Complex.continuous_re.comp_continuousOn hf).continuousAt (mem_interior_iff_mem_nhds.mp hp)
  filter_upwards [hc.eventually (lt_mem_nhds hpos)] with x hx
  exact (show 0 < (f x).re from hx).ne'

end
end DirectBox
#print axioms DirectBox.support_prod
#print axioms DirectBox.support_pi
#print axioms DirectBox.nested_positive
