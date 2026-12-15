import JointIntegration

/-!
# Continuity of a compactly supported fivefold expectation

The parameter and the sampled variables need only joint continuity
on the compact regime. Outside it the integrands can be arbitrary.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace DirectDensityIntegral
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [MetricSpace V] {D : Set V}

theorem mean {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [T2Space U]
    [BorelSpace U] [SecondCountableTopology U] (σ : Measure U) [IsFiniteMeasure σ]
    {S : Set U} (hD : IsCompact D) (hS : IsCompact S) (hs : ∀ᵐ x ∂σ, x ∈ S)
    (f : V → U → ℂ) (hc : ContinuousOn (Function.uncurry f) (D ×ˢ S)) :
    ContinuousOn (fun v => ∫ p, f v p ∂σ) D := by
  obtain ⟨M,hM⟩ := (hD.prod hS).exists_bound_of_continuousOn hc
  intro v hv
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hi : ContinuousOn (f w) S := hc.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hp => ⟨hw,hp⟩
    have ha := hi.aestronglyMeasurable (μ:=σ) hS.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at ha
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [hs] with p hp
    exact hM (w,p) ⟨hw,hp⟩
  · filter_upwards [hs] with p hp
    exact (hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (show Set.MapsTo (fun w => (w,p)) D (D ×ˢ S) from fun _ hw => ⟨hw,hp⟩)) v hv

variable {X Y Z I J : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J)
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  [IsFiniteMeasure α] [IsFiniteMeasure β]


omit [IsFiniteMeasure μ] in
private theorem supported {K : Set X} {L : Set Y}
    (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) :
    ∀ᵐ p ∂μ.prod ν, p ∈ K ×ˢ L := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.prod hL)).mpr
  filter_upwards [hk] with x hx
  filter_upwards [hl] with y hy
  exact ⟨hx,hy⟩


variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [SecondCountableTopology Y]
  [TopologicalSpace Z] [T2Space Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace I] [T2Space I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace J] [T2Space J] [BorelSpace J] [SecondCountableTopology J]
  {K : Set X} {L : Set Y} {M : Set Z} {A : Set I} {B : Set J}
  (hK : IsCompact K) (hL : IsCompact L) (hM : IsCompact M)
  (hA : IsCompact A) (hB : IsCompact B)
  (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) (hm : ∀ᵐ z ∂ρ, z ∈ M)
  (ha : ∀ᵐ i ∂α, i ∈ A) (hb : ∀ᵐ j ∂β, j ∈ B)

include hK hL hM hA hB hk hl hm ha hb


theorem nested (hD : IsCompact D) (f : V → X × Y × Z × I × J → ℂ)
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))) :
    ContinuousOn (fun v => ∫ x, ∫ y, ∫ z, ∫ i, ∫ j, f v (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ) D := by
  have h₁ := supported α β hA.measurableSet hB.measurableSet ha hb
  have h₂ := supported ρ _ hM.measurableSet (hA.prod hB).measurableSet hm h₁
  have h₃ := supported ν _ hL.measurableSet (hM.prod (hA.prod hB)).measurableSet hl h₂
  have h₄ := supported μ _ hK.measurableSet (hL.prod (hM.prod (hA.prod hB))).measurableSet hk h₃

  have hs := hK.prod (hL.prod (hM.prod (hA.prod hB)))
  refine (mean _ hD hs h₄ f hc).congr ?_
  intro v hv
  have hi : Integrable (f v) (μ.prod (ν.prod (ρ.prod (α.prod β)))) :=
    JointIntegral.integrable μ ν ρ α β hK hL hM hA hB hk hl hm ha hb
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp => ⟨hv,hp⟩)
  exact (JointIntegral.nested μ ν ρ α β hi).symm

end DirectDensityIntegral
#print axioms DirectDensityIntegral.nested
