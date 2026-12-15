import JointIntegration

/-!
# Small-ball averaging after solving for a head

A continuous parameter-dependent density on the compact product of
support sets admits a common bound near zero. Its averages converge in
the five remaining coordinates by dominated convergence and Fubini.
-/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology
namespace JointDeltaAverage
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def avg (r : ℝ) (f : V → ℂ) :=
  (volume.real (ball (0:V) r))⁻¹ • (∫ v in ball (0:V) r, f v)

theorem bound {f : V → ℂ} {r K : ℝ} (hr : 0 < r)
    (hf : ∀ v ∈ ball (0:V) r, ‖f v‖ ≤ K) :
    ‖avg r f‖ ≤ K := by
  have hpos : 0 < volume.real (ball (0:V) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  rw [avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hf

theorem point (f : V → ℂ) (hf : Continuous f) :
    Tendsto (fun r => avg r f) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=0)) (ε/2)
    (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with r hr hu
  change 0 < r at hr
  change r < δ at hu
  have hpos : 0 < volume.real (ball (0:V) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hf' := hf.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall (0:V) r)
  have hi := hf'.mono_set ball_subset_closedBall
  have eq : avg r f - f 0 = avg r (fun v => f v - f 0) := by
    rw [avg,avg,integral_sub hi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_sub,
      inv_smul_smul₀ hpos.ne']
  rw [dist_eq_norm,eq]
  refine lt_of_le_of_lt (bound hr (K := ε/2) ?_) (by linarith)
  intro v hv
  rw [← dist_eq_norm]
  exact (hd ((mem_ball.mp hv).trans hu)).le


section Parameter
variable {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [T2Space U]
  [BorelSpace U] [SecondCountableTopology U] (σ : Measure U) [IsFiniteMeasure σ]
  {S : Set U} (hS : IsCompact S) (hs : ∀ᵐ x ∂σ, x ∈ S)
  (f : V → U → ℂ) (hc : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ S))
include hS hs hc

theorem parameter (r : ℝ) :
    Integrable (fun p => avg r (fun v => f v p)) σ := by
  have ha : ∀ᵐ v ∂volume.restrict (ball (0:V) r), v ∈ closedBall (0:V) r :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hv => ball_subset_closedBall hv
  have hu : ∀ᵐ p ∂(volume.restrict (ball (0:V) r)).prod σ, p ∈ closedBall (0:V) r ×ˢ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_closedBall.prod hS.measurableSet)).mpr
    filter_upwards [ha] with v hv
    filter_upwards [hs] with p hp
    exact ⟨hv,hp⟩
  have hi := (hc.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))).integrableOn_compact
    (μ := (volume.restrict (ball (0:V) r)).prod σ) ((isCompact_closedBall (0:V) r).prod hS)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hu] at hi
  exact hi.integral_prod_right.fun_smul ((volume.real (ball (0:V) r))⁻¹)

theorem convergence :
    Tendsto (fun r => ∫ p, avg r (fun v => f v p) ∂σ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p, f 0 p ∂σ)) := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:V) 1).prod hS).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _)))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun r => (parameter σ hS hs f hc r).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with r hr hu
    filter_upwards [hs] with p hp
    exact bound hr fun v hv => hM (v,p) ⟨(mem_ball.mp hv).le.trans (le_of_lt hu),hp⟩
  · filter_upwards [hs] with p hp
    refine point (fun v => f v p) ?_
    exact hc.comp_continuous (show Continuous (fun v : V => (v,p)) from continuous_id.prodMk continuous_const) fun _ => ⟨Set.mem_univ _,hp⟩
end Parameter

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


theorem limit (f : V → X × Y × Z × I × J → ℂ)
    (hc : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))) :
    Tendsto (fun r : ℝ => ∫ x, ∫ y, ∫ z, ∫ i, ∫ j,
      ((volume.real (ball (0:V) r))⁻¹ • (∫ v in ball (0:V) r, f v (x,y,z,i,j))) ∂β ∂α ∂ρ ∂ν ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, ∫ y, ∫ z, ∫ i, ∫ j, f 0 (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ)) := by
  have h₁ := supported α β hA.measurableSet hB.measurableSet ha hb
  have h₂ := supported ρ _ hM.measurableSet (hA.prod hB).measurableSet hm h₁
  have h₃ := supported ν _ hL.measurableSet (hM.prod (hA.prod hB)).measurableSet hl h₂
  have h₄ := supported μ _ hK.measurableSet (hL.prod (hM.prod (hA.prod hB))).measurableSet hk h₃

  have hs := hK.prod (hL.prod (hM.prod (hA.prod hB)))
  have hi : Integrable (f 0) (μ.prod (ν.prod (ρ.prod (α.prod β)))) :=
    JointIntegral.integrable μ ν ρ α β hK hL hM hA hB hk hl hm ha hb
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp => ⟨Set.mem_univ _,hp⟩)
  rw [← JointIntegral.nested μ ν ρ α β hi]
  refine (convergence _ hs h₄ f hc).congr' (Eventually.of_forall ?_)
  exact fun r => JointIntegral.nested μ ν ρ α β (parameter _ hs h₄ f hc r)

end JointDeltaAverage
#print axioms JointDeltaAverage.bound
#print axioms JointDeltaAverage.point
#print axioms JointDeltaAverage.parameter
#print axioms JointDeltaAverage.convergence
#print axioms JointDeltaAverage.limit
