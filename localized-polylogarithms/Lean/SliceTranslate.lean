import FiniteANOVALaw

/-!
# Exact transport of a thin limit

If a linear change of variables preserves the residual, weighting both
sides by the two source densities gives an identity at each radius.
It passes to the limit because both weights are continuous. This avoids
dividing by a density near the boundary of the box.
-/
noncomputable section
open MeasureTheory Filter FiniteANOVA
open scoped Topology NNReal ENNReal
namespace SliceTranslate
set_option maxHeartbeats 1200000

variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure U) [IsFiniteMeasure ν] (τ : Measure E) [τ.IsAddHaarMeasure]
    (i : U → E) (ρ D : E → ℝ) (a : ℝ → ℝ) (L : E ≃L[ℝ] E)
    (hi : Continuous i) (he : MeasurableEmbedding i)
    (hc : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : μ.map i = τ.withDensity fun x => ENNReal.ofReal (ρ x))
    (hd : Continuous D) (hl : ∀ x, D (L x) = D x)
    (ht : ∀ g : U → ℝ, Continuous g →
      Tendsto (thin μ (D ∘ i) a g) (𝓝[>] 0) (𝓝 (∫ x, g x ∂ν)))

def factor : ℝ≥0 := (τ.map L).addHaarScalarFactor τ

omit [τ.IsAddHaarMeasure] [TopologicalSpace U] [CompactSpace U] [BorelSpace U] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
include he hc hn hm hd in
theorem pull (g : E → ℝ) (r : ℝ) :
    thin μ (D ∘ i) a (g ∘ i) r = a r * ∫ x in {x | D x < r}, ρ x * g x ∂τ := by
  unfold thin
  have hs : MeasurableSet {x | D x < r} := (isOpen_lt hd continuous_const).measurableSet
  have h := he.setIntegral_map (μ:=μ) g {x | D x < r}
  rw [hm,setIntegral_withDensity_eq_setIntegral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hs] at h
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at h
  exact congrArg (a r * ·) h.symm

omit [TopologicalSpace U] [CompactSpace U] [BorelSpace U] in
include he hc hn hm hd hl in
theorem weighted_radius (f : E → ℝ) (r : ℝ) :
    thin μ (D ∘ i) a ((fun x => ρ (L x) * f (L x)) ∘ i) r =
      (factor τ L : ℝ) * thin μ (D ∘ i) a ((fun x => ρ (L.symm x) * f x) ∘ i) r := by
  letI := L.isAddHaarMeasure_map τ
  let s := {x | D x < r}
  have hs : L ⁻¹' s = s := Set.ext fun x => by simp only [s,Set.mem_preimage,Set.mem_setOf_eq,hl]
  have eq : τ.map L = factor τ L • τ := Measure.isAddLeftInvariant_eq_smul _ _
  have e := L.toHomeomorph.measurableEmbedding.setIntegral_map (μ:=τ)
    (fun x => ρ x * (ρ (L.symm x) * f x)) s
  change (∫ x in s, ρ x * (ρ (L.symm x) * f x) ∂τ.map L) =
    ∫ y in L ⁻¹' s, ρ (L y) * (ρ (L.symm (L y)) * f (L y)) ∂τ at e
  rw [eq,Measure.restrict_smul,integral_smul_nnreal_measure,hs] at e
  simp only [L.symm_apply_apply,NNReal.smul_def,smul_eq_mul] at e
  rw [pull μ τ i ρ D a he hc hn hm hd,pull μ τ i ρ D a he hc hn hm hd,
    mul_left_comm (factor τ L : ℝ),e]
  exact congrArg (a r * ·) (integral_congr_ae (Eventually.of_forall fun x =>
    mul_left_comm _ _ _))

include hi he hc hn hm hd hl ht

omit [IsFiniteMeasure ν] [CompactSpace U] [BorelSpace U] in
theorem weighted_integral {f : E → ℝ} (hf : Continuous f) :
    (∫ x, ρ (L (i x)) * f (L (i x)) ∂ν) =
      (factor τ L : ℝ) * ∫ x, ρ (L.symm (i x)) * f (i x) ∂ν := by
  have h₁ := ht ((fun x => ρ (L x) * f (L x)) ∘ i)
    (((hc.comp L.continuous).mul (hf.comp L.continuous)).comp hi)
  have h₂ := ht ((fun x => ρ (L.symm x) * f x) ∘ i)
    (((hc.comp L.symm.continuous).mul hf).comp hi)
  exact tendsto_nhds_unique h₁ ((h₂.const_mul (factor τ L : ℝ)).congr'
    (Eventually.of_forall fun r => (weighted_radius μ τ i ρ D a L he hc hn hm hd hl f r).symm))

theorem weighted_map :
    (ν.withDensity (fun z => ENNReal.ofReal (ρ (L (i z))))).map (L ∘ i) =
      factor τ L • (ν.withDensity (fun z => ENNReal.ofReal (ρ (L.symm (i z))))).map i := by
  have h₁ : Continuous (fun z => ρ (L (i z))) := (hc.comp L.continuous).comp hi
  have h₂ : Continuous (fun z => ρ (L.symm (i z))) := (hc.comp L.symm.continuous).comp hi
  letI := isFiniteMeasure_withDensity_ofReal (h₁.integrable_of_hasCompactSupport
    (μ:=ν) (HasCompactSupport.of_compactSpace _)).2
  letI := isFiniteMeasure_withDensity_ofReal (h₂.integrable_of_hasCompactSupport
    (μ:=ν) (HasCompactSupport.of_compactSpace _)).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hem : MeasurableEmbedding (L ∘ i) := L.toHomeomorph.measurableEmbedding.comp he
  rw [hem.integral_map,integral_smul_nnreal_measure,he.integral_map,
    integral_withDensity_eq_integral_toReal_smul h₁.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul h₂.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (hn _),NNReal.smul_def,smul_eq_mul]
  exact weighted_integral μ ν τ i ρ D a L hi he hc hn hm hd hl ht f.continuous

theorem transfer {q : E → Prop} (hq : ∀ᵐ z ∂ν, q (i z)) :
    ∀ᵐ z ∂ν, 0 < ρ (L (i z)) → q (L (i z)) := by
  have hem : MeasurableEmbedding (L ∘ i) := L.toHomeomorph.measurableEmbedding.comp he
  have hh : ∀ᵐ y ∂(ν.withDensity (fun z => ENNReal.ofReal (ρ (L (i z))))).map (L ∘ i), q y := by
    rw [weighted_map μ ν τ i ρ D a L hi he hc hn hm hd hl ht]
    apply Measure.ae_smul_measure
    rw [he.ae_map_iff]
    exact (withDensity_absolutelyContinuous _ _).ae_le hq
  have h₁ : Continuous (fun z => ρ (L (i z))) := (hc.comp L.continuous).comp hi
  rw [hem.ae_map_iff,ae_withDensity_iff h₁.measurable.ennreal_ofReal] at hh
  simpa only [Function.comp_apply,ENNReal.ofReal_ne_zero_iff] using hh

end SliceTranslate
#print axioms SliceTranslate.weighted_map
#print axioms SliceTranslate.transfer
