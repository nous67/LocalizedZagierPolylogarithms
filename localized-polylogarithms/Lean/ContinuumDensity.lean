import ContinuumTruncation

/-!
# Extending continuous tests on a projection

Approximation in L¹ of the sum of the two projected laws extends
signed integral identities. The unweighted bound first implies absolute
continuity on this projection, so a test measurable in the completion
of the reference law is admissible for both laws.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ENNReal
namespace Continuum.Projection
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {μ ν : Measure Z}
    {p : Z → Y} {A B : Z → ℝ} {ψ g : Y → ℝ}

theorem weighted (hp : Measurable p) (hm : AEStronglyMeasurable A μ)
    {a : ℝ} (ha : ∀ z, ‖A z‖ ≤ a) (hψ : Integrable ψ (μ.map p)) :
    Integrable (fun z => A z * ψ (p z)) μ :=
  ((integrable_map_measure hψ.aestronglyMeasurable hp.aemeasurable).mp hψ).bdd_mul hm ⟨a,ha⟩

theorem error {ρ : Measure Y} (hp : Measurable p) (hle : μ.map p ≤ ρ)
    (hm : AEStronglyMeasurable A μ)
    {a : ℝ} (ha : ∀ z, ‖A z‖ ≤ a) (ha' : 0 ≤ a)
    (hψ : Integrable ψ ρ) (hg : Integrable g ρ) :
    |(∫ z, A z * ψ (p z) ∂μ) - ∫ z, A z * g (p z) ∂μ| ≤
      a * ∫ y, ‖ψ y - g y‖ ∂ρ := by
  have hi : Integrable (fun y => ‖ψ y - g y‖) ρ := (hψ.sub hg).norm
  have hμ := hi.mono_measure hle
  have hf := weighted hp hm ha (hψ.mono_measure hle)
  have hg' := weighted hp hm ha (hg.mono_measure hle)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_mono_measure hle
    (Eventually.of_forall fun _ => norm_nonneg _) hi) ha')
  rw [integral_map hp.aemeasurable hμ.aestronglyMeasurable,← integral_const_mul,
    ← integral_sub hf hg',← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (hf.sub hg').norm
    (((integrable_map_measure hμ.aestronglyMeasurable hp.aemeasurable).mp hμ).const_mul _) ?_
  intro z
  simp only [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)

variable [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem extend (hp : Measurable p) (hm : AEStronglyMeasurable A μ)
    (hn : AEStronglyMeasurable B ν)
    {a b : ℝ} (ha : ∀ z, ‖A z‖ ≤ a) (hb : ∀ z, ‖B z‖ ≤ b)
    (h : ∀ g : Y → ℝ, Continuous g → 0 ≤ g →
      (∫ z, A z * g (p z) ∂μ) ≤ ∫ z, B z * g (p z) ∂ν)
    (hψ : Integrable ψ (μ.map p + ν.map p)) (hpos : 0 ≤ ψ) :
    (∫ z, A z * ψ (p z) ∂μ) ≤ ∫ z, B z * ψ (p z) ∂ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / (|a| + |b| + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨g,hg,hi⟩ := hψ.exists_boundedContinuous_integral_sub_le hd
  have hd' : (∫ y, ‖ψ y - |g y|‖ ∂(μ.map p + ν.map p)) ≤ d := by
    refine le_trans (integral_mono (hψ.sub hi.abs).norm (hψ.sub hi).norm ?_) hg
    intro y
    simpa only [Pi.sub_apply, Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ψ y from hpos y)]
      using abs_abs_sub_abs_le_abs_sub (ψ y) (g y)
  have h₁ := (error hp (Measure.le_add_right le_rfl) hm
    (fun z => (ha z).trans (le_abs_self _)) (abs_nonneg a) hψ hi.abs).trans
      (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
  have h₂ := (error hp (Measure.le_add_left le_rfl) hn
    (fun z => (hb z).trans (le_abs_self _)) (abs_nonneg b) hψ hi.abs).trans
      (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
  have he : (|a| + |b| + 1) * d = ε := mul_div_cancel₀ _ (by positivity)
  have ht := h (fun y => |g y|) g.continuous.abs (fun y => abs_nonneg _)
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,he,ht,hd]

theorem ac (hp : Measurable p) {C : ℝ}
    (h : ∀ g : Y → ℝ, Continuous g → 0 ≤ g →
      (∫ z, g (p z) ∂ν) ≤ C * ∫ z, g (p z) ∂μ) :
    ν.map p ≪ μ.map p := by
  intro s hs
  let t := toMeasurable (μ.map p) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hz : μ.map p t = 0 := (measure_toMeasurable s).trans hs
  have hi : Integrable (t.indicator (fun _ => (1:ℝ))) (ν.map p + μ.map p) :=
    (integrable_const _).indicator ht
  have he := extend hp (aestronglyMeasurable_const (b := (1:ℝ)) (μ := ν))
    (aestronglyMeasurable_const (b := C) (μ := μ))
    (fun z => le_rfl) (fun z => le_rfl) (fun g hg hn => by
      simp only [one_mul,integral_const_mul]
      exact h g hg hn) hi (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  simp only [one_mul,integral_const_mul] at he
  have hν := hi.mono_measure (Measure.le_add_right le_rfl)
  have hμ := hi.mono_measure (Measure.le_add_left le_rfl)
  rw [← integral_map hp.aemeasurable hν.aestronglyMeasurable,
    ← integral_map hp.aemeasurable hμ.aestronglyMeasurable] at he
  change (∫ y, t.indicator 1 y ∂ν.map p) ≤ C * ∫ y, t.indicator 1 y ∂μ.map p at he
  have hm0 : (μ.map p).real t = 0 := by rw [Measure.real,hz,ENNReal.toReal_zero]
  rw [integral_indicator_one ht,integral_indicator_one ht,hm0,
    mul_zero] at he
  have hz' : (ν.map p).real t = 0 := le_antisymm he measureReal_nonneg
  exact measure_mono_null (subset_toMeasurable (μ.map p) s) (by rw [← ofReal_measureReal (measure_ne_top (ν.map p) t),hz',ENNReal.ofReal_zero])

theorem signed (hp : Measurable p) (hm : AEStronglyMeasurable A μ)
    (hn : AEStronglyMeasurable B ν)
    {a b : ℝ} (ha : ∀ z, ‖A z‖ ≤ a) (hb : ∀ z, ‖B z‖ ≤ b)
    (h : ∀ g : Y → ℝ, Continuous g →
      (∫ z, A z * g (p z) ∂μ) = ∫ z, B z * g (p z) ∂ν)
    (hψ : Integrable ψ (μ.map p + ν.map p)) :
    (∫ z, A z * ψ (p z) ∂μ) = ∫ z, B z * ψ (p z) ∂ν := by
  have he {u : Y → ℝ} (hu : Integrable u (μ.map p + ν.map p)) (hp' : 0 ≤ u) :
      (∫ z, A z * u (p z) ∂μ) = ∫ z, B z * u (p z) ∂ν := by
    apply le_antisymm
    · exact extend hp hm hn ha hb (fun g hg _ => (h g hg).le) hu hp'
    · exact extend hp hn hm hb ha (fun g hg _ => (h g hg).ge) (by rwa [add_comm]) hp'
  have h₁ := he hψ.abs (fun y => abs_nonneg _)
  have h₂ := he (hψ.abs.sub hψ) (fun y => sub_nonneg.mpr (le_abs_self _))
  have hu := hψ.mono_measure (Measure.le_add_right le_rfl)
  have hv := hψ.mono_measure (Measure.le_add_left le_rfl)
  simp only [Pi.sub_apply,mul_sub] at h₂
  rw [integral_sub (weighted hp hm ha hu.abs) (weighted hp hm ha hu),
    integral_sub (weighted hp hn hb hv.abs) (weighted hp hn hb hv),h₁] at h₂
  exact sub_right_inj.mp h₂

end Continuum.Projection
#print axioms Continuum.Projection.ac
#print axioms Continuum.Projection.signed
