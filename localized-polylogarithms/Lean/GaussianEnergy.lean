import Mathlib

/-!
# Gaussian recovery of a nonnegative Fourier transform

An integrable function continuous at zero whose Fourier transform is
real and nonnegative has integrable transform. Its mass is the value
of the original function at zero. The Gaussian step uses the inversion
argument of Mathlib.Analysis.Fourier.Inversion only on the original
integrable function. Monotone convergence supplies integrability on
the Fourier side, including for the transform of an autocorrelation.
-/

noncomputable section
open Filter MeasureTheory Complex Module Real
open scoped Topology FourierTransform RealInnerProductSpace Complex ENNReal

namespace GaussianEnergy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private def mask (p : V → ℝ) (c : ℝ) (w : V) : ℝ :=
  p w * Real.exp (-c⁻¹ * ‖w‖^2)

/-- Test the Fourier transform against a Gaussian with increasing width.
The Fourier transform itself need not be known integrable at this stage. -/
theorem gaussian (g : V → ℂ) (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun c : ℝ => ∫ w : V, cexp (-(c:ℂ)⁻¹ * (‖w‖:ℂ)^2) • 𝓕 g w)
      atTop (𝓝 (g 0)) := by
  apply (Real.tendsto_integral_gaussian_smul' hg hc).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc' : 0 < c)
  have hb : 0 < ((c:ℂ)⁻¹).re := by simpa
  have hK : Integrable (fun w : V => cexp (-(c:ℂ)⁻¹ * (‖w‖:ℂ)^2)) := by
    simpa only [zero_mul, add_zero] using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  have he : (∫ w : V, 𝓕 (fun x => cexp (-(c:ℂ)⁻¹ * (‖x‖:ℂ)^2)) w • g w) =
      ∫ w : V, cexp (-(c:ℂ)⁻¹ * (‖w‖:ℂ)^2) • 𝓕 g w := by
    simpa using (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner hK hg)
  refine Eq.trans ?_ he
  congr with w
  rw [fourierIntegral_gaussian_innerProductSpace hb]
  simp only [zero_sub, norm_neg, div_inv_eq_mul]
  congr 3
  ring

private theorem mask_limit (g : V → ℂ) (p : V → ℝ) (hg : Integrable g)
    (hc : ContinuousAt g 0) (hF : ∀ w, 𝓕 g w = (p w : ℂ)) :
    Tendsto (fun c : ℝ => ∫ w, mask p c w) atTop (𝓝 (g 0).re) := by
  refine ((Complex.continuous_re.tendsto _).comp (gaussian g hg hc)).congr ?_
  intro c
  have he : (∫ w : V, cexp (-(c:ℂ)⁻¹ * (‖w‖:ℂ)^2) • 𝓕 g w) =
      ((∫ w, mask p c w : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr with w
    rw [hF, mask, smul_eq_mul, mul_comm, ofReal_mul, ofReal_exp, ofReal_mul,
      ofReal_neg, ofReal_inv, ofReal_pow]
  simp only [Function.comp_apply, he, ofReal_re]

private theorem mask_int (g : V → ℂ) (p : V → ℝ) (hp : Continuous p)
    (hF : ∀ w, 𝓕 g w = (p w : ℂ)) {c : ℝ} (hc : 0 < c) :
    Integrable (mask p c) := by
  have hK : Integrable (fun w : V => Real.exp (-c⁻¹ * ‖w‖^2)) := by
    by_contra h
    have he := integral_undef h
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)] at he
    exact (ne_of_gt (by positivity)) he
  refine hK.bdd_mul hp.aestronglyMeasurable ⟨∫ x, ‖g x‖, fun w => ?_⟩
  rw [← Complex.norm_real, ← hF]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ V) g w

/-- If nonnegative integrable functions increase pointwise to p and
their integrals converge to a finite real number, that number is the
integral of p. The use of the extended integral avoids assuming the
conclusion in the application of monotone convergence. -/
private theorem recover (p : V → ℝ) (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (u : ℕ → V → ℝ) (hu : ∀ n, Integrable (u n))
    (hu₀ : ∀ n x, 0 ≤ u n x) (hm : ∀ x, Monotone fun n => u n x)
    (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (p x)))
    (a : ℝ) (ha : Tendsto (fun n => ∫ x, u n x) atTop (𝓝 a)) :
    Integrable p ∧ (∫ x, p x) = a := by
  let U := fun n x => ENNReal.ofReal (u n x)
  have ht : Tendsto (fun n => ∫⁻ x, U n x) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (p x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hu n).aemeasurable.ennreal_ofReal) ?_ ?_
    · exact Eventually.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (hm x h)
    · exact Eventually.of_forall fun x => ENNReal.tendsto_ofReal (hl x)
  have ha' : Tendsto (fun n => ∫⁻ x, U n x) atTop (𝓝 (ENNReal.ofReal a)) := by
    refine (ENNReal.tendsto_ofReal ha).congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hu n) (Eventually.of_forall (hu₀ n))
  have he := tendsto_nhds_unique ht ha'
  have hpos : 0 ≤ a := ge_of_tendsto' ha fun n => integral_nonneg (hu₀ n)
  have hpn : 0 ≤ᵐ[volume] p := Eventually.of_forall hn
  constructor
  · apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable hpn).mp
    rw [he]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hpn hp.aestronglyMeasurable, he,
      ENNReal.toReal_ofReal hpos]

/-- Recover the exact mass of a nonnegative Fourier transform. -/
theorem integral (g : V → ℂ) (p : V → ℝ) (hg : Integrable g) (hc : ContinuousAt g 0)
    (hp : Continuous p) (hn : ∀ w, 0 ≤ p w) (hF : ∀ w, 𝓕 g w = (p w : ℂ)) :
    Integrable p ∧ (∫ w, p w) = (g 0).re := by
  let c := fun n : ℕ => (n:ℝ)+1
  have hc₀ (n : ℕ) : 0 < c n := by unfold c; positivity
  have hct : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine recover p hp hn (fun n => mask p (c n))
    (fun n => mask_int g p hp hF (hc₀ n))
    (fun _ w => mul_nonneg (hn w) (Real.exp_pos _).le) ?_ ?_ _
    ((mask_limit g p hg hc hF).comp hct)
  · intro w n m hnm
    apply mul_le_mul_of_nonneg_left _ (hn w)
    rw [Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)
    have h : c n ≤ c m := add_le_add (Nat.cast_le.mpr hnm) le_rfl
    simpa only [one_div] using one_div_le_one_div_of_le (hc₀ n) h
  · intro w
    have hi : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 (0:ℝ)) :=
      tendsto_inv_atTop_zero.comp hct
    simpa only [mask, neg_zero, zero_mul, Real.exp_zero, mul_one] using
      (hi.neg.mul_const (‖w‖^2)).rexp.const_mul (p w)

end GaussianEnergy
#print axioms GaussianEnergy.gaussian
#print axioms GaussianEnergy.integral
