import GaussianEnergy

/-!
# The Fourier transform of an autocorrelation

With the additive character exp(2πix), modulation by a frequency
commutes with convolution. Applying this to a compactly supported
function and its conjugate reflection gives a nonnegative Fourier
transform. Its value under integration is recovered from the value
of the autocorrelation at zero.
-/

noncomputable section
open MeasureTheory Real
open scoped FourierTransform Convolution ComplexConjugate RealInnerProductSpace
namespace Autocorrelation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Fourier convolution theorem in the convention of Real.fourierIntegral. -/
theorem fourier_convolution {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) w = 𝓕 f w * 𝓕 g w := by
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    ((Real.fourierIntegral_convergent_iff w).mpr hf)
    ((Real.fourierIntegral_convergent_iff w).mpr hg))
  rw [Real.fourierIntegral_eq]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [convolution_mul,convolution_mul,Circle.smul_def,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have he : 𝐞 (-⟪x,w⟫) = 𝐞 (-⟪y,w⟫) * 𝐞 (-⟪x-y,w⟫) := by
    rw [← AddChar.map_add_eq_mul,inner_sub_left]
    congr 1
    abel
  simp only [Circle.smul_def,smul_eq_mul,he,Circle.coe_mul,innerₗ_apply]
  ring

/-- Conjugation and reflection cancel the sign change in the Fourier kernel. -/
theorem fourier_reflection (f : V → ℂ) (w : V) :
    𝓕 (fun x => conj (f (-x))) w = conj (𝓕 f w) := by
  rw [← Real.fourierIntegralInv_eq_fourierIntegral_comp_neg (fun x => conj (f x)),
    Real.fourierIntegralInv_eq,Real.fourierIntegral_eq,← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,map_mul,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

theorem fourier_continuous {f : V → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ V) Real.continuous_fourierChar
    continuous_inner hf

theorem exists_convolution (f : V → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ g : V → ℂ, Integrable g ∧ ContinuousAt g 0 ∧
      (∀ w, 𝓕 g w = (↑(‖𝓕 f w‖^2) : ℂ)) ∧ (g 0).re = ∫ x, ‖f x‖^2 := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hc : Integrable (fun x => conj (f x)) :=
    (Complex.continuous_conj.comp hf).integrable_of_hasCompactSupport
      (hs.comp_left (map_zero _))
  have hj := hc.comp_neg
  refine ⟨f ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => conj (f (-x))),
    hi.integrable_convolution _ hj,
    (hs.continuous_convolution_left _ hf hj.locallyIntegrable).continuousAt,?_,?_⟩
  · intro w
    rw [fourier_convolution hi hj,fourier_reflection,Complex.mul_conj',Complex.ofReal_pow]
  · simp only [convolution_mul,zero_sub,neg_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      integral_complex_ofReal,Complex.ofReal_re]

/-- Plancherel's identity for compactly supported continuous functions. -/
theorem energy (f : V → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun w => ‖𝓕 f w‖^2) ∧ (∫ w, ‖𝓕 f w‖^2) = ∫ x, ‖f x‖^2 := by
  obtain ⟨g,hg,hc,hF,hz⟩ := exists_convolution f hf hs
  have h := fourier_continuous (hf.integrable_of_hasCompactSupport hs)
  obtain ⟨hi,he⟩ := GaussianEnergy.integral g (fun w => ‖𝓕 f w‖^2) hg hc
    (h.norm.pow 2) (fun _ => sq_nonneg _) hF
  exact ⟨hi,he.trans hz⟩

end Autocorrelation
#print axioms Autocorrelation.fourier_convolution
#print axioms Autocorrelation.fourier_reflection
#print axioms Autocorrelation.fourier_continuous
#print axioms Autocorrelation.exists_convolution
#print axioms Autocorrelation.energy
