import Autocorrelation
import FirstDecay

/-!
# Fourier estimates after changing the frequency coordinates

The reciprocal absolute determinant controls the square integral.
The operator norm of the inverse controls the frequency in the
first-order decay estimate. A common bound K suffices for both.
-/

noncomputable section
open MeasureTheory Real Metric
open scoped FourierTransform
namespace HeadSpectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem map_volume (B : V ≃L[ℝ] V) :
    Measure.map B volume = ENNReal.ofReal |B.toContinuousLinearMap.det|⁻¹ • volume := by
  rw [← abs_inv]
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

theorem integrable_comp {E : Type*} [NormedAddCommGroup E]
    (B : V ≃L[ℝ] V) {g : V → E} (hg : Integrable g) :
    Integrable (fun w => g (B w)) := by
  have he : MeasurableEmbedding B := B.toHomeomorph.measurableEmbedding
  apply he.integrable_map_iff.mp
  rw [map_volume]
  exact hg.smul_measure ENNReal.ofReal_ne_top

theorem integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : V ≃L[ℝ] V) (g : V → E) :
    (∫ w, g (B w)) = |B.toContinuousLinearMap.det|⁻¹ • (∫ w, g w) := by
  have he : MeasurableEmbedding B := B.toHomeomorph.measurableEmbedding
  rw [← he.integral_map g,map_volume,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]

variable {K R D L : ℝ} {f : V → ℂ}

theorem energy_bound (hs : ∀ x, R < ‖x‖ → f x = 0) (hb : ∀ x, ‖f x‖ ≤ D) :
    (∫ x, ‖f x‖^2) ≤ volume.real (closedBall (0 : V) R) * D^2 := by
  have he : (∫ x in closedBall (0 : V) R, ‖f x‖^2) = ∫ x, ‖f x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hs x (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx)]
    simp
  rw [← he,mul_comm]
  refine (Real.le_norm_self _).trans
    (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top ?_)
  intro x _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

theorem decay (B : V ≃L[ℝ] V) (hK : 1 ≤ K) (hB : ‖B.symm.toContinuousLinearMap‖ ≤ K)
    (hf : Continuous f) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x-f y‖ ≤ L * ‖x-y‖) (w : V) (hw : K ≤ ‖w‖) :
    ‖𝓕 f (B w)‖ ≤ K * volume.real (closedBall (0 : V) (R+1)) * L / ‖w‖ := by
  have hk := zero_lt_one.trans_le hK
  have hw' := hk.trans_le hw
  have he : ‖w‖ ≤ K * ‖B w‖ := by
    have ht := B.symm.toContinuousLinearMap.le_opNorm (B w)
    change ‖B.symm (B w)‖ ≤ _ at ht
    rw [B.symm_apply_apply] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hbw : 1 ≤ ‖B w‖ :=
    le_of_mul_le_mul_left ((mul_one K).le.trans (hw.trans he)) hk
  refine (FirstDecay.bound hf hs hL hl hbw).trans ?_
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hbw) hw']
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg measureReal_nonneg hL)).trans_eq ?_
  ring

theorem bound (B : V ≃L[ℝ] V) (hK : 1 ≤ K) (hB : ‖B.symm.toContinuousLinearMap‖ ≤ K)
    (hd : |B.toContinuousLinearMap.det|⁻¹ ≤ K)
    (hf : Continuous f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hb : ∀ x, ‖f x‖ ≤ D)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x-f y‖ ≤ L * ‖x-y‖) :
    Integrable (fun w => ‖𝓕 f (B w)‖^2) ∧
    (∫ w, ‖𝓕 f (B w)‖^2) ≤ K * (volume.real (closedBall (0 : V) R) * D^2) ∧
    ∀ w, K ≤ ‖w‖ → ‖𝓕 f (B w)‖ ≤ K * volume.real (closedBall (0 : V) (R+1)) * L / ‖w‖ := by
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro' (isCompact_closedBall (0 : V) R) isClosed_closedBall ?_
    intro x hx
    exact hs x (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx)
  obtain ⟨hi,he⟩ := Autocorrelation.energy f hf hc
  refine ⟨integrable_comp B hi,?_,decay B hK hB hf hs hL hl⟩
  rw [integral_comp B (fun w => ‖𝓕 f w‖^2),smul_eq_mul,he]
  exact mul_le_mul hd (energy_bound hs hb) (integral_nonneg (fun _ => sq_nonneg _))
    (zero_le_one.trans hK)

end HeadSpectrum
#print axioms HeadSpectrum.map_volume
#print axioms HeadSpectrum.integrable_comp
#print axioms HeadSpectrum.integral_comp
#print axioms HeadSpectrum.energy_bound
#print axioms HeadSpectrum.decay
#print axioms HeadSpectrum.bound
