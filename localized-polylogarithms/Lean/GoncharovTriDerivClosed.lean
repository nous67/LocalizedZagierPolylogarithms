import GoncharovTriDerivBasic

/-!
# Trilogarithm differential on the closed disk

The dilogarithm series is continuous on the closed disk. This extends
the derivative of the trilogarithm series up to the boundary. In the
corrected period the imaginary part of the dilogarithm combines with
the argument of 1−z to give the Bloch–Wigner function.
-/
noncomputable section
open Filter Metric PeriodCriterion ZagierIntegral
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 2600000

theorem polylog_three_closed {z : ℂ} (hz : z ≠ 0) (hb : ‖z‖ ≤ 1) :
    HasFDerivWithinAt (polylog 3) (lin (z⁻¹ * polylog 2 z)) {w : ℂ | ‖w‖ ≤ 1} z := by
  have he : closure (ball (0:ℂ) 1) = {w : ℂ | ‖w‖ ≤ 1} := by
    rw [closure_ball _ one_ne_zero]
    ext w
    simp [Metric.mem_closedBall]
  rw [← he]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv ?_ (convex_ball _ _) isOpen_ball ?_ ?_
  · intro w hw
    exact ((polylog_analytic 3 (mem_ball_zero_iff.mp hw)).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · intro w hw
    rw [he] at hw
    exact (polylog_continuous_closed (by decide : 1 < 3) w hw).mono
      (fun _ hu => (mem_ball_zero_iff.mp hu).le)
  · have hc : ContinuousWithinAt (fun w : ℂ => lin (w⁻¹ * polylog 2 w)) (ball 0 1) z := by
      have hic : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_id.inv₀ hz
      have hp := (polylog_continuous_closed (by decide : 1 < 2) z hb).mono
        (show ball (0:ℂ) 1 ⊆ {w : ℂ | ‖w‖ ≤ 1} from fun _ hu => (mem_ball_zero_iff.mp hu).le)
      exact (hic.continuousWithinAt.mul hp).smul continuousWithinAt_const
    apply hc.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,eventually_ne_nhdsWithin hz] with w hw hw'
    exact (real_deriv (SlicePolylog.next 2 (mem_ball_zero_iff.mp hw) hw')).fderiv.symm

theorem T_closed {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (hb : ‖z‖ ≤ 1) :
    HasFDerivWithinAt (globalPeriod 3) (dT z) {w : ℂ | ‖w‖ ≤ 1} z := by
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z (polylog_three_closed hz hb)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z (polylog_closed hz h1 hb)
  have hL := logNorm_deriv hz
  have hW := (logNorm_deriv (sub_ne_zero.mpr h1.symm)).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub 1)
  have h := (h3.sub (hL.hasFDerivWithinAt.mul h2)).sub
    ((((hL.pow 2).const_mul (1/3)).mul hW).hasFDerivWithinAt)
  have he := h.congr' (f₁ := globalPeriod 3) (fun _ hw => T_formula hw) hb
  convert he using 1
  ext1 u
  rw [dT_apply,formula hb]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,lin_apply,
    Complex.reCLM_apply,smul_eq_mul,Function.comp_apply,
    Nat.reduceSub,pow_one,two_smul]
  rw [show z⁻¹ * polylog 2 z * u = polylog 2 z * (u/z) by rw [div_eq_mul_inv]; ring,
    show z⁻¹ * -Complex.log (1-z) * u = -Complex.log (1-z) * (u/z) by
      rw [div_eq_mul_inv]; ring,
    show z⁻¹ * u = u/z by rw [div_eq_inv_mul],
    show (1-z)⁻¹ * -u = -u/(1-z) by rw [div_eq_inv_mul],
    Complex.mul_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.log_re]
  ring

end GoncharovBW
#print axioms GoncharovBW.polylog_three_closed
#print axioms GoncharovBW.T_closed
