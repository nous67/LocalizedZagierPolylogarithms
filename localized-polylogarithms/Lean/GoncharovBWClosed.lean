import GoncharovBWClosedSeries
import GoncharovBWContinuity

/-!
# Differential of the Bloch–Wigner function in the closed disk

The logarithm of the norm is differentiated using log(w/z) near w=z,
so this step is also valid at negative real points. The terms containing
the imaginary part of log(1−z) cancel in the product rule.
-/
noncomputable section
open Filter PeriodCriterion ZagierIntegral
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 2000000

theorem logNorm_deriv {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w‖) (Complex.reCLM.comp (lin z⁻¹)) z := by
  have hd : HasDerivAt (fun w : ℂ => Complex.log (w/z)) z⁻¹ z := by
    have hs : z/z ∈ Complex.slitPlane := by rw [div_self hz]; simp
    simpa only [div_self hz,div_one,one_div] using ((hasDerivAt_id' z).div_const z).clog hs
  have hr := (Complex.reCLM.hasFDerivAt.comp z (real_deriv hd)).add_const (Real.log ‖z‖)
  apply hr.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  change Real.log ‖w‖ = (Complex.log (w/z)).re + Real.log ‖z‖
  rw [Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hw)
    (norm_ne_zero_iff.mpr hz),sub_add_cancel]

theorem D_closed {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (hb : ‖z‖ ≤ 1) :
    HasFDerivWithinAt (globalPeriod 2) (dBW z) {w : ℂ | ‖w‖ ≤ 1} z := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt z (polylog_closed hz h1 hb)
  have hl := ((hasDerivAt_id' z).const_sub 1).clog (slit h1 hb)
  have hi := Complex.imCLM.hasFDerivAt.comp z (real_deriv hl)
  have h := hd.add ((logNorm_deriv hz).mul hi).hasFDerivWithinAt
  have he := h.congr' (f₁ := globalPeriod 2) (fun _ hw => formula hw) hb
  convert he using 1
  ext1 u
  rw [dBW_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,lin_apply,Complex.imCLM_apply,Complex.reCLM_apply,
    smul_eq_mul,Function.comp_apply]
  rw [show z⁻¹ * -Complex.log (1-z) * u = -Complex.log (1-z) * (u/z) by
      rw [div_eq_mul_inv]; ring,
    show -1 / (1-z) * u = -u / (1-z) by rw [div_eq_mul_inv,div_eq_mul_inv]; ring,
    show z⁻¹ * u = u/z by rw [div_eq_inv_mul],
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.log_re]
  ring

end GoncharovBW
#print axioms GoncharovBW.logNorm_deriv
#print axioms GoncharovBW.D_closed
