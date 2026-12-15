import GoncharovBWClosed

/-! # The trilogarithm and its real differential -/
noncomputable section
open ZagierIntegral PeriodCriterion
namespace GoncharovBW

def dT (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-globalPeriod 2 z) • Complex.imCLM.comp (lin z⁻¹) +
    (1/3 * Real.log ‖z‖) •
      (Real.log ‖1-z‖ • Complex.reCLM.comp (lin z⁻¹) -
        Real.log ‖z‖ • Complex.reCLM.comp (lin (-(1-z)⁻¹)))

theorem dT_apply (z h : ℂ) :
    dT z h = -globalPeriod 2 z * (h/z).im + 1/3 * Real.log ‖z‖ *
      (Real.log ‖1-z‖ * (h/z).re - Real.log ‖z‖ * (-h/(1-z)).re) := by
  simp only [dT,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    lin_apply,Complex.reCLM_apply,Complex.imCLM_apply,div_eq_mul_inv]
  rw [neg_mul (1-z)⁻¹ h,mul_comm (1-z)⁻¹ h,← neg_mul h,mul_comm z⁻¹ h]

theorem T_formula {z : ℂ} (hz : ‖z‖ ≤ 1) :
    globalPeriod 3 z = (polylog 3 z).re - Real.log ‖z‖ * (polylog 2 z).re -
      (1/3 * Real.log ‖z‖ ^ 2) * Real.log ‖1-z‖ := by
  rcases hz.eq_or_lt with h|h
  · rw [globalPeriod_unit (by decide : 1 < 3) h]
    norm_num [component,h]
  · have hb : bernoulli 2 = 1/6 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide),bernoulli'_two]
    rw [globalPeriod_closed 3 h.le]
    norm_num [zagier,component,Finset.sum_range_succ,correction_eq,hb,Nat.factorial,
      Complex.add_re,Complex.mul_re,polylog_one h,Complex.log_re,pow_two]
    ring

end GoncharovBW
#print axioms GoncharovBW.dT_apply
#print axioms GoncharovBW.T_formula
