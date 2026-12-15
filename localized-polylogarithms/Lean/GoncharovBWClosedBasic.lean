import ZagierRadial

/-! # The real differential of the Bloch–Wigner dilogarithm -/
noncomputable section
namespace GoncharovBW

def dBW (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Real.log ‖z‖ • Complex.imCLM.comp (-(1-z)⁻¹ • ContinuousLinearMap.id ℝ ℂ) -
    Real.log ‖1-z‖ • Complex.imCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem dBW_apply (z h : ℂ) :
    dBW z h = Real.log ‖z‖ * (-h / (1-z)).im - Real.log ‖1-z‖ * (h/z).im := by
  simp only [dBW,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    Complex.imCLM_apply,div_eq_mul_inv]
  rw [neg_mul,mul_comm (1-z)⁻¹ h,← neg_mul,mul_comm z⁻¹ h]

end GoncharovBW
#print axioms GoncharovBW.dBW_apply
