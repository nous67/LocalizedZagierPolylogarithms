import ZagierThreeBasic
import ZagierThreeDerivative
import ZagierThreeUnit

/-!
# Removable singularities of the real trilogarithm

The logarithmic powers at zero are multiplied by analytic functions
vanishing there. At one the same argument applies to log(1−x) after
reflection. Inversion supplies the values outside the unit interval.
-/
noncomputable section
open Filter PeriodCriterion ZagierIntegral
open scoped Topology
namespace ZagierThree
set_option maxHeartbeats 1700000

theorem D_zero : D 0 = 0 := by
  simp [D,globalPeriod,zagier,component,polylog,term]

private theorem logPow_mul (k : ℕ) :
    ContinuousAt (fun x : ℝ => Real.log x ^ k * x) 0 := by
  rw [continuousAt_iff_punctured_nhds,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
    (by norm_num : (-1:ℝ) < 0)).tendsto_div_nhds_zero
  simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_neg_one,div_inv_eq_mul,
    Real.log_abs,Real.norm_eq_abs,abs_mul,abs_pow] using h.comp tendsto_abs_nhdsNE_zero

private theorem logPow_vanish (k : ℕ) (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g 0) (h0 : g 0 = 0) :
    ContinuousAt (fun x => Real.log x ^ k * g x) 0 := by
  have hd (x : ℝ) : x * dslope g 0 x = g x := by
    simpa only [sub_zero,h0,smul_eq_mul] using sub_smul_dslope g 0 x
  simpa only [mul_assoc,hd] using
    (logPow_mul k).mul (continuousAt_dslope_same.mpr hg)

private theorem double_log : Continuous (fun x : ℝ => Real.log x ^ 2 * Real.log (1-x)) := by
  have hg : DifferentiableAt ℝ (fun x : ℝ => Real.log (1-x)) 0 := by
    fun_prop (disch := norm_num)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact logPow_vanish 2 _ hg (by simp)
  by_cases h1 : x = 1
  · subst x
    have h := logPow_vanish 1 (fun x => Real.log (1-x) ^ 2) (hg.pow 2) (by simp)
    have h' : ContinuousAt (fun x => Real.log x ^ 1 * Real.log (1-x) ^ 2) (1-1) := by
      rwa [sub_self]
    simpa only [Function.comp_def,pow_one,sub_sub_cancel,mul_comm] using
      h'.comp (x := 1) (show ContinuousAt (fun x : ℝ => 1-x) 1 by fun_prop)
  · have h2 := sub_ne_zero.mpr (Ne.symm h1)
    fun_prop (disch := assumption)

private theorem real_dilog_zero :
    ContinuousAt (fun x : ℝ => Real.log x * (polylog 2 x).re) 0 := by
  have h : DifferentiableAt ℂ (polylog 2) ((0:ℝ):ℂ) :=
    (polylog_analytic 2 (by simp)).differentiableAt
  have hc : DifferentiableAt ℝ (fun x : ℝ => (polylog 2 x).re) 0 :=
    Complex.reCLM.differentiableAt.comp 0
      ((h.restrictScalars ℝ).comp 0 Complex.ofRealCLM.differentiableAt)
  simpa only [pow_one] using logPow_vanish 1 _ hc (by simp [polylog,term])

private theorem real_polylog (n : ℕ) (hn : 1 < n) :
    ContinuousOn (fun x : ℝ => (polylog n x).re) {x | |x| ≤ 1} := by
  apply Complex.continuous_re.comp_continuousOn'
  refine (polylog_continuous_closed hn).comp' Complex.continuous_ofReal.continuousOn ?_
  intro x hx
  change ‖(x:ℂ)‖ ≤ 1
  simpa using (show |x| ≤ 1 from hx)

theorem D_cont : Continuous D := by
  apply D_cont_of_unit
  have hd : ContinuousOn (fun x : ℝ => Real.log x * (polylog 2 x).re)
      {x | |x| ≤ 1} := by
    intro x hx
    rcases eq_or_ne x 0 with rfl|hne
    · exact real_dilog_zero.continuousWithinAt
    · exact (Real.continuousAt_log hne).continuousWithinAt.mul (real_polylog 2 (by decide) x hx)
  refine (((real_polylog 3 (by decide)).sub hd).sub
    (double_log.continuousOn.div_const 3)).congr ?_
  intro x hx
  change |x| ≤ 1 at hx
  rw [D_series x hx]
  rcases hx.eq_or_lt with h|h
  · have h0 : Real.log x = 0 := by rw [← Real.log_abs x,h,Real.log_one]
    simp [h0]
  · rw [polylog_one (by simpa using h),Complex.neg_re,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.log_ofReal_re]
    ring

end ZagierThree
#print axioms ZagierThree.D_zero
#print axioms ZagierThree.D_cont
