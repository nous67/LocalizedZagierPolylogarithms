import GoncharovTriDeriv
import GoncharovBWDeriv
import GoncharovBWFamily

/-!
# The complex three-term relation for the corrected trilogarithm

The reflected and fractional arguments both negate the Bloch–Wigner
dilogarithm. These terms cancel in the differential together with the
real logarithmic corrections. At the pole of the fractional argument,
inversion gives a continuous expression whose argument tends to zero.
-/
noncomputable section
open ZagierIntegral PeriodCriterion Filter
namespace GoncharovBW
set_option maxHeartbeats 2600000
set_option maxRecDepth 2900

theorem T_zero : globalPeriod 3 0 = 0 := by
  rw [T_formula (by simp : ‖(0:ℂ)‖ ≤ 1)]
  simp [polylog,term]

private theorem dT_three {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (h : ℂ) :
    dT z h + dT (1-z) (-h) + dT (-z/(1-z)) ((-1/(1-z)^2)*h) = 0 := by
  have hn := sub_ne_zero.mpr h1.symm
  have ht : 1 - -z/(1-z) = (1-z)⁻¹ := by field_simp; ring
  have hD : globalPeriod 2 (-z/(1-z)) = -globalPeriod 2 z := by
    have he := D_reflect (-z/(1-z))
    rw [ht,D_inv,D_reflect,neg_neg] at he
    rw [he,neg_neg]
  have ha : ((-1/(1-z)^2)*h) / (-z/(1-z)) = h/z - (-h/(1-z)) := by
    field_simp
    ring
  have hb : -((-1/(1-z)^2)*h) / (1 - -z/(1-z)) = -(-h/(1-z)) := by
    rw [ht]
    field_simp
  rw [dT_apply,dT_apply,dT_apply,ha,hb,hD,D_reflect,ht,sub_sub_cancel,neg_neg,
    norm_inv,Real.log_inv,norm_div,norm_neg,
    Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hn),
    Complex.sub_re,Complex.sub_im,Complex.neg_re]
  ring

private theorem three_deriv {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt (fun w => globalPeriod 3 w + globalPeriod 3 (1-w) +
      globalPeriod 3 (-w/(1-w))) (0 : ℂ →L[ℝ] ℝ) z := by
  have hn := sub_ne_zero.mpr h1.symm
  have hr : -z/(1-z) ≠ 1 := by
    intro he
    apply one_ne_zero (α := ℂ)
    have he' := (div_eq_iff hn).mp he
    linear_combination -he'
  have hu : HasDerivAt (fun w : ℂ => 1-w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hv : HasDerivAt (fun w : ℂ => -w) (-1) z := (hasDerivAt_id z).neg
  have hw : HasDerivAt (fun w : ℂ => -w/(1-w)) (-1/(1-z)^2) z := by
    have he : -1 * (1-z) - -z * -1 = -1 := by ring
    simpa only [he] using hv.fun_div hu hn
  have hB := (T_deriv hn (by simpa using hz)).comp z (real_deriv hu)
  have hC := (T_deriv (div_ne_zero (neg_ne_zero.mpr hz) hn) hr).comp z (real_deriv hw)
  have hd := ((T_deriv hz h1).add hB).add hC
  convert hd using 1
  ext1 h
  simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,lin_apply,neg_one_mul]
  exact (dT_three hz h1 h).symm

private theorem transformed_continuous :
    Continuous (fun z : ℂ => globalPeriod 3 (-z/(1-z))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 1
  · have he : (fun w : ℂ => globalPeriod 3 (-w/(1-w))) =
        (fun w => globalPeriod 3 ((1-w)/(-w))) := by
      funext w
      rw [← inv_div,T_inv]
    rw [he]
    exact continuous_T.continuousAt.comp
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id.neg (by simp [h]))
  · exact continuous_T.continuousAt.comp
      (continuousAt_id.neg.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (Ne.symm h)))

theorem T_three (x : ℂ) :
    globalPeriod 3 x + globalPeriod 3 (1-x) + globalPeriod 3 (-x/(1-x)) =
      globalPeriod 3 1 := by
  let f := fun z : ℂ => globalPeriod 3 z + globalPeriod 3 (1-z) + globalPeriod 3 (-z/(1-z))
  have hc : Continuous f :=
    (continuous_T.add (continuous_T.comp (continuous_const.sub continuous_id))).add
      transformed_continuous
  have hd : ∀ᶠ z in cofinite, HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z := by
    filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne 1] with z hz h1
    exact three_deriv hz h1
  exact (constant_cofinite hc hd x 0).trans (by simp [f,T_zero])

end GoncharovBW
#print axioms GoncharovBW.T_zero
#print axioms GoncharovBW.T_three
