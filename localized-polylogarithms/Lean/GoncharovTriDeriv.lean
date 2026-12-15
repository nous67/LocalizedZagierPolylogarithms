import GoncharovTriDerivClosed
import GoncharovTriDerivInv

/-!
# Global continuity and the real derivative of the trilogarithm

At zero each logarithmic power is accompanied by an analytic factor
vanishing there. Reflection handles the remaining term at one. The
matching differentials on the two closed charts give the derivative
away from these two points.
-/
noncomputable section
open Filter PeriodCriterion ZagierIntegral
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 1900000

theorem T_deriv {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt (globalPeriod 3) (dT z) z :=
  T_deriv_of T_closed hz h1

private theorem logPowComplex (k : ℕ) :
    ContinuousAt (fun z : ℂ => ((Real.log ‖z‖ ^ k : ℝ) : ℂ) * z) 0 := by
  rw [continuousAt_iff_punctured_nhds,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
    (by norm_num : (-1:ℝ) < 0)).tendsto_div_nhds_zero
  simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_neg_one,div_inv_eq_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow] using
    h.comp (tendsto_norm_nhdsNE_zero (E := ℂ))

private theorem logPow_re (k : ℕ) (g : ℂ → ℂ)
    (hg : DifferentiableAt ℂ g 0) (h0 : g 0 = 0) :
    ContinuousAt (fun z : ℂ => Real.log ‖z‖ ^ k * (g z).re) 0 := by
  have hd (z : ℂ) : z * dslope g 0 z = g z := by
    simpa only [sub_zero,h0,smul_eq_mul] using sub_smul_dslope g 0 z
  have hc : ContinuousAt (fun z : ℂ => ((Real.log ‖z‖ ^ k : ℝ) : ℂ) * g z) 0 := by
    simpa only [mul_assoc,hd] using
      (logPowComplex k).mul (continuousAt_dslope_same.mpr hg)
  simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using Complex.continuous_re.continuousAt.comp hc

private theorem log_product (k : ℕ) :
    ContinuousAt (fun z : ℂ => Real.log ‖z‖ ^ k * Real.log ‖1-z‖) 0 := by
  have hg : DifferentiableAt ℂ (fun z : ℂ => Complex.log (1-z)) 0 :=
    (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).clog (by simp)
  simpa only [Complex.log_re] using logPow_re k _ hg (by simp)

private theorem T_logarithms :
    Continuous (fun z : ℂ => 1/3 * Real.log ‖z‖ ^ 2 * Real.log ‖1-z‖) := by
  simp only [mul_assoc]
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl|hz
  · exact log_product 2
  rcases eq_or_ne z 1 with rfl|h1
  · have h : ContinuousAt (fun z : ℂ => Real.log ‖z‖ * Real.log ‖1-z‖) (1-1) := by
      simpa using log_product 1
    have ht : ContinuousAt (fun z : ℂ => Real.log ‖z‖ * Real.log ‖1-z‖) 1 := by
      simpa only [Function.comp_def,sub_sub_cancel,mul_comm] using
        h.comp (x := 1) (show ContinuousAt (fun z : ℂ => 1-z) 1 by fun_prop)
    rw [show (fun z : ℂ => Real.log ‖z‖ ^ 2 * Real.log ‖1-z‖) =
      (fun z : ℂ => Real.log ‖z‖ * (Real.log ‖z‖ * Real.log ‖1-z‖)) by
        funext w; rw [sq,mul_assoc]]
    exact (show ContinuousAt (fun z : ℂ => Real.log ‖z‖) 1 by
      fun_prop (disch := norm_num)).mul ht
  · have hn := sub_ne_zero.mpr h1.symm
    fun_prop (disch := simp [hz,hn])

theorem continuous_T : Continuous (globalPeriod 3) := by
  have hd : ContinuousOn (globalPeriod 3) {z : ℂ | ‖z‖ ≤ 1} := by
    have h3 := Complex.continuous_re.comp_continuousOn'
      (polylog_continuous_closed (by decide : 1 < 3))
    have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z‖ * (polylog 2 z).re)
        {z : ℂ | ‖z‖ ≤ 1} := by
      intro z hz
      rcases eq_or_ne z 0 with rfl|h0
      · have ha := (polylog_analytic 2 (z := 0) (by simp)).differentiableAt
        simpa only [pow_one] using
          (logPow_re 1 _ ha (by simp [polylog,term])).continuousWithinAt
      · exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr h0)).comp
          continuous_norm.continuousAt).continuousWithinAt.mul
          ((Complex.continuous_re.comp_continuousOn'
            (polylog_continuous_closed (by decide : 1 < 2))) z hz)
    exact ((h3.sub h2).sub T_logarithms.continuousOn).congr fun _ hz => T_formula hz
  have hu : ContinuousOn (globalPeriod 3) {z : ℂ | 1 ≤ ‖z‖} := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z | 1 ≤ ‖z‖} :=
      continuousOn_id.inv₀ (fun z hz => norm_pos_iff.mp (zero_lt_one.trans_le hz))
    refine (hd.comp' hi ?_).congr fun z _ => (T_inv z).symm
    intro z hz
    change ‖z⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have he : {z : ℂ | ‖z‖ ≤ 1} ∪ {z | 1 ≤ ‖z‖} = Set.univ :=
    Set.eq_univ_of_forall fun z => le_total ‖z‖ 1
  rw [← continuousOn_univ,← he]
  exact hd.union_of_isClosed hu (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)

end GoncharovBW
#print axioms GoncharovBW.T_deriv
#print axioms GoncharovBW.continuous_T
