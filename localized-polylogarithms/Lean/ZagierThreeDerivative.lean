import ZagierThreeBasic
import SlicePolylog

/-!
# Differentiation of the real Zagier trilogarithm in the open unit interval

Taking real parts of the three complex derivatives suffices on both
sides of zero. The two dilogarithm contributions cancel in the corrected
period. The real logarithm in Lean equals the logarithm of the absolute
value even at negative arguments.
-/
noncomputable section
open Filter PeriodCriterion ZagierIntegral
open scoped Topology
namespace ZagierThree
set_option maxHeartbeats 2300000

private def R (m : ℕ) (x : ℝ) : ℝ := (polylog m (x:ℂ)).re

theorem D_series (x : ℝ) (hx : |x| ≤ 1) :
    D x = (polylog 3 (x:ℂ)).re - Real.log x * (polylog 2 (x:ℂ)).re +
      Real.log x ^ 2 / 3 * (polylog 1 (x:ℂ)).re := by
  have hb : bernoulli 2 = 1/6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide),bernoulli'_two]
  have hn : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  rw [D,globalPeriod_closed 3 hn]
  norm_num [zagier,component,Finset.sum_range_succ,correction_eq,hb,Real.log_abs,
    Nat.factorial,Complex.add_re,Complex.mul_re,pow_two]
  ring

private theorem first_value (x : ℝ) (hx : ‖(x:ℂ)‖ < 1) :
    R 1 x = -Real.log (1-x) := by
  rw [R,polylog_one hx,Complex.neg_re,Complex.log_re,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Real.log_abs]

private theorem first_deriv (x : ℝ) (hx : ‖(x:ℂ)‖ < 1) :
    HasDerivAt (R 1) (1-x)⁻¹ x := by
  have hd := (SlicePolylog.first hx).real_of_complex
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.ofReal_re] at hd
  exact hd

private theorem next_deriv (m : ℕ) (x : ℝ) (hx : ‖(x:ℂ)‖ < 1) (hn : x ≠ 0) :
    HasDerivAt (R (m+1)) (x⁻¹ * R m x) x := by
  have hd := (SlicePolylog.next m hx (Complex.ofReal_ne_zero.mpr hn)).real_of_complex
  rw [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hd
  exact hd

theorem deriv_D (x : ℝ) (hx : x ≠ 0) (hb : |x| < 1) :
    HasDerivAt D (Real.log |x| / 3 * (Real.log (1-x)/x + Real.log |x|/(1-x))) x := by
  have hn : ‖(x:ℂ)‖ < 1 := by simpa using hb
  have hl := Real.hasDerivAt_log hx
  have hd := ((next_deriv 2 x hn hx).sub (hl.mul (next_deriv 1 x hn hx))).add
    (((hl.pow 2).div_const 3).mul (first_deriv x hn))
  have he : D =ᶠ[𝓝 x] fun t => R 3 t - Real.log t * R 2 t +
      Real.log t ^ 2 / 3 * R 1 t := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hb] with t ht
    exact D_series t ht.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  convert hd using 1
  rw [Real.log_abs,first_value x hn,Pi.pow_apply]
  ring

end ZagierThree
#print axioms ZagierThree.D_series
#print axioms ZagierThree.deriv_D
