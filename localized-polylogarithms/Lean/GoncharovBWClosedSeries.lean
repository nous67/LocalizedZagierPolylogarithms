import GoncharovBWClosedBasic
import SlicePolylog

/-!
# The dilogarithm derivative up to the unit circle

The defining series is analytic in the open disk and continuous on
the closed disk. Its real derivative on the open disk tends to complex
multiplication by −log(1−z)/z at every boundary point except 1.
-/
noncomputable section
open Filter Metric PeriodCriterion ZagierIntegral
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 1800000

def lin (c : ℂ) : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ

@[simp] theorem lin_apply (c h : ℂ) : lin c h = c * h := rfl

theorem real_deriv {f : ℂ → ℂ} {z c : ℂ} (h : HasDerivAt f c z) :
    HasFDerivAt f (lin c) z := by
  convert h.hasFDerivAt.restrictScalars ℝ using 1
  ext1 u
  change c * u = u * c
  exact mul_comm _ _

theorem slit {z : ℂ} (h1 : z ≠ 1) (hb : ‖z‖ ≤ 1) : 1-z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.one_re,
    Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero]
  by_cases hi : z.im = 0
  · left
    exact sub_pos.mpr (lt_of_le_of_ne ((Complex.re_le_norm z).trans hb)
      (fun h => h1 (Complex.ext h hi)))
  · exact Or.inr hi

theorem polylog_closed {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (hb : ‖z‖ ≤ 1) :
    HasFDerivWithinAt (polylog 2) (lin (z⁻¹ * -Complex.log (1-z))) {w : ℂ | ‖w‖ ≤ 1} z := by
  have he : closure (ball (0:ℂ) 1) = {w : ℂ | ‖w‖ ≤ 1} := by
    rw [closure_ball _ one_ne_zero]
    ext w
    simp [Metric.mem_closedBall]
  rw [← he]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv ?_ (convex_ball _ _) isOpen_ball ?_ ?_
  · intro w hw
    exact ((polylog_analytic 2 (mem_ball_zero_iff.mp hw)).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · intro w hw
    rw [he] at hw
    exact (polylog_continuous_closed (by decide : 1 < 2) w hw).mono
      (fun _ hu => (mem_ball_zero_iff.mp hu).le)
  · have hc : ContinuousAt (fun w : ℂ => lin (w⁻¹ * -Complex.log (1-w))) z := by
      have hl : ContinuousAt (fun w : ℂ => Complex.log (1-w)) z :=
        ((Complex.hasDerivAt_log (slit h1 hb)).continuousAt).comp
          (f := fun w : ℂ => 1-w) (continuousAt_const.sub continuousAt_id)
      have hic : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_id.inv₀ hz
      exact (hic.mul hl.neg).smul continuousAt_const
    apply hc.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds] with w hw hw'
    have hs := mem_ball_zero_iff.mp hw
    have hd := SlicePolylog.next 1 hs hw'
    rw [polylog_one hs] at hd
    exact (real_deriv hd).fderiv.symm

end GoncharovBW
#print axioms GoncharovBW.real_deriv
#print axioms GoncharovBW.polylog_closed
