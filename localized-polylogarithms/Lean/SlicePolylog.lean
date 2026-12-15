import PeriodRegularityDeriv

/-!
# Differential identities for the actual local series

All polylogarithms below are the terms used by the period criterion.
The first weight has a rational derivative throughout the open disk.
The recursive derivative formula is used away from zero.
-/
noncomputable section
open PeriodCriterion Filter
open scoped Topology
namespace SlicePolylog
set_option maxHeartbeats 1100000

variable {z : ℂ}

theorem analytic (m : ℕ) (hz : ‖z‖ < 1) : AnalyticAt ℂ (polylog m) z :=
  polylog_analytic m hz

theorem log_analytic (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z := analyticAt_clog hz

theorem log (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hz

theorem one_sub_slit (hz : ‖z‖ < 1) : 1-z ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

theorem first (hz : ‖z‖ < 1) : HasDerivAt (polylog 1) (1-z)⁻¹ z := by
  have hd : HasDerivAt (fun w : ℂ => -Complex.log (1-w)) (1-z)⁻¹ z := by
    simpa only [neg_div, neg_neg, one_div] using (((hasDerivAt_id' z).const_sub 1).clog (one_sub_slit hz)).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact polylog_one hw

theorem «next» (m : ℕ) (hz : ‖z‖ < 1) (hn : z ≠ 0) :
    HasDerivAt (polylog (m+1)) (z⁻¹ * polylog m z) z := by
  have hd := (analytic (m+1) hz).differentiableAt.hasDerivAt
  rw [polylog_deriv m hn hz,div_eq_inv_mul] at hd
  exact hd

end SlicePolylog

#print axioms SlicePolylog.analytic
#print axioms SlicePolylog.log_analytic
#print axioms SlicePolylog.log
#print axioms SlicePolylog.first
#print axioms SlicePolylog.next
