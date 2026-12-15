import SlicePolylog

/-!
# The removable singularity in the derivative recursion at zero

Differentiate the identity with the prefactor z at zero. This propagates
the value of the derivative from weight one to every positive weight.
-/

noncomputable section
open PeriodCriterion Filter
open scoped Topology
namespace SlicePolylog
set_option maxHeartbeats 1200000

theorem at_zero (m : ℕ) : HasDerivAt (polylog (m+1)) 1 0 := by
  have h0 : ‖(0:ℂ)‖ < 1 := by simp
  induction m with
  | zero => simpa using first h0
  | succ m ih =>
    have hu := analytic (m+1+1) h0
    have hd := (hasDerivAt_id' (0:ℂ)).mul hu.deriv.differentiableAt.hasDerivAt
    have he : polylog (m+1) =ᶠ[𝓝 (0:ℂ)] (fun z => z * deriv (polylog (m+1+1)) z) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h0] with z hz
      exact (polylog_deriv_mul _ hz).symm
    have hv : deriv (polylog (m+1+1)) 0 = 1 := by
      simpa using (hd.congr_of_eventuallyEq he).unique ih
    exact hv ▸ hu.differentiableAt.hasDerivAt

theorem disk (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (polylog (m+1)) (if z = 0 then 1 else z⁻¹ * polylog m z) z := by
  split
  · subst z
    exact at_zero m
  · exact SlicePolylog.next m hz ‹_›

end SlicePolylog
#print axioms SlicePolylog.at_zero
#print axioms SlicePolylog.disk
