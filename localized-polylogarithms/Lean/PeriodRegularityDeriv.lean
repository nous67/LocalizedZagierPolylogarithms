import PeriodRegularity

/-!
# The differential system on the open unit disk

We differentiate the same series as in the period criterion. The identity
with a prefactor z holds even at zero. This supplies the analytic recursion
used by the local independence argument.
-/
noncomputable section
open Metric Filter
namespace PeriodCriterion
set_option maxHeartbeats 1000000

theorem polylog_one {z : ℂ} (hz : ‖z‖ < 1) :
    polylog 1 z = -Complex.log (1-z) := by
  apply (hasSum_polylog 1 hz).unique
  unfold term
  simpa using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)

theorem term_deriv_mul (k n : ℕ) (z : ℂ) :
    z * deriv (fun w => term (k+1) w n) z = term k z n := by
  have h : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  unfold term
  rw [deriv_div_const, deriv_pow_field, Nat.add_sub_cancel, pow_succ, pow_succ]
  field_simp

theorem polylog_deriv_mul (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (polylog (k+1)) z = polylog k z := by
  obtain ⟨r,hr,h₁⟩ := exists_between hz
  have hp : 0 ≤ r := (norm_nonneg _).trans hr.le
  have hs := (summable_geometric_of_lt_one hp h₁).mul_right r
  have hh : HasSum (fun n => deriv (fun w => term (k+1) w n) z)
      (deriv (polylog (k+1)) z) := by
    refine Complex.hasSum_deriv_of_summable_norm
      (U := ball (0:ℂ) r) (F := fun n w => term (k+1) w n) hs ?_ isOpen_ball ?_
        (by simpa [mem_ball] using hr)
    · intro n
      unfold term
      fun_prop
    · intro n w hw
      rw [mem_ball, dist_zero_right] at hw
      simp only [term, norm_div, norm_pow, Complex.norm_natCast, ← pow_succ]
      exact (div_le_self (by positivity) (one_le_pow₀ (by simp))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
  exact ((hh.mul_left z).congr_fun (fun n => (term_deriv_mul k n z).symm)).unique
    (hasSum_polylog k hz)

theorem polylog_deriv (k : ℕ) {z : ℂ} (hne : z ≠ 0) (hz : ‖z‖ < 1) :
    deriv (polylog (k+1)) z = polylog k z / z :=
  (eq_div_iff hne).mpr ((mul_comm _ _).trans (polylog_deriv_mul k hz))

end PeriodCriterion

#print axioms PeriodCriterion.polylog_one
#print axioms PeriodCriterion.term_deriv_mul
#print axioms PeriodCriterion.polylog_deriv_mul
#print axioms PeriodCriterion.polylog_deriv
