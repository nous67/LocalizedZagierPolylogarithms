import EulerUniform

/-! The weaker exponential bound still suffices at the draft's
discrepancy exp(-√L/8), uniformly over polynomially many tests. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

open Filter

def variance (L : ℝ) := exp (-(3 * √L / 4))
def tolerance (L : ℝ) := exp (-(√L / 8))

theorem domination (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, L^A ≤ exp (√L / 4) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0:ℝ) < 1 / 2)).const_mul_left A).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [h,eventually_gt_atTop 0] with L h₁ hl
  rw [← Real.sqrt_eq_rpow] at h₁
  simp only [rpow_one,norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at h₁
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_rpow hl,log_exp]
  exact (le_abs_self _).trans (h₁.trans_eq (by ring))

theorem capacity (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, 4 * X^A <
      exp (tolerance (log X)^2 / (8 * variance (log X))) := by
  filter_upwards [tendsto_log_atTop.eventually (domination 2),
    tendsto_log_atTop.eventually (eventually_gt_atTop (8*(A + log 4))),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with X hd ha hl hx
  let L := log X
  have hl' := zero_lt_one.trans_le hl
  have hh : tolerance L ^ 2 / (8 * variance L) = exp (√L/2)/8 := by
    unfold tolerance variance
    rw [← Real.exp_nat_mul, mul_comm 8, ← div_div,← exp_sub]
    norm_num
    congr 2
    ring
  change 4*X^A < exp (tolerance L^2 / (8 * variance L))
  rw [hh,← log_lt_log_iff (by positivity) (exp_pos _),
    log_mul (by norm_num) (by positivity),log_rpow hx,log_exp,lt_div_iff₀ (by norm_num)]
  have hh' : log 4 ≤ log 4 * log X := le_mul_of_one_le_right (log_nonneg (by norm_num)) hl
  have h₀ := mul_lt_mul_of_pos_right ha hl'
  refine lt_of_lt_of_le (b := L^2) (by dsimp only [L]; nlinarith) ?_
  rw [show L^2 = L^(2:ℝ) by norm_num]
  exact hd.trans (exp_le_exp.mpr (by linarith [sqrt_nonneg L]))

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.domination
#print axioms ArithmeticLocalization.Assignment.capacity
