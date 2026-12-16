import CommonSolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The polynomial height exponent in §3. Absorb the fixed constants
and the subpower factor into one extra power of X. -/
open Filter Real
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

def size (X : ℕ) : ℝ := (X:ℝ) * exp (log (X:ℝ) ^ (7/10 : ℝ))

def exponent (n r : ℕ) := n * (n+1) + 1 + r + 1

theorem sublinear (c : ℝ) (r : ℕ) :
    ∀ᶠ t : ℝ in atTop, c + r * t ^ (7/10 : ℝ) ≤ t := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/10)).const_mul (r:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_ge_atTop (2*c),eventually_gt_atTop (0:ℝ)] with t ht hc ht'
  change (r:ℝ) * t ^ (-(3/10 : ℝ)) < 1/2 at ht
  rw [show (7/10:ℝ) = -(3/10) + 1 by norm_num,Real.rpow_add ht',Real.rpow_one]
  linarith [mul_lt_mul_of_pos_right ht ht']

theorem eventual_size (C : ℝ) (hC : 0 < C) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * size X ^ r ≤ (X:ℝ) ^ (r+1) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (sublinear (log C) r)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with X he hx
  have hx' : 0 < (X:ℝ) := by positivity
  have h' : C * exp (log (X:ℝ) ^ (7/10:ℝ)) ^ r ≤ (X:ℝ) := by
    have h'' := Real.exp_le_exp.mpr he
    simpa only [Function.comp_apply,Real.exp_add,Real.exp_nat_mul,Real.exp_log hC,
      Real.exp_log hx'] using h''
  rw [size,mul_pow,pow_succ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

theorem height_cap (B n r : ℕ) (hB : 0 < B) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * size X ^ r →
      B^(n+1) * scale X n * m ≤ X ^ exponent n r := by
  filter_upwards [eventual_size ((B:ℝ)^(n+1) * C) (by positivity) r] with X he
  intro m hm
  have h : (B:ℝ)^(n+1) * (m:ℝ) ≤ (X:ℝ)^(r+1) :=
    (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (B:ℝ)^(n+1))).trans
      (by rw [← mul_assoc]; exact he)
  have h' : B^(n+1) * m ≤ X^(r+1) := by exact_mod_cast h
  rw [exponent,add_assoc _ r 1,pow_add X _ (r+1),mul_comm _ (scale X n),mul_assoc]
  exact Nat.mul_le_mul_left _ h'

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.eventual_size
#print axioms CommonPrimeCutoff.Padding.height_cap
