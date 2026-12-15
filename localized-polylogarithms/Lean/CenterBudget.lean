import Mathlib

/-!
# Error budget for the finite center model

The truncation error is paid before replacing the three archimedean
means. Consequently the constant on their errors involves only the
full singular factor.
-/

noncomputable section
open Filter Real
namespace CenterBudget

private theorem pair {x y u v : ℂ} (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*y - u*v‖ ≤ ‖x-u‖ + ‖y-v‖ := by
  rw [show x*y - u*v = (x-u)*y + u*(y-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hy)
    (mul_le_of_le_one_left (norm_nonneg _) hu)

private theorem product {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖x*y*z‖ ≤ 1 := by
  rw [norm_mul, norm_mul]
  exact mul_le_one₀ (mul_le_one₀ hx (norm_nonneg _) hy) (norm_nonneg _) hz

theorem bound {S A B x y z u v w : ℂ} {ε η : ℝ}
    (hA : ‖S - (x*y*z)*A‖ ≤ ε) (ht : ‖B-A‖ ≤ η)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h1 : ‖x-u‖ ≤ ε) (h2 : ‖y-v‖ ≤ ε) (h3 : ‖z-w‖ ≤ ε) :
    ‖S - (u*v*w)*B‖ ≤ ε + η + 3*ε*‖B‖ := by
  have hdiff : ‖x*y*z - u*v*w‖ ≤ min (3*ε) 2 := by
    refine le_min ?_ ((norm_sub_le _ _).trans ((add_le_add (product hx hy hz)
      (product hu hv hw)).trans (by norm_num)))
    rw [norm_sub_rev]
    refine (pair (by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy) hw).trans ?_
    refine (add_le_add (pair (x := u) hx hv) le_rfl).trans ?_
    rw [norm_sub_rev u, norm_sub_rev v, norm_sub_rev w]
    linarith only [h1,h2,h3]
  have hcut : ‖(x*y*z)*A - (x*y*z)*B‖ ≤ η := by
    rw [← mul_sub, norm_mul, norm_sub_rev A]
    exact (mul_le_of_le_one_left (norm_nonneg _) (product hx hy hz)).trans ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*y*z*B) _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (x*y*z*A) _).trans (add_le_add hA hcut)) ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hdiff.trans (min_le_left _ _)) (norm_nonneg _)

theorem decay (p b M N : ℝ) (hp : 0 ≤ p) (hb : 2*(p+1) ≤ b)
    (hm : 0 ≤ M) (hn : 0 ≤ N) :
    ∀ᶠ t : ℕ in atTop,
      exp (-(p+1)*t) + M / Real.sqrt (exp (b*t)) + 3*exp (-(p+1)*t)*N ≤ exp (-p*t) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((p+1)*(M + 3*N)))] with t hsize
  have ht : M+3*N ≤ (t:ℝ) := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hp : 1 ≤ p+1) (show 0 ≤ M+3*N by positivity) |>.trans hsize)
      |> (fun h => (one_mul _).symm.le.trans h)
  have hs : exp ((p+1)*t) ≤ Real.sqrt (exp (b*t)) := by
    rw [← Real.exp_half, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) t)]
  have hm' : M / Real.sqrt (exp (b*t)) ≤ M * exp (-(p+1)*t) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hm (exp_pos _) hs
  have hc : 1+M+3*N ≤ exp t :=
    (show 1+M+3*N ≤ (t:ℝ)+1 by linarith only [show M+3*N ≤ (t:ℝ) from ht]).trans
      (add_one_le_exp _)
  refine (add_le_add (add_le_add le_rfl hm') le_rfl).trans ?_
  calc
    _ = (1+M+3*N) * exp (-(p+1)*t) := by ring
    _ ≤ exp t * exp (-(p+1)*t) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end CenterBudget
#print axioms CenterBudget.bound
#print axioms CenterBudget.decay
