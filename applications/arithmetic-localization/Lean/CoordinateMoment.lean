import ColorVariance

/-! A finite one-coordinate exponential estimate for §5. We use
the radius of the centered increment, sacrificing a factor four in
the exponent of Hoeffding's inequality. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

theorem mean_bounds {u v : C → ℝ} {b : ℝ} (h : ∀ c, |u c - v c| ≤ b) :
    |(𝔼 c, u c) - (𝔼 c, v c)| ≤ b := by
  rw [← expect_sub_distrib,abs_le]
  have l := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (h i)).1)
  have r := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (h i)).2)
  rw [Fintype.expect_const] at l r
  exact ⟨l,r⟩

theorem centered (f : C → ℝ) {b : ℝ} (h : ∀ i j, |f i - f j| ≤ b) (i : C) :
    |f i - 𝔼 j, f j| ≤ b := by
  simpa only [Fintype.expect_const] using mean_bounds (u := fun _ => f i) (h i)

theorem single (f : C → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |f i - f j| ≤ b)
    (t : ℝ) :
    (𝔼 i, exp (t * f i)) ≤ exp (t * (𝔼 i, f i)) * exp ((t*b)^2/2) := by
  let m := 𝔼 i, f i
  rcases hb.eq_or_lt with rfl|hb'
  · have he (i : C) : f i = m := sub_eq_zero.mp (abs_nonpos_iff.mp (centered f h i))
    change _ ≤ exp (t*m) * _
    simp only [he,Fintype.expect_const,mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,exp_zero,mul_one,le_refl]
  let u (i : C) := (f i-m) * b⁻¹
  have hz : (𝔼 i, u i) = 0 := by
    unfold u
    rw [← expect_mul,expect_sub_distrib,Fintype.expect_const,show (𝔼 i, f i) = m from rfl,
      sub_self, zero_mul]
  have h₁ (i : C) : |u i| ≤ 1 := by
    unfold u
    rw [← div_eq_mul_inv,abs_div,abs_of_pos hb',div_le_iff₀ hb',one_mul]
    exact centered f h i
  calc
    _ ≤ 𝔼 i, exp (t*m) * (cosh (t*b) + u i * sinh (t*b)) := by
      refine expect_le_expect fun i _ => ?_
      rw [show t*f i = t*m + u i * (t*b) by unfold u; field_simp; ring,exp_add]
      exact mul_le_mul_of_nonneg_left (exp_mul_le_cosh_add_mul_sinh (h₁ i) _) (exp_pos _).le
    _ = exp (t*m) * cosh (t*b) := by
      rw [← mul_expect,expect_add_distrib,Fintype.expect_const,← expect_mul,hz,zero_mul,add_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.single
