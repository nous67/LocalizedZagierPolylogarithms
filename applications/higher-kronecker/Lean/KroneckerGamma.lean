import Mathlib

/-! Gamma factors in the partial zeta functional equation. The
reciprocal Gamma function is entire, so its derivative at the
nonpositive integers can be computed by the shift identity. -/
open Complex
noncomputable section
namespace HigherKronecker.Analytic
set_option maxHeartbeats 1200000

theorem reciprocal (m : ℕ) : HasDerivAt (fun s : ℂ => (Gamma s)⁻¹)
    ((-1:ℂ)^m * (m.factorial:ℂ)) (-(m:ℂ)) := by
  have recu : (fun s : ℂ => (Gamma s)⁻¹) = fun s => s * (Gamma (s+1))⁻¹ :=
    funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  induction m with
  | zero =>
    have h := (hasDerivAt_id' (0:ℂ)).mul (((differentiable_one_div_Gamma (0+1)).hasDerivAt).comp
      (0:ℂ) ((hasDerivAt_id' _).add_const 1))
    rw [recu]
    simpa [Function.comp_def] using h
  | succ m ih =>
    have ht : -((m+1:ℕ):ℂ) + 1 = -(m:ℂ) := by push_cast; ring
    rw [← ht] at ih
    have h := (hasDerivAt_id' (-((m+1:ℕ):ℂ))).mul
      (ih.comp (-((m+1:ℕ):ℂ)) ((hasDerivAt_id' (-((m+1:ℕ):ℂ))).add_const (1:ℂ)))
    rw [recu]
    simp only [Function.comp_def,ht,Gamma_neg_nat_eq_zero,inv_zero,mul_zero,zero_add,mul_one] at h
    convert h using 1
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

/-- Recover the uncompleted function from a Mellin transform with its
constant multiplicity already divided out. -/
def uncomplete (M : ℂ → ℂ) (b : ℝ) (s : ℂ) :=
  M s * (b:ℂ) ^ (-s) * (Gamma s)⁻¹

theorem at_negative (M : ℂ → ℂ) {b : ℝ} (hb : 0 < b) (m : ℕ)
    (h : DifferentiableAt ℂ M (-(m:ℂ))) :
    uncomplete M b (-(m:ℂ)) = 0 ∧ deriv (uncomplete M b) (-(m:ℂ)) =
      M (-(m:ℂ)) * (b:ℂ)^m * ((-1:ℂ)^m * (m.factorial:ℂ)) := by
  refine ⟨by simp [uncomplete,Gamma_neg_nat_eq_zero],?_⟩
  have hd : DifferentiableAt ℂ (fun s : ℂ => (b:ℂ)^(-s)) (-(m:ℂ)) :=
    (differentiableAt_fun_id.neg).const_cpow (Or.inl (ofReal_ne_zero.mpr hb.ne'))
  have e := ((h.mul hd).hasDerivAt.mul (reciprocal m)).deriv
  simpa only [uncomplete,Pi.mul_apply,neg_neg,cpow_natCast,Gamma_neg_nat_eq_zero,inv_zero,
    mul_zero,zero_add] using e

theorem gamma_equation (M : ℂ → ℂ) {b : ℝ} (hb : 0 < b) (m : ℕ)
    (h : DifferentiableAt ℂ M (-(m:ℂ))) (hs : M (↑(m+1:ℕ)) = M (-(m:ℂ))) :
    uncomplete M b (↑(m+1:ℕ)) = ((-1:ℂ)^m * ((b:ℂ)⁻¹)^(2*m+1) / (m.factorial:ℂ)^2) *
      deriv (uncomplete M b) (-(m:ℂ)) := by
  rw [(at_negative M hb m h).2,uncomplete,hs,cpow_neg,cpow_natCast,Nat.cast_add,Nat.cast_one,
    Gamma_nat_eq_factorial,inv_pow,pow_succ,pow_succ,pow_mul',pow_two]
  have hb' := ofReal_ne_zero.mpr hb.ne'
  have hm : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have e : ((-1:ℂ)^m)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  field_simp
  linear_combination -M (-(m:ℂ)) * e

end HigherKronecker.Analytic
#print axioms HigherKronecker.Analytic.reciprocal
#print axioms HigherKronecker.Analytic.gamma_equation
