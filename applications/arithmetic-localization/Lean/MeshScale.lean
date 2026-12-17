import TestBudget

/-! Explicit choice of mesh for any fixed polynomial in log X. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

open Filter

theorem exponential (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, L^k * tolerance L ≤ 1 := by
  filter_upwards [domination ((k*2:ℕ):ℝ),eventually_gt_atTop 0] with L h hl
  rw [Real.rpow_natCast,pow_mul] at h
  have he : exp (√L / 8)^2 = exp (√L / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← he] at h
  have hx := (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le
    (by decide : (2 : ℕ) ≠ 0)).mp h
  rw [tolerance,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact hx

theorem mesh_budget (d E A : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, 0 < N ∧
      4*(L^E/N) + ((N:ℝ)^d + 1) * tolerance L ≤ 5/L^A := by
  let B := (E+A+1)*d + 1
  filter_upwards [exponential (B+A),eventually_ge_atTop 2] with L h hl
  have h₀ : 0 < L := by linarith
  let N := ⌈L^(E+A)⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN : (N:ℝ) ≤ L^(E+A+1) :=
    (Nat.ceil_lt_add_one (show 0 ≤ L^(E+A) by positivity)).le.trans (plus_one hl le_rfl)
  have h₁ : (N:ℝ)^d+1 ≤ L^B := by
    apply plus_one hl
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hN d
  have h₂ : ((N:ℝ)^d+1) * tolerance L ≤ 1/L^A := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ tolerance L from (exp_pos _).le)) (by positivity)).trans ?_
    rw [mul_right_comm,← pow_add]
    exact h
  have h₃ : L^E/N ≤ 1/L^A := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact Nat.le_ceil _
  exact ⟨N,hn,(add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 4))
    h₂).trans_eq (by ring)⟩

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.mesh_budget
