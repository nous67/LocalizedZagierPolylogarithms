import AssignmentMoment

/-! Simultaneous control by averaging the sum of exponential
penalties. The same assignment works for every test in the family. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

variable {f : (P → C) → ℝ} {b : P → ℝ} {V ε : ℝ}

theorem absolute_moment (t : ℝ) (hb : ∀ i, 0 ≤ b i) (hf : Changes f b)
    (hv : ∑ i, (b i)^2 ≤ V) :
    (𝔼 x, exp (t*|f x - 𝔼 y, f y|)) ≤ 2 * exp (t^2/2 * V) := by
  have aux (u : ℝ) : (𝔼 x, exp (u*(f x - 𝔼 y, f y))) ≤ exp (u^2/2 * V) :=
    (centered_moment u hb hf).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by positivity)))
  have he (z : ℝ) : exp (t*|z|) ≤ exp (t*z) + exp ((-t)*z) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hz,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  refine (expect_le_expect (fun x _ => he (f x - 𝔼 y, f y))).trans ?_
  rw [expect_add_distrib,two_mul]
  exact add_le_add (aux t) (by simpa only [neg_sq] using aux (-t))

theorem select {J : Type} [Fintype J] (g : J → (P → C) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hg : ∀ j, Changes (g j) b) (hv : ∑ i, (b i)^2 ≤ V)
    (hp : 0 < V) (he : 0 < ε) (hN : 2 * (Fintype.card J : ℝ) < exp (ε^2/(2*V))) :
    ∃ x, ∀ j, |g j x - 𝔼 y, g j y| < ε := by
  let t := ε/V
  have ht : 0 < t := div_pos he hp
  let penalty (x : P → C) (j : J) := exp (t * |g j x - 𝔼 y, g j y|)
  have h : (𝔼 x, ∑ j, penalty x j) < exp (t*ε) := by
    rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun j _ => absolute_moment t hb (hg j) hv)).trans_lt ?_
    rw [card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℝ)]
    refine (mul_lt_mul_of_pos_right hN (exp_pos _)).trans_eq ?_
    rw [← exp_add]
    congr 1
    unfold t
    field_simp
    ring
  by_contra! hn
  have hh : (𝔼 _x : P → C, exp (t*ε)) ≤ 𝔼 x, ∑ j, penalty x j := by
    apply expect_le_expect
    intro x _
    obtain ⟨j,hj⟩ := hn x
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj ht.le)).trans
      (single_le_sum (f := penalty x) (fun _ _ => (exp_pos _).le) (mem_univ j))
  rw [Fintype.expect_const] at hh
  exact h.not_ge hh

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.select
