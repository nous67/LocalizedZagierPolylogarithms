import PrepareLaws

/-! Compare the two unnormalized measures against a character
times a test approximated by a step function. Sum over cells first. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ} {c : Palette F X → C} {a : ℝ}

variable {J : Type} [Fintype J] {δ : ℝ}

def twisted (χ : Character F X) (f : S → ℂ) (x : S) := f x * character χ x.val

def piece (j : S → J) (k : J) := univ.filter fun x => j x = k

theorem step_eval (v : S → ℝ) (χ : Character F X) (j : S → J) (u : J → ℂ) :
    eval v (twisted χ (u ∘ j)) = ∑ k, u k * eval v (test (piece j k) χ) := by
  have he (x : S) : (v x : ℂ) * twisted χ (u ∘ j) x =
      ∑ k, u k * ((v x : ℂ) * test (piece j k) χ x) := by
    simp [twisted,test,piece,mul_ite,mul_left_comm]
  unfold eval
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem step_error (v : S → ℝ) (hn : ∀ x, 0 ≤ v x) (hm : ∑ x, v x ≤ 2)
    (χ : Character F X) (f t : S → ℂ) (hd : 0 ≤ δ) (hf : ∀ x, ‖f x-t x‖ ≤ δ) :
    ‖eval v (twisted χ f) - eval v (twisted χ t)‖ ≤ 2*δ := by
  unfold eval
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hd)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sub,twisted,twisted,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hn x),norm_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _)
    (character_le _ _)).trans (hf x)) (hn x)

omit [Nonempty C] in
theorem Accurate.step (h : Accurate g m w X c) (i : C)
    (χ : Character F (X^m)) (j : S → J) (u : J → ℂ)
    (hj : ∀ k, IsBox g (piece j k)) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ‖eval (corrected w c i) (twisted χ (u ∘ j)) - eval w (twisted χ (u ∘ j))‖ ≤
      Fintype.card J * tolerance (log X) := by
  rw [step_eval,step_eval,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (tolerance (log X)) ?_).trans_eq (by rw [nsmul_eq_mul,card_univ])
  intro k _
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu k)).trans (h i _ (hj k) χ).le

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.step_eval
#print axioms ArithmeticLocalization.Assignment.step_error
#print axioms ArithmeticLocalization.Assignment.Accurate.step
