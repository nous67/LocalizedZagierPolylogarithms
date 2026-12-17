import ManyTests

/-! Weighted prime coloring. A change in one prime costs at most
the corrected mass of all candidates divisible by that prime. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

open ColorVariance
variable {X : Type} [Fintype X] [DecidableEq C]

def incidence (S : X → Finset P) (w : X → ℝ) (p : P) :=
  ∑ x with p ∈ S x, w x

def statistic (S : X → Finset P) (i : C) (a : X → ℝ) (c : P → C) :=
  ∑ x, a x * multiplier i (S x) c

theorem unbiased (S : X → Finset P) (i : C) (a : X → ℝ) :
    (𝔼 c, statistic S i a c) = ∑ x, a x := by
  have hn : 0 < (Fintype.card (P → C) : ℝ) := by positivity
  unfold statistic
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff hn.ne']
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun x _ => by rw [← mul_sum,first_moment]

omit [Nonempty C] in
theorem multiplier_change {M : ℝ} (i : C) (s : Finset P)
    (h : (Fintype.card C : ℝ)^s.card ≤ M) (p : P)
    (u v : P → C) (he : ∀ j, j ≠ p → u j = v j) :
    |multiplier i s u - multiplier i s v| ≤ if p ∈ s then M else 0 := by
  have hm : 0 ≤ M := le_trans (by positivity) h
  rw [multiplier_eq,multiplier_eq]
  by_cases hp : p ∈ s
  · rw [if_pos hp]
    split_ifs <;> simp [abs_of_nonneg,hm,h]
  · have iff' : (∀ j ∈ s, u j = i) ↔ (∀ j ∈ s, v j = i) :=
      forall_congr' fun j => forall_congr' fun hj => by
        rw [he j (fun heq => hp (heq ▸ hj))]
    simp [iff',hp]

omit [Nonempty C] in
theorem change {M : ℝ} (S : X → Finset P) (i : C) (a w : X → ℝ)
    (ha : ∀ x, |a x| ≤ w x) (hm : ∀ x, (Fintype.card C : ℝ)^(S x).card ≤ M) :
    Changes (statistic S i a) (fun p => M * incidence S w p) := by
  intro p u v he
  simp only [statistic,incidence]
  rw [← sum_sub_distrib,sum_filter,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul (ha x) (multiplier_change i _ (hm x) p u v he)
    (abs_nonneg _) ((abs_nonneg _).trans (ha x))).trans_eq ?_
  split <;> ring

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.unbiased
#print axioms ArithmeticLocalization.Assignment.change
