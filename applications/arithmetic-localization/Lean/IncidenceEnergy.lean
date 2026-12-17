import ColorChanges

/-! Use an ℓ¹ bound and a maximum for the masses of multiples.
This avoids a prime-ideal tail estimate in the concentration argument. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

variable {X J : Type} [Fintype X] [Fintype J] {M D H V ε : ℝ}

theorem incidence_sum (S : X → Finset P) (w : X → ℝ) :
    ∑ p, incidence S w p = ∑ x, ((S x).card : ℝ) * w x := by
  unfold incidence
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem energy (S : X → Finset P) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, ((S x).card:ℝ) ≤ D)
    (hh : ∀ p, incidence S w p ≤ H) (hn : 0 ≤ H) (M : ℝ) :
    (∑ p, (M * incidence S w p)^2) ≤ M^2 * H * D * ∑ x, w x := by
  have h₀ (p : P) : 0 ≤ incidence S w p := sum_nonneg fun x _ => hw x
  calc
    _ ≤ ∑ p, M^2 * H * incidence S w p := by
      apply sum_le_sum
      intro p _
      rw [mul_pow,sq (incidence _ _ _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh p) (h₀ p)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,incidence_sum,mul_assoc _ D]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hs x) (hw x)

open ColorVariance
variable [DecidableEq C]

theorem real_tests (S : X → Finset P) (w : X → ℝ) (i : J → C) (a : J → X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, ((S x).card:ℝ) ≤ D)
    (hh : ∀ p, incidence S w p ≤ H) (hn : 0 ≤ H)
    (hm : ∀ x, (Fintype.card C : ℝ)^(S x).card ≤ M) (hm' : 0 ≤ M)
    (hv : M^2 * H * D * ∑ x, w x ≤ V) (hp : 0 < V)
    (ha : ∀ j x, |a j x| ≤ w x) (he : 0 < ε)
    (hN : 2 * (Fintype.card J : ℝ) < exp (ε^2/(2*V))) :
    ∃ c, ∀ j, |statistic S (i j) (a j) c - ∑ x, a j x| < ε := by
  have hb (p : P) : 0 ≤ M * incidence S w p :=
    mul_nonneg hm' (sum_nonneg fun x _ => hw x)
  obtain ⟨c,hc⟩ := select (fun j => statistic S (i j) (a j)) hb
    (fun j => Assignment.change S (i j) (a j) w (ha j) hm) ((energy S w hw hs hh hn M).trans hv)
    hp he hN
  exact ⟨c,fun j => by simpa only [unbiased] using hc j⟩

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.energy
#print axioms ArithmeticLocalization.Assignment.real_tests
