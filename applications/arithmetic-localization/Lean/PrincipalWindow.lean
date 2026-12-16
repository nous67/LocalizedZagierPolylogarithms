import ReservedDecay

/-! The principal contribution in (34). Only the part bounded using the
error in the one-position transform is charged to the mean squares. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.Reserved
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset I}

variable {a b : I → X → ℂ} {D : ℝ}


variable {J : Type*} [Fintype J]

omit [MeasurableSpace X] in
theorem split_factors {g δ : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ δ)
    (r : J → ℂ) (h : ∀ j, ‖r j‖ ≤ g + δ) :
    (∏ j, ‖r j‖) ≤ (2 * g) ^ Fintype.card J + (2 * δ) ^ Fintype.card J := by
  rcases le_total δ g with h₁|h₁
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simpa using prod_le_prod (s := (univ : Finset J)) (fun _ _ => norm_nonneg _)
      (fun j _ => (h j).trans (show g + δ ≤ 2 * g by linarith))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    simpa using prod_le_prod (s := (univ : Finset J)) (fun _ _ => norm_nonneg _)
      (fun j _ => (h j).trans (show g + δ ≤ 2 * δ by linarith))

theorem principal {u v : Unit → X → ℂ} (W : Windows μ {()} u v D)
    (m : ℂ) (K : X → ℂ) (r : J → X → ℂ)
    (hi : Integrable (fun x => K x * (u () x * v () x) * ∏ j, r j x) μ)
    (inv : m = ∫ x, K x * (u () x * v () x) * ∏ j, r j x ∂μ)
    {M δ : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (central : ∀ x ∈ W.U 0, ‖K x‖ ≤ M)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hg' : Integrable (fun x => (2 * g x)^Fintype.card J) μ)
    (small : ∀ j, ∀ x ∈ W.U 0, ‖r j x‖ ≤ g x + δ)
    (pair : ∀ x ∈ W.U 0, ‖u () x * v () x‖ ≤ 1)
    (unit : ∀ j x, ‖r j x‖ ≤ 1)
    (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (tail : ∀ k ≠ 0, ∀ x ∈ W.U k, ‖K x‖ ≤ M * t k) :
    ‖m‖ ≤ M * (∫ x, (2 * g x)^Fintype.card J ∂μ) +
      M * ((2 * δ)^Fintype.card J + ∑' k, t k) * D := by
  let d := fun k : ℕ => M * ((if k = 0 then (2 * δ)^Fintype.card J else 0) + t k)
  have hd' : HasSum d (M * ((2 * δ)^Fintype.card J + ∑' k, t k)) :=
    ((hasSum_ite_eq (0:ℕ) ((2 * δ)^Fintype.card J)).add hs.hasSum).mul_left M
  have hp (k) : 0 ≤ d k := by
    unfold d
    split_ifs <;> exact mul_nonneg hm (add_nonneg (by positivity) (ht k))
  let f := fun x => K x * (u () x * v () x) * ∏ j, r j x
  rw [← hd'.tsum_eq, ← integral_const_mul, ← sum_singleton (f := fun _ : Unit => ‖m‖) ()]
  refine sum_moments W (fun _ => m) (fun _ => f) (fun _ _ => hi)
    (fun _ _ => inv) _ (hg'.const_mul M) d hp hd'.summable ?_
  intro k x hx
  have h₀ : 0 ≤ M * (2 * g x)^Fintype.card J :=
    mul_nonneg hm (pow_nonneg (by linarith [hg x]) _)
  simp only [sum_singleton, f]
  rw [norm_mul, norm_mul, norm_prod, mul_right_comm]
  by_cases hk : k = 0
  · subst k
    have h := split_factors (hg x) hd (fun j => r j x) (fun j => small j x hx)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (central x hx) h
      (prod_nonneg fun _ _ => norm_nonneg _) hm) (norm_nonneg _)).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (mul_le_of_le_one_right h₀ (pair x hx))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simp only [if_true]; exact le_add_of_nonneg_right (ht 0)) hm) (norm_nonneg _))
  · have h : (∏ j, ‖r j x‖) ≤ 1 :=
      prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => unit j x)
    refine le_trans ?_ (le_add_of_nonneg_left h₀)
    simp only [d, if_neg hk, zero_add]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans (tail k hk x hx)) (norm_nonneg _)

end ArithmeticLocalization.Reserved
#print axioms ArithmeticLocalization.Reserved.principal
