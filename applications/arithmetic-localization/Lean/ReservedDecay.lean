import ReservedGroups

/-! Nonprincipal moments. The small factors are used only in the central
window. On every outer window the decay of the Fourier kernel alone
pays for the two reserved mean squares. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.Reserved
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset I}

variable {a b : I → X → ℂ} {D : ℝ}

theorem products {J : Type*} [Fintype J] (W : Windows μ s a b D)
    (m : I → ℂ) (K : X → ℂ) (r : I → J → X → ℂ)
    (hi : ∀ i ∈ s, Integrable (fun x => K x * (a i x * b i x) * ∏ j, r i j x) μ)
    (inv : ∀ i ∈ s, m i = ∫ x, K x * (a i x * b i x) * ∏ j, r i j x ∂μ)
    {M δ : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (central : ∀ x ∈ W.U 0, ‖K x‖ ≤ M)
    (small : ∀ i ∈ s, ∀ j, ∀ x ∈ W.U 0, ‖r i j x‖ ≤ δ)
    (unit : ∀ i ∈ s, ∀ j x, ‖r i j x‖ ≤ 1)
    (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (tail : ∀ k ≠ 0, ∀ x ∈ W.U k, ‖K x‖ ≤ M * t k) :
    (∑ i ∈ s, ‖m i‖) ≤ M * (δ ^ Fintype.card J + ∑' k, t k) * D := by
  let d := fun k : ℕ => M * ((if k = 0 then δ ^ Fintype.card J else 0) + t k)
  have ht' : HasSum d (M * (δ ^ Fintype.card J + ∑' k, t k)) :=
    ((hasSum_ite_eq (0:ℕ) (δ ^ Fintype.card J)).add hs.hasSum).mul_left M
  have hp (k) : 0 ≤ d k := by
    unfold d
    split_ifs <;> exact mul_nonneg hm (add_nonneg (by positivity) (ht k))
  have h : (∫ _ : X, (0 : ℝ) ∂μ) + (∑' k, d k) * D =
      M * (δ ^ Fintype.card J + ∑' k, t k) * D := by rw [integral_zero, zero_add, ht'.tsum_eq]
  rw [← h]
  refine sum_moments W m _ hi inv (fun _ => 0) (integrable_zero _ _ _) d hp ht'.summable ?_
  intro k x hx
  rw [zero_add, mul_sum]
  refine sum_le_sum fun i hmem => ?_
  rw [norm_mul, norm_mul, norm_prod, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hk : k = 0
  · subst k
    have e : (∏ j, ‖r i j x‖) ≤ δ ^ Fintype.card J := by
      simpa using prod_le_prod (s := (univ : Finset J)) (fun _ _ => norm_nonneg _)
        (fun j _ => small i hmem j x hx)
    simp only [d, if_true]
    exact mul_le_mul (central x hx) (e.trans (le_add_of_nonneg_right (ht _)))
      (prod_nonneg fun _ _ => norm_nonneg _) hm
  · have e : (∏ j, ‖r i j x‖) ≤ 1 :=
      prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => unit i hmem j x)
    simp only [d, if_neg hk, zero_add]
    exact (mul_le_of_le_one_right (norm_nonneg _) e).trans (tail k hk x hx)

open Real

/-- Allow a fixed constant in the single-position saving. With
m/5 ≥ A+12 even the resulting m-th power is harmless. -/
theorem exponents {L A C M D T : ℝ} {m : ℕ} (hl : 1 ≤ L)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hD : D ≤ L ^ A) (hT : T ≤ L ^ (-(m:ℝ) / 5))
    (h : A + 12 ≤ (m : ℝ) / 5) :
    M * ((C * L ^ (-(1:ℝ)/5))^m + T) * D ≤ M * (C^m + 1) / L^12 := by
  have hl₀ : 0 < L := zero_lt_one.trans_le hl
  have hp : L ^ (-(m:ℝ) / 5) * L ^ A ≤ (1:ℝ) / L^12 := by
    rw [← Real.rpow_add hl₀, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hl₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hl
    push_cast
    linarith
  rw [mul_pow, ← Real.rpow_mul_natCast hl₀.le, show -(1 : ℝ)/5 * m = -(m:ℝ)/5 by ring]
  calc
    _ ≤ M * (C^m * L^(-(m:ℝ)/5) + L^(-(m:ℝ)/5)) * L^A := by gcongr
    _ = M * (C^m + 1) * (L^(-(m:ℝ)/5) * L^A) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ M * (C^m + 1))).trans_eq (by ring)

end ArithmeticLocalization.Reserved
#print axioms ArithmeticLocalization.Reserved.products
#print axioms ArithmeticLocalization.Reserved.exponents
