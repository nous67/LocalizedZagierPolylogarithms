import Mathlib

/-!
# Cancellation at a fixed exceptional conductor

The source type represents an arbitrary subset of the assigned centers
above the bilinear threshold at fixed displacement. The other two
types represent exact additive conductors after multiplication.
-/
open Finset
namespace ExactCenters

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem pullback [DecidableEq J] (p : I → J) (v : J → ℂ) {D : ℕ} {E : ℝ}
    (hf : ∀ y, (univ.filter fun x => p x = y).card ≤ D)
    (he : ∑ y, ‖v y‖ ^ 2 ≤ E) :
    ∑ x, ‖v (p x)‖ ^ 2 ≤ D * E := by
  calc
    _ = ∑ y, ∑ x ∈ univ.filter (fun x => p x = y), ‖v (p x)‖ ^ 2 :=
      (sum_fiberwise (univ : Finset I) p (fun x => ‖v (p x)‖ ^ 2)).symm
    _ ≤ ∑ y, (D : ℝ) * ‖v y‖ ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      calc
        _ = ∑ _x ∈ univ.filter (fun x => p x = y), ‖v y‖ ^ 2 := by
          exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf y)) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left he (by positivity)

/-- The cardinality factors disappear from the final bound. The estimate
is for the sum of absolute values and does not need cancellation between centers. -/
theorem cancellation [DecidableEq J] [DecidableEq K]
    (p : I → J) (q : I → K) (u : I → ℂ) (v : J → ℂ) (w : K → ℂ)
    {D E : ℕ} (hd : 0 < D) (he : 0 < E)
    (hp : ∀ y, (univ.filter fun x => p x = y).card ≤ D)
    (hq : ∀ z, (univ.filter fun x => q x = z).card ≤ E)
    {A B C : ℝ} (ha : 0 ≤ A)
    (hu : ∀ x, ‖u x‖ ^ 2 ≤ A / (D * (E : ℝ)))
    (hv : ∑ y, ‖v y‖ ^ 2 ≤ B)
    (hw : ∑ z, ‖w z‖ ^ 2 ≤ C) :
    (∑ x, ‖u x * v (p x) * w (q x)‖) ^ 2 ≤ A * B * C := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have he' : (0:ℝ) < E := by exact_mod_cast he
  have hB : 0 ≤ B := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hv
  have hv' := pullback p v hp hv
  have hw' := pullback q w hq hw
  have h₁ : (∑ x, (‖u x‖ * ‖v (p x)‖) ^ 2) ≤
      A / (D * (E : ℝ)) * (D * B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv' (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)
  simp_rw [norm_mul]
  calc
    _ ≤ (∑ x, (‖u x‖ * ‖v (p x)‖) ^ 2) * ∑ x, ‖w (q x)‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ (fun x => ‖u x‖ * ‖v (p x)‖) (fun x => ‖w (q x)‖)
    _ ≤ A / (D * (E : ℝ)) * (D * B) * (E * C) :=
      mul_le_mul h₁ hw' (by positivity) (by positivity)
    _ = _ := by field_simp

theorem paired_budget {N r g h k : ℕ} (hh : h ≤ g) (hk : k ≤ g)
    (hs : g+h+k ≤ 2*N) (hr : 10*N/3 + 1 ≤ r) :
    2 * (2 * (g+h+k)) - 2*g + 2 ≤ 2*r ∧
    ∃ a b : ℕ, a + b + 2*g = 2*r ∧ a ≥ b ∧ b = 2*(h+k)+1 := by
  refine ⟨?_, 2*r - (2*(g+h+k)+1), 2*(h+k)+1, ?_⟩ <;> omega

theorem seventeen {g h k : ℕ} (hh : h ≤ g) (hk : k ≤ g) (hs : g+h+k ≤ 10) :
    2 * (2 * (g+h+k)) - 2*g + 2 ≤ 34 ∧
    ∃ a b : ℕ, a + b + 2*g = 34 ∧ a ≥ b ∧ b = 2*(h+k)+1 :=
  paired_budget (N := 5) (r := 17) hh hk hs (by decide)

end ExactCenters

