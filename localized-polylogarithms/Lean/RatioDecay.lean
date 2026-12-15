import Mathlib

/-!
# The contribution of prescribed prime divisors

The linear upper bound on the number of prime divisors can be absorbed
in the roughness scale for every fixed exponential precision.
-/

open Real Filter
namespace RatioDecay

theorem bound (d m : ℕ) (b : ℝ) :
    ∀ᶠ t : ℕ in atTop, (m:ℝ) * (((10*d+1)*t : ℕ):ℝ) * 2 * exp (b*t) ≤ exp ((t:ℝ)^2) := by
  let c := (m:ℝ) * ((10*d+1 : ℕ):ℝ) * 2
  have hlarge : ∀ᶠ t : ℕ in atTop, c + b ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with t ht
  have h : c*t ≤ exp (c*t) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [Nat.cast_mul]
  calc
    _ = c*t * exp (b*t) := by unfold c; ring
    _ ≤ exp (c*t) * exp (b*t) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ exp ((t:ℝ)^2) := by
      rw [← exp_add, ← add_mul, sq]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg t))

end RatioDecay
#print axioms RatioDecay.bound
