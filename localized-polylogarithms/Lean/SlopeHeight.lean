import BelowThreshold
import SlopeCount
import PacketDecay

/-!
# Normalizing the large-value threshold and the packet height

Squaring the threshold accounts exactly for the two other prescribed
groups and one tenth of the field height. The packet allowance of one
fifth leaves enough room for every fixed exponential loss in t.
-/
noncomputable section
open Filter Real TileScales
namespace SlopeHeight

theorem identity (d h k t : ℕ) :
    BelowThreshold.threshold d h k t ^ 2 * (height t ^ d)^(h+k) *
      SlopeCount.scale t ^ d = 1 := by
  unfold BelowThreshold.threshold height SlopeCount.scale
  rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
  push_cast
  ring

theorem above {d h k t : ℕ} {f : ℝ} (hf : BelowThreshold.threshold d h k t < f) :
    0 < f^2 ∧ 1 ≤ f^2 * (height t ^ d)^(h+k) * SlopeCount.scale t ^ d := by
  have hu := BelowThreshold.threshold_pos d h k t
  have hp := hu.trans hf
  have hH : 0 < height t := exp_pos _
  have hS : 0 < SlopeCount.scale t := exp_pos _
  refine ⟨by positivity, (identity d h k t).ge.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hf.le _) (by positivity)) (by positivity)

theorem cost {d : ℕ} (hd : 1 ≤ d) (D K : ℝ) :
    ∀ᶠ t : ℕ in atTop, exp (D*t) * K * SlopeCount.scale t ^ d ≤ PacketDecay.scale d t := by
  have later (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [later K,later (D+1),later 1] with t hk hD ht
  have he : K ≤ exp t := hk.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hS : 0 < SlopeCount.scale t := exp_pos _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (by positivity : 0 ≤ SlopeCount.scale t ^ d)).trans ?_
  rw [SlopeCount.scale,PacketDecay.scale,← Real.exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : (D+1)*t ≤ (d:ℝ)*(t:ℝ)^3 := calc
    _ ≤ (t:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
    _ ≤ (t:ℝ)^3 := pow_le_pow_right₀ ht (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hd'
  linarith only [h]

theorem upper {d : ℕ} (hd : 1 ≤ d) (D K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ t : ℕ in atTop, ∀ (g m : ℕ) {q X : ℝ}, 0 < q → 0 ≤ X →
      1 ≤ q * (height t ^ d)^m * SlopeCount.scale t ^ d →
      q * X ≤ exp (D*t) * (K * (height t ^ d)^g) →
      X ≤ (height t ^ (g+m))^d * PacketDecay.scale d t := by
  filter_upwards [cost hd D |K|] with t ht g m q X _ hX hlo hup
  rw [abs_of_nonneg hK] at ht
  have hH : 0 < height t := exp_pos _
  have hS : 0 < SlopeCount.scale t := exp_pos _
  calc
    X ≤ X * (q * (height t ^ d)^m * SlopeCount.scale t ^ d) :=
      le_mul_of_one_le_right hX hlo
    _ = q * X * ((height t ^ d)^m * SlopeCount.scale t ^ d) := by ring
    _ ≤ exp (D*t) * (K * (height t ^ d)^g) *
        ((height t ^ d)^m * SlopeCount.scale t ^ d) :=
      mul_le_mul_of_nonneg_right hup (by positivity)
    _ = (height t ^ (g+m))^d * (exp (D*t) * K * SlopeCount.scale t ^ d) := by
      rw [pow_add, mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
        Nat.mul_comm d g, Nat.mul_comm d m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

end SlopeHeight

#print axioms SlopeHeight.identity
#print axioms SlopeHeight.above
#print axioms SlopeHeight.cost
#print axioms SlopeHeight.upper
