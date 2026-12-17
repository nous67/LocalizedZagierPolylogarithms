import ScalePacking

/-! A cutoff at the short scale V suffices. The diagonal and all
distant terms have bounded total kernel mass, and the determinant
box is independent of V. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

open SlopeCount TraceLift
variable {R V C q : ℝ} {M : ℕ}

def budget (F : Type) [Field F] [NumberField F] (R : ℝ) :=
  max (1 + (4*R)^Module.finrank ℚ F)
    (max (bound F (2 * R * width F) ^ 2) (2 * 8^Module.finrank ℚ F * R^Module.finrank ℚ F))

theorem budget_pos (F : Type) [Field F] [NumberField F] (hr : 0 < R) :
    0 < budget F R := lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem discard (D : Finset (𝓞 F)) (hr : 1 ≤ R) (hv : 1 ≤ V)
    (hM : Module.finrank ℚ F ≤ M) (hc : 0 ≤ C)
    (hq : 2 * C * 3^M * budget F R < q)
    (hb : ∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R * V) :
    C * (3 ^ M + D.card * (3 / (1+V)) ^ M) ≤ q / 2 ∧
    2 * C * 3 ^ M * bound F (2 * (R * V) * (width F / V)) ^ 2 < q := by
  have hv' := zero_lt_one.trans_le hv
  have hr' := zero_lt_one.trans_le hr
  have h := IdealPacking.coset_box ⊤ top_ne_bot D (fun _ _ _ _ => Submodule.mem_top)
    (fun _ => 0) (fun _ => R * V) (fun _ => by positivity) (fun w hw v => by
      rw [sub_zero]
      exact hb w hw v)
  rw [Ideal.absNorm_top,Nat.cast_one,mul_one,Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq,← mul_assoc,
    max_eq_right (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hr) hv)),mul_pow] at h
  let d := Module.finrank ℚ F
  have hd : (D.card : ℝ) ≤ (4*R)^d * (1+V)^M := by
    exact h.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hv hM).trans
      (pow_le_pow_left₀ hv'.le (le_add_of_nonneg_left zero_le_one) M)) (by positivity))
  have ht : (D.card : ℝ) * (3 / (1+V))^M ≤ (4*R)^d * 3^M := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (by positivity)]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ C * (3^M + (4*R)^d * 3^M) * 2 := by gcongr
      _ = 2 * C * 3^M * (1 + (4*R)^d) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hq.le
  · rw [show 2 * (R * V) * (width F / V) = 2 * R * width F by field_simp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) hq

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.discard
