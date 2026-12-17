import InverseDraw

/-! Conversion between a block of k free positions and the two
energy bounds in §6, at the single-position loss L^E. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Inverse Lifts
variable {a : 𝓞 F} {b Y T L E : ℝ} {r k : ℕ}

def Balanced (a : 𝓞 F) (Y b T : ℝ) (k : ℕ) : Prop :=
  ∀ v : InfinitePlace F, Y ≤ b * ‖v.embedding (algebraMap (𝓞 F) F a)‖ * T^k

def radius (F : Type) [Field F] [NumberField F] (b : ℝ) (r : ℕ) :=
  1 + 2*b^r + b * TraceLift.width F

theorem radius_large (F : Type) [Field F] [NumberField F] (hb : 1 ≤ b) (r : ℕ) :
    1 ≤ radius F b r ∧ 2*b^r ≤ radius F b r ∧ b * TraceLift.width F ≤ radius F b r := by
  have h := TraceLift.width_nonneg F
  have hb' := zero_le_one.trans hb
  unfold radius
  exact ⟨by linarith [mul_nonneg hb' h,pow_nonneg hb' r],by linarith [mul_nonneg hb' h],
    by linarith [pow_nonneg hb' r]⟩

theorem Balanced.fit {u v : ℕ} (h : Balanced a Y b T k) (hb : 1 ≤ b) (ht : 0 < T)
    (hk : u+v=k) (r : ℕ) : Fit a Y (radius F b r) (T^v) (T^u) := by
  intro σ
  have hh := mul_le_mul_of_nonneg_right (h σ) (TraceLift.width_nonneg F)
  rw [← hk,pow_add] at hh
  exact hh.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (radius_large F hb r).2.2
      (pow_nonneg ht.le v)) (pow_nonneg ht.le u)) (norm_nonneg _)))

theorem Balanced.volume (h : Balanced a Y b T k)
    (hy : 0 < Y) :
    Y^Module.finrank ℚ F ≤ b^Module.finrank ℚ F * Lifts.norm a * (T^k)^Module.finrank ℚ F := by
  rw [Lifts.norm,IdealPacking.norm_eq,← InfinitePlace.sum_mult_eq,← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro v _
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ hy.le (h v) _

def gain (L E : ℝ) (k : ℕ) := (L^E)^k

theorem gain_bound (hl : 1 ≤ L) (he : 0 ≤ E) (hk : k ≤ r) :
    gain L E k ≤ L^((r:ℝ)*E) := by
  unfold gain
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hl),mul_comm E]
  exact Real.rpow_le_rpow_of_exponent_le hl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) he)

theorem atom_power (L E T : ℝ) (d k : ℕ) :
    (L^E/T^d)^k = gain L E k / (T^k)^d := by
  rw [div_pow,← pow_mul T, Nat.mul_comm d k,pow_mul T]
  rfl

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.Balanced.fit
#print axioms ArithmeticLocalization.Frequency.Factors.Balanced.volume
#print axioms ArithmeticLocalization.Frequency.Factors.gain_bound
