import FreeBlocks

/-! Bounds on both sides of the normalized frozen coefficient.
All estimates are uniform in the values on the prescribed positions. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Lifts
variable {b H T X : ℝ} {n r K : ℕ} {x : 𝓞 F}

def BoxScale (u : 𝓞 F) (b H : ℝ) :=
  ∀ v : InfinitePlace F, H ≤ b * ‖v.embedding (algebraMap (𝓞 F) F u)‖ ∧
    ‖v.embedding (algebraMap (𝓞 F) F u)‖ ≤ b * H

omit [NumberField F] in
theorem freeze (hx : BoxScale x b H) (hb : 1 ≤ b) (ht : 1 ≤ T) (hh : 0 < H)
    (w : I → 𝓞 F) (hw : ∀ i, BoxScale (w i) b T)
    (hc : Fintype.card I ≤ 2*n) :
    BoxScale (x * ∏ i, w i) (b^(2*n+1)) (H * T^Fintype.card I) := by
  intro v
  have hb' := zero_lt_one.trans_le hb
  have ht' := zero_lt_one.trans_le ht
  rw [map_mul,map_prod,map_mul,map_prod,norm_mul,norm_prod]
  let z (i : I) := ‖v.embedding (algebraMap (𝓞 F) F (w i))‖
  have h₁ : T^Fintype.card I ≤ b^(2*n) * ∏ i, z i := by
    have h := prod_le_prod (s := (univ : Finset I)) (fun _ _ => ht'.le)
      (fun i _ => (hw i v).1)
    rw [prod_const,card_univ,prod_mul_distrib,prod_const,card_univ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hc)
      (prod_nonneg fun _ _ => norm_nonneg _))
  have h₂ : ∏ i, z i ≤ b^(2*n)*T^Fintype.card I := by
    have h := prod_le_prod (s := (univ : Finset I)) (fun _ _ => norm_nonneg _)
      (fun i _ => (hw i v).2)
    rw [prod_const,card_univ,mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hc) (by positivity))
  rw [pow_succ]
  exact ⟨(mul_le_mul (hx v).1 h₁ (by positivity) (hh.le.trans (hx v).1)).trans_eq (by unfold z; ring),
    (mul_le_mul (hx v).2 h₂ (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq
      (by ring)⟩

theorem frozen_bounds {A : 𝓞 F} {s k : ℕ} (h : BoxScale A b (H*T^s))
    (hb : 1 ≤ b) (ht : 1 ≤ T) (hh : 0 < H)
    (hk : s+k = r) (hs : s ≤ 2*n)
    (hn : (b*H*T^(2*n))^Module.finrank ℚ F ≤ X^(K:ℝ)) :
    Balanced A (H*T^r) b T k ∧ Lifts.norm A ≤ X^(K:ℝ) := by
  have hb' := zero_lt_one.trans_le hb
  have ht' := zero_lt_one.trans_le ht
  constructor
  · intro v
    rw [← hk,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h v).1 (by positivity)
  · rw [Lifts.norm,IdealPacking.norm_eq]
    refine le_trans ?_ hn
    rw [← InfinitePlace.sum_mult_eq,← prod_pow_eq_pow_sum]
    apply prod_le_prod (fun _ _ => by positivity)
    intro v _
    refine pow_le_pow_left₀ (norm_nonneg _) ((h v).2.trans ?_) _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hs) (by positivity)

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.freeze
#print axioms ArithmeticLocalization.Frequency.Factors.frozen_bounds
