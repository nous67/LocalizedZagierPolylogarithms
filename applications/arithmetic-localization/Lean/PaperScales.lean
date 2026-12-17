import FrozenScale

/-! The exact scales T and Y in §5, with the original condition
r ≥ 100 K. No extra growth relative to the field degree is used. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

variable {X T D H b : ℝ} {d K n r : ℕ}

def inflated (X : ℝ) := X * exp ((log X)^((7:ℝ)/10))

theorem slow (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, inflated X ^ k ≤ X^(k+1) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/10) |>.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (k:ℝ)),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with X hk hl hx
  have h : (k:ℝ) * (log X)^((7:ℝ)/10) ≤ log X := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity :
      0 ≤ (log X)^((7:ℝ)/10))).trans_eq ?_
    change (log X)^((3:ℝ)/10) * (log X)^((7:ℝ)/10) = _
    rw [← Real.rpow_add hl]
    norm_num
  rw [inflated,mul_pow,pow_succ,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h).trans_eq (exp_log hx)) (by positivity)

structure Scales (d K n r : ℕ) (b X H T : ℝ) : Prop where
  hp : 0 < H
  ht : 1 ≤ T
  hb : 1 ≤ b
  lower : X ≤ T^d
  upper : T^d ≤ X^2
  frozen : (b^(2*n+1)*H*T^(2*n))^d ≤ X^(K:ℝ)
  big : X^(7*(K:ℝ)+5) ≤ (H*T^r)^d
  positions : 2*n + 3*shortLength K ≤ r

theorem scales (hd : 0 < d) (hD : 0 ≤ D) (hb : 1 ≤ b)
    (hK : D + 2*n + 3 ≤ (K:ℝ)) (hr : 100*K ≤ r) :
    ∀ᶠ X : ℝ in atTop, ∀ T : ℝ, 0 < T → T^d = inflated X →
      Scales d K n r b X (X^(D/d)) T := by
  have hk : 2*n+3 ≤ K := by
    have : (2:ℝ)*n+3 ≤ K := by linarith
    exact_mod_cast this
  have hd' : (d:ℝ) ≠ 0 := by positivity
  filter_upwards [eventually_ge_atTop 1,slow 1,slow (2*n),
    eventually_ge_atTop ((b^(2*n+1))^d)] with X hx h₂ h₃ hc T ht he
  have hx' := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have h₁ : X ≤ T^d := by
    rw [he,inflated]
    exact le_mul_of_one_le_right hx'.le (one_le_exp (by positivity))
  have hi : 0 < inflated X := he ▸ pow_pos ht d
  have ht' : 1 ≤ T := by
    by_contra! hn
    have h := pow_lt_one₀ ht.le hn hd.ne'
    exact h.not_ge (hx.trans h₁)
  have hh : (X^(D/d))^d = X^D := by
    rw [← rpow_mul_natCast hx'.le,div_mul_cancel₀ _ hd']
  refine ⟨by positivity,ht',hb,h₁,by simpa [he] using h₂,?_,?_,by unfold shortLength;omega⟩
  · rw [mul_pow,mul_pow,hh,← pow_mul T,Nat.mul_comm _ d,pow_mul T,he]
    calc
      _ ≤ X * X^D * X^(2*n+1) := by gcongr
      _ = X^(1 + D + ((2*n+1:ℕ):ℝ)) := by
        rw [rpow_add hx',rpow_add hx',rpow_one,rpow_natCast]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  · rw [mul_pow,hh,← pow_mul T,Nat.mul_comm r d,pow_mul T]
    have hr' : 7*K+5 ≤ r := by omega
    have hr'' : (7:ℝ)*K+5 ≤ r := by exact_mod_cast hr'
    refine (rpow_le_rpow_of_exponent_le hx hr'').trans ?_
    rw [rpow_natCast]
    exact (pow_le_pow_left₀ hx'.le h₁ _).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hx hD))

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.slow
#print axioms ArithmeticLocalization.Frequency.Factors.scales
