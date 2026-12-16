import CanonicalSeparation

/-! The additional size condition for separation is compatible with
(23). Increasing the block length is allowed for every fixed field. -/
noncomputable section
open Filter Real
set_option maxHeartbeats 1900000
namespace ArithmeticLocalization.Frequency.Canonical

theorem lengths (t : ℝ) (K : ℝ) (d n : ℕ) :
    ∀ᶠ r : ℕ in atTop, 100*K ≤ r ∧ (6*K + 4) * d ≤ r ∧
      t * (3 + 20 * log (3 * r)) + 20 ≤ ((r:ℝ) - 2*n - 2*t)/5 := by
  have h := (Real.isLittleO_log_id_atTop.const_mul_left (100*t)).def
    (show (0:ℝ) < 1/2 by norm_num)
  let C := 2*(n:ℝ) + 2*t + 5*(t*(3 + 20*log 3) + 20)
  have hn : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h, hn.eventually (eventually_ge_atTop (2*C)),
    hn.eventually (eventually_gt_atTop 0), hn.eventually (eventually_ge_atTop (100*K)),
    hn.eventually (eventually_ge_atTop ((6*K+4)*d))] with r hr hC h₀ hk hd
  refine ⟨hk,hd,?_⟩
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos h₀] at hr
  have ha := (le_abs_self _).trans hr
  rw [Real.log_mul (by norm_num) h₀.ne']
  unfold C at hC
  linarith

theorem scale_Y {X D K T : ℝ} {r d : ℕ} (hx : 1 ≤ X) (hd : 0 < d)
    (hD : 0 ≤ D) (ht : 0 ≤ T) (he : X ≤ T^d) (hr : (6*K + 4) * d ≤ r) :
    X^(6*K + 4) ≤ X^(D/d) * T^r := by
  have h₁ := zero_le_one.trans hx
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg ht r) (Real.one_le_rpow hx (by positivity)))
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (Nat.cast_pos.mpr hd : (0:ℝ) < d)).mp
  rw [← Real.rpow_mul h₁, Real.rpow_natCast, ← pow_mul, Nat.mul_comm, pow_mul]
  refine (Real.rpow_le_rpow_of_exponent_le hx hr).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ h₁ he r

end ArithmeticLocalization.Frequency.Canonical
#print axioms ArithmeticLocalization.Frequency.Canonical.lengths
#print axioms ArithmeticLocalization.Frequency.Canonical.scale_Y
