import ZagierGlobalValues

/-!
# The corrected period at minus one

For every integral weight greater than one, the sum of the ordinary
and alternating Dirichlet series retains just the even terms. At odd
weights the real component gives the full corrected period and its sign.
-/
noncomputable section
open PeriodCriterion
namespace ZagierIntegral
set_option maxHeartbeats 2000000
variable {m : ℕ} (hm : 1 < m)

include hm

theorem zeta_nat_real_series :
    riemannZeta m = ((∑' n : ℕ, 1 / (n:ℝ)^m : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hm,Complex.ofReal_tsum]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]

theorem zeta_nat_re_pos : 0 < (riemannZeta m).re := by
  rw [zeta_nat_real_series hm,Complex.ofReal_re]
  exact (Real.summable_one_div_nat_pow.mpr hm).tsum_pos
    (fun _ => by positivity) 1 (by norm_num)

theorem alternating_series :
    HasSum (fun n : ℕ => (-1 : ℝ)^(n+1) / ((n+1:ℕ):ℝ)^m)
      ((2 / (2:ℝ)^m - 1) * (riemannZeta m).re) := by
  let f (n : ℕ) := (1 + (-1 : ℝ)^n) / (n:ℝ)^m
  have hz : HasSum (fun n : ℕ => 1 / (n:ℝ)^m) (riemannZeta m).re := by
    rw [zeta_nat_real_series hm,Complex.ofReal_re]
    exact (Real.summable_one_div_nat_pow.mpr hm).hasSum
  have he : HasSum (fun k : ℕ => f (2*k)) ((2 / (2:ℝ)^m) * (riemannZeta m).re) := by
    apply (hz.mul_left (2 / (2:ℝ)^m)).congr_fun
    intro k
    simp only [f,pow_mul,neg_one_sq,one_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    rw [div_mul_div_comm]
    norm_num
  have ho : HasSum (fun k : ℕ => f (2*k+1)) 0 := by
    apply hasSum_zero.congr_fun
    intro k
    simp [f,pow_succ,pow_mul]
  have hs := (he.even_add_odd (f:=f) ho).sub hz
  have hs' : HasSum (fun n : ℕ => (-1 : ℝ)^n / (n:ℝ)^m)
      ((2 / (2:ℝ)^m - 1) * (riemannZeta m).re) := by
    rw [sub_mul,one_mul]
    rw [add_zero] at hs
    exact hs.congr_fun fun n => by simp [f,add_div]
  have h := (hasSum_nat_add_iff' 1).mpr hs'
  simpa only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by omega : m ≠ 0),div_zero,sub_zero]
    using h

theorem polylog_neg_one :
    polylog m (-1) = (((2 / (2:ℝ)^m - 1) * (riemannZeta m).re : ℝ) : ℂ) := by
  rw [← (alternating_series hm).tsum_eq,Complex.ofReal_tsum]
  simp [polylog,term]

theorem globalPeriod_neg_one (ho : Odd m) :
    globalPeriod m (-1) = (2 / (2:ℝ)^m - 1) * (riemannZeta m).re := by
  rw [globalPeriod_unit hm (by simp),polylog_neg_one hm,component,
    if_neg (Nat.not_even_iff_odd.mpr ho),Complex.ofReal_re]

theorem globalPeriod_neg_one_zpow (ho : Odd m) :
    globalPeriod m (-1) = ((2:ℝ)^((1:ℤ)-(m:ℤ)) - 1) * (riemannZeta m).re := by
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,zpow_natCast]
  exact globalPeriod_neg_one hm ho

theorem globalPeriod_neg_one_neg (ho : Odd m) : globalPeriod m (-1) < 0 := by
  rw [globalPeriod_neg_one hm ho]
  have he : (2:ℝ) < 2^m := by simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hm
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_one (by positivity)).mpr he))
    (zeta_nat_re_pos hm)

theorem globalPeriod_neg_one_ne_zero (ho : Odd m) : globalPeriod m (-1) ≠ 0 :=
  (globalPeriod_neg_one_neg hm ho).ne

theorem globalPeriod_neg_one_complex (ho : Odd m) :
    (globalPeriod m (-1) : ℂ) = (2 / (2:ℂ)^m - 1) * riemannZeta m := by
  rw [globalPeriod_neg_one hm ho,zeta_nat_real_series hm,Complex.ofReal_re]
  push_cast
  rfl

theorem zeta_period_scalar (ho : Odd m) :
    ∃ q : ℚ, q ≠ 0 ∧ riemannZeta m = (((q:ℝ) * globalPeriod m (-1) : ℝ) : ℂ) := by
  let c : ℚ := 2 / 2^m - 1
  have he : (2:ℚ) < 2^m := by simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) hm
  have hc : c ≠ 0 := (sub_neg.mpr ((div_lt_one (by positivity)).mpr he)).ne
  have h : (globalPeriod m (-1) : ℂ) = (c:ℂ) * riemannZeta m := by
    unfold c
    push_cast
    exact globalPeriod_neg_one_complex hm ho
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  rw [Complex.ofReal_mul,h,Complex.ofReal_ratCast,Rat.cast_inv,
    inv_mul_cancel_left₀ (by exact_mod_cast hc : (c:ℂ) ≠ 0)]

end ZagierIntegral
#print axioms ZagierIntegral.alternating_series
#print axioms ZagierIntegral.polylog_neg_one
#print axioms ZagierIntegral.globalPeriod_neg_one
#print axioms ZagierIntegral.globalPeriod_neg_one_ne_zero
#print axioms ZagierIntegral.globalPeriod_neg_one_complex
#print axioms ZagierIntegral.globalPeriod_neg_one_zpow
#print axioms ZagierIntegral.zeta_period_scalar
