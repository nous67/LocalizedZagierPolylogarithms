import GoncharovCircleHodge
import GaussianEven
import ZagierRationalZeta

/-!
# Nonvanishing at the fourth root of unity

This verifies the analytic step of KRS Corollary 7.5 for all n ≥ 2.
The real Hodge period conclusion uses the comparison only at i.
-/
noncomputable section
open PeriodCriterion ZagierIntegral
namespace GoncharovPeriod.KRS
set_option maxHeartbeats 2400000

/-- In odd weight the real part selects exactly the even frequencies. -/
theorem odd_I {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    globalPeriod n Complex.I = ((2:ℝ)^n)⁻¹ * globalPeriod n (-1) := by
  let f (j : ℕ) := component n (term n Complex.I j)
  have hterm (j : ℕ) (z : ℂ) :
      component n (term n z j) = (z^(j+1)).re / ((j+1:ℕ):ℝ)^n := by
    have h : ((j+1:ℕ) : ℂ)^n = ((((j+1:ℕ) : ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
    rw [component,if_neg (Nat.not_even_iff_odd.mpr ho),term,h,Complex.div_ofReal_re]
  have he : HasSum (fun j : ℕ => f (2*j)) 0 := by
    apply hasSum_zero.congr_fun
    intro j
    have hr : (-1:ℂ)^j = (((-1:ℝ)^j : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [f]
    rw [hterm,pow_succ,pow_mul,Complex.I_sq,hr,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,mul_zero,zero_mul,sub_zero,zero_div]
  have hod : HasSum (fun j : ℕ => f (2*j+1))
      (((2:ℝ)^n)⁻¹ * globalPeriod n (-1)) := by
    have hs := globalPeriod_unit_series hn (show ‖(-1:ℂ)‖ = 1 by simp)
    apply (hs.mul_left ((2:ℝ)^n)⁻¹).congr_fun
    intro j
    dsimp only [f]
    rw [hterm,hterm,show 2*j+1+1=2*(j+1) by omega,pow_mul,Complex.I_sq,
      Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    ring
  have hs := he.even_add_odd (f:=f) hod
  rw [zero_add] at hs
  exact (globalPeriod_unit_series hn Complex.norm_I).unique hs

theorem global_I_ne_zero {n : ℕ} (hn : 2 ≤ n) : globalPeriod n Complex.I ≠ 0 := by
  rcases Nat.even_or_odd n with he|ho
  · exact ZagierGaussian.even_ne n hn he
  rw [odd_I hn ho]
  exact mul_ne_zero (by positivity) (globalPeriod_neg_one_ne_zero hn ho)

theorem literal_I_ne_zero {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ≠ 0) :
    literal n a Complex.I ≠ 0 := by
  have he : Complex.exp (((Real.pi / 2 : ℝ):ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hs : circleSeries n (Real.pi / 2) = globalPeriod n Complex.I := by
    rw [circleSeries,(circle_hasSum hn _).tsum_eq,he]
  rw [← he,literal_circle hn,hs]
  exact mul_ne_zero (lead_ne_zero hn ha) (Complex.ofReal_ne_zero.mpr (global_I_ne_zero hn))

end GoncharovPeriod.KRS
open GoncharovPeriod.KRS
#print axioms odd_I
#print axioms global_I_ne_zero
#print axioms literal_I_ne_zero

open Goncharov GoncharovPeriod
namespace GoncharovCut.Presentation.Spec

/-- At every weight where the comparison holds, the period at i is
nonzero. No information at any other argument is needed. -/
theorem period_I_ne_zero (P : ComplexPeriods) (j : ℕ) {a : ℝ} (ha : a ≠ 0)
    (hp : (P j ((formal ℂ).poly (j+2) Complex.I) : ℂ) = literal (j+2) a Complex.I) :
    P j ((formal ℂ).poly (j+2) Complex.I) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mp
  rw [hp]
  exact literal_I_ne_zero (by omega) ha

theorem closed_I_ne_zero (i : ℕ) (a : ℕ → ℝ) (P : ComplexPeriods)
    (hc : ComplexClosedFormula i a P) (j : ℕ) (hn : 4 ≤ j+2) (hj : j ≤ i) :
    P j ((formal ℂ).poly (j+2) Complex.I) ≠ 0 := by
  obtain ⟨ha,hp⟩ := hc j hn hj
  exact period_I_ne_zero P j ha (hp ⟨Complex.I,Complex.I_ne_zero,
    fun he => by simpa using congrArg Complex.im he,Complex.norm_I.le⟩)

#print axioms period_I_ne_zero
#print axioms closed_I_ne_zero
end GoncharovCut.Presentation.Spec
