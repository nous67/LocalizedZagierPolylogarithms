import KroneckerDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
Apply one-dimensional Poisson summation to the inner sum. In the
transformed sum the change t ↦ 1/t exchanges the two indices and
preserves their mixed phase. Absolute summability justifies that swap.
-/
noncomputable section
open Filter Real Asymptotics Topology MeasureTheory Set
namespace HigherKronecker.Analytic.Binary
set_option maxHeartbeats 1600000

variable {b t : ℝ}

def dual (b u t : ℝ) (y k : ℤ) : ℂ :=
  Complex.exp (-π * (b*t) * (y:ℝ)^2 : ℝ) *
  Complex.exp (↑(-π * (b/t) * (k:ℝ)^2 : ℝ) + 2 * π * (-Complex.I * u * y) * k)

theorem dual_sum (hb : 0 < b) (u : ℝ) (ht : 0 < t) :
    Summable (Function.uncurry (dual b u t)) := by
  have h := (summable_gaussian (mul_pos pi_pos (mul_pos hb ht))).mul_of_nonneg
    (summable_gaussian (mul_pos pi_pos (div_pos hb ht)))
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  apply h.of_norm_bounded
  rintro ⟨y,k⟩
  simp only [Function.uncurry_apply_pair,dual,norm_mul,Complex.norm_exp,Complex.ofReal_re,
    Complex.add_re]
  have he : ((2:ℂ) * π * (-Complex.I * u * y) * k).re = 0 := by simp [Complex.mul_re]
  rw [he,add_zero]
  simp only [neg_mul,le_refl]

theorem poisson_row (hb : 0 < b) (u : ℝ) (ht : 0 < t) (y : ℤ) :
    (∑' x : ℤ, term b u t (y,x)) =
    (√(b/t):ℂ) * ∑' k : ℤ, dual b u t y k := by
  have ha : 0 < b/t := div_pos hb ht
  have h := Complex.tsum_exp_neg_quadratic (show 0 < ((b/t:ℝ):ℂ).re from ha)
    (-Complex.I * u * y)
  have he : (↑(b/t:ℝ) : ℂ) ^ (1/2:ℂ) = ↑(√(b/t)) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]; push_cast; rfl
  rw [he] at h
  unfold dual
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast]
  rw [tsum_mul_left,h,mul_left_comm,← mul_assoc (↑(√(b/t)) : ℂ),mul_one_div,div_self
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'),one_mul,← tsum_mul_left]
  apply tsum_congr
  intro x
  have hi : Complex.I * (-Complex.I * u * y) = u * (y:ℂ) := by
    rw [← mul_assoc,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  rw [term,form,Complex.ofReal_exp,← Complex.exp_add,hi]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_intCast]
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem poisson (hb : 0 < b) (u : ℝ) (ht : 0 < t) :
    theta b u t = (√(b/t):ℂ) * ∑' y : ℤ, ∑' k : ℤ, dual b u t y k := by
  rw [theta,(summable_term hb u ht).tsum_prod,← tsum_mul_left]
  exact tsum_congr (poisson_row hb u ht)

theorem flip (b u t : ℝ) (y k : ℤ) : dual b u (1/t) y k = dual b u t k y := by
  unfold dual
  rw [← Complex.exp_add,← Complex.exp_add,mul_one_div,one_div,div_inv_eq_mul]
  apply congrArg Complex.exp
  ring

theorem inversion (hb : 0 < b) (u : ℝ) (ht : 0 < t) :
    theta b u (1/t) = t * theta b u t := by
  have hc : √(b / (1/t)) = t * √(b/t) := by
    rw [show b/(1/t) = t^2 * (b/t) by field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
  rw [poisson hb u (one_div_pos.mpr ht),poisson hb u ht,hc,Complex.ofReal_mul,mul_assoc]
  simp_rw [flip]
  rw [Summable.tsum_comm (dual_sum hb u ht)]

def datum (hb : 0 < b) (u : ℝ) : Theta where
  f := theta b u
  integrable := (continuous_theta hb u).locallyIntegrableOn measurableSet_Ioi
  inversion _ ht := inversion hb u ht
  rapid := rapid_theta hb u

end HigherKronecker.Analytic.Binary
#print axioms HigherKronecker.Analytic.Binary.dual_sum
#print axioms HigherKronecker.Analytic.Binary.poisson
#print axioms HigherKronecker.Analytic.Binary.inversion
