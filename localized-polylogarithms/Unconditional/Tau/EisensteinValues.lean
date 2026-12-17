import Normalization
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.DedekindZeta
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The two periods for the Eisenstein field

At an argument on the unit circle the Bernoulli correction terms of positive
logarithmic degree vanish. The even period is the imaginary part at a cubic
root of unity, and the odd period is the real part at -1.
-/
noncomputable section
namespace ZagierBridge.Eisenstein
open NumberField TauCeti.Polylog
open scoped Real

def ω : ℂ := Complex.exp (2 * π * Complex.I / 3)
theorem primitive : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by decide)

def χ : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

theorem sin_factor {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.sinZeta (1/3 : ℝ) s =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * χ.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs,
    ← (HurwitzZeta.LSeriesHasSum_sin (1/3 : ℝ) hs).LSeries_eq, ← LSeries_smul]
  congr 1
  funext m
  rw [show 2 * π * (1/3) * m = 2 * (m:ℝ) * (π/3) by ring,
    TauCeti.sin_two_mul_natCast_mul_pi_div_three_eq_quadraticChar]
  simp [χ]

theorem real_part_im (m : ℕ) : (ω ^ m).im = Real.sin (2 * π * (1/3) * m) := by
  rw [ω, ← Complex.exp_natCast_mul, ← Complex.exp_ofReal_mul_I_im]
  congr 2
  push_cast
  ring

theorem third_value {n : ℕ} (hn : 2 ≤ n) :
    ((polylog n ω).im : ℂ) = HurwitzZeta.sinZeta (1/3 : ℝ) n := by
  have hs := Complex.hasSum_im (hasSum_polylog_of_norm_le_one
    (show (2 : ℤ) ≤ ↑n by omega) (show ‖ω‖ ≤ 1 by simp [ω, Complex.norm_exp]))
  have hz := HurwitzZeta.hasSum_nat_sinZeta (1/3 : ℝ)
    (show 1 < (n : ℂ).re by rw [Complex.natCast_re]; exact_mod_cast hn)
  have hz' := (hasSum_nat_add_iff' 1).mpr hz
  simp only [Finset.sum_range_one, Nat.cast_zero,mul_zero,Real.sin_zero,Complex.ofReal_zero,
    zero_div,sub_zero] at hz'
  apply (Complex.hasSum_ofReal.mpr hs).unique
  refine hz'.congr_fun fun k => ?_
  rw [Complex.cpow_natCast,zpow_natCast,
    show ((k : ℂ) + 1) ^ n = ((((k : ℝ) + 1)^n : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im,real_part_im]
  push_cast
  rfl

theorem odd_zeta {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : ℚ, riemannZeta n = (q : ℂ) * ((polylog n (-1)).re : ℂ) := by
  let c : ℚ := 2 / 2^n - 1
  have he : (2:ℚ) < 2^n := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) (show 1 < n by omega)
  have hc : c ≠ 0 := (sub_neg.mpr ((div_lt_one (by positivity)).mpr he)).ne
  have hr : riemannZeta n = ((∑' k : ℕ, 1 / (k:ℝ)^n : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (show 1 < n by omega),Complex.ofReal_tsum]
    simp
  have h : polylog n (-1) = (c:ℂ) * riemannZeta n := by
    rw [polylog_neg_one_eq_mul_riemannZeta (show (2 : ℤ) ≤ ↑n by omega),
      zpow_sub₀ (by norm_num : (2:ℂ) ≠ 0),zpow_one,zpow_natCast]
    simp [c]
  refine ⟨c⁻¹, ?_⟩
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have hreal : ((polylog n (-1)).re : ℂ) = polylog n (-1) := by
    rw [h,hr, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hreal,h,Rat.cast_inv,inv_mul_cancel_left₀ hc']

theorem even_zeta {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∃ q : ℚ, riemannZeta n = (q : ℂ) * (π:ℂ)^n := by
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  subst n
  refine ⟨(-1)^(k+1) * 2^(2*k-1) * bernoulli (2*k) / (2*k).factorial, ?_⟩
  rw [Nat.cast_mul,Nat.cast_two,riemannZeta_two_mul_nat (show k ≠ 0 by omega)]
  push_cast
  ring

theorem odd_sine {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    ∃ q : ℚ, HurwitzZeta.sinZeta (1/3 : ℝ) n = (q : ℂ) * (π:ℂ)^n := by
  obtain ⟨k,rfl⟩ := ho
  refine ⟨(-1)^(k+1) * 2^(2*k+1) / 2 / (Nat.factorial (2*k+1) : ℚ) *
    (Polynomial.bernoulli (2*k+1)).eval (1/3), ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    HurwitzZeta.sinZeta_two_mul_nat_add_one (show k ≠ 0 by omega)
      (show (1/3:ℝ) ∈ Set.Icc 0 1 by norm_num)]
  have he : ((1/3 : ℝ) : ℂ) = algebraMap ℚ ℂ (1/3 : ℚ) := by simp
  rw [he,Polynomial.eval_map,Polynomial.eval₂_at_apply,mul_pow,
    show ∀ q : ℚ, (algebraMap ℚ ℂ) q = (q : ℂ) from fun _ => rfl]
  push_cast
  ring

def point (n : ℕ) : ℂ := if Even n then ω else -1

def D (n : ℕ) (z : ℂ) : ℝ :=
  if Even n then (polylog n z).im else (polylog n z).re

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ F]

theorem special_value {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : ℚ, dedekindZeta F n * (Real.sqrt 3 : ℂ) =
      (q:ℂ) * (π:ℂ)^n * (D n (point n) : ℂ) := by
  have hs : 1 < (n : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hn
  have h := sin_factor hs
  rw [Complex.ofReal_div,Complex.ofReal_ofNat] at h
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three hs]
  change ∃ q : ℚ, riemannZeta n * χ.LFunction n * (Real.sqrt 3 : ℂ) = _
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨a,ha⟩ := even_zeta hn he
    refine ⟨2*a,?_⟩
    rw [ha,D,point,ite_eq_left he,ite_eq_left he,third_value hn,h]
    push_cast
    ring
  · obtain ⟨a,ha⟩ := odd_zeta hn
    obtain ⟨b,hb⟩ := odd_sine hn ho
    have hn' := Nat.not_even_iff_odd.mpr ho
    refine ⟨2*a*b,?_⟩
    rw [ha,D,point,ite_eq_right hn',ite_eq_right hn']
    push_cast
    linear_combination -2 * (a:ℂ) * ((polylog n (-1)).re : ℂ) * (h.symm.trans hb).symm

end ZagierBridge.Eisenstein
#print axioms ZagierBridge.Eisenstein.special_value
