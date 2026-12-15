import GoncharovKRSPhase

/-!
# Rational scale in the KRS period comparison

In Lemma 7.4 the phase of the projected polylogarithm contributes an
extra imaginary unit exactly in even weight. Once it is combined with
the power of the imaginary unit, the leading coefficient differs from
the scale in Proposition 7.15 by an explicit nonzero rational factor.
-/
noncomputable section
namespace GoncharovPeriod.KRS

theorem phase_power {n : ℕ} (hn : 2 ≤ n) :
    Complex.I ^ (n-1) * phase n = (-1 : ℂ) ^ (n/2) := by
  rw [← Complex.I_sq, ← pow_mul, phase]
  by_cases he : Even n
  · rw [if_pos he, ← pow_succ]
    rw [Nat.even_iff] at he
    congr 1
    omega
  · rw [if_neg he, mul_one]
    rw [Nat.even_iff] at he
    congr 1
    omega

def leadFactor (n : ℕ) : ℚ :=
  (-1 : ℚ)^(n/2) * 2^(n-1) * 4 / 4^n * 2 * (Nat.choose (2*n-3) (n-1) : ℚ)

theorem leadFactor_ne_zero {n : ℕ} (hn : 2 ≤ n) : leadFactor n ≠ 0 := by
  have hc : (Nat.choose (2*n-3) (n-1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  unfold leadFactor
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (by norm_num)) (pow_ne_zero _ (by norm_num))) (by norm_num)) hc

theorem lead_factor {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    (lead n a).re = (leadFactor n : ℝ) * (a * Real.pi ^ (n-1)) := by
  apply Complex.ofReal_injective
  rw [lead_real hn, lead, mul_pow, ← mul_assoc (a:ℂ) _ (Complex.I ^ (n-1)),
    mul_assoc _ (Complex.I ^ (n-1)) (phase n),
    phase_power hn, mul_pow, leadFactor]
  push_cast
  ring

theorem lead_rational {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    ∃ q : ℚ, q ≠ 0 ∧ (lead n a).re = (q : ℝ) * (a * Real.pi ^ (n-1)) :=
  ⟨leadFactor n, leadFactor_ne_zero hn, lead_factor hn a⟩

/-- A choice of the free Hodge correlator constant for which the leading
classical coefficient is one. -/
def unitScale (n : ℕ) : ℝ := ((leadFactor n : ℝ) * Real.pi ^ (n-1))⁻¹

theorem unitScale_ne_zero {n : ℕ} (hn : 2 ≤ n) : unitScale n ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr (leadFactor_ne_zero hn))
    (pow_ne_zero _ Real.pi_ne_zero))

theorem lead_unitScale {n : ℕ} (hn : 2 ≤ n) : lead n (unitScale n) = 1 := by
  have hf : (leadFactor n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (leadFactor_ne_zero hn)
  have he : (lead n (unitScale n)).re = 1 := by
    rw [lead_factor hn, unitScale, mul_comm (_⁻¹ : ℝ) (Real.pi ^ (n-1)), ← mul_assoc]
    exact mul_inv_cancel₀ (mul_ne_zero hf (pow_ne_zero _ Real.pi_ne_zero))
  rw [← lead_real hn, he, Complex.ofReal_one]

end GoncharovPeriod.KRS
open GoncharovPeriod.KRS
#print axioms phase_power
#print axioms leadFactor_ne_zero
#print axioms lead_factor
#print axioms lead_rational
#print axioms lead_unitScale
