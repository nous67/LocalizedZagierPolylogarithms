import GoncharovPeriodSymbolsKRS

/-!
# Reality and nonvanishing of the leading period factor

Complex conjugation changes the sign of the imaginary unit. In even
weight the extra phase cancels the sign of the odd power. In odd weight
the power is already even. An even shift preserves the chosen phase.
-/
noncomputable section
namespace GoncharovPeriod.KRS

def phase (n : ℕ) : ℂ := if Even n then Complex.I else 1

def lead (n : ℕ) (a : ℝ) : ℂ :=
  (a:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)^(n-1) * phase n * (4:ℂ) /
    (4:ℂ)^n * 2 * (Nat.choose (2*n-3) (n-1) : ℂ)

theorem phase_sub {n j : ℕ} (hj : Even j) (hle : j ≤ n) :
    phase (n-j) = phase n := by
  have h : Even (n-j) ↔ Even n := by rw [Nat.even_sub hle]; simp [hj]
  simp only [phase,h]

theorem phase_ne_zero (n : ℕ) : phase n ≠ 0 := by
  unfold phase
  split
  · exact Complex.I_ne_zero
  · exact one_ne_zero

theorem lead_real {n : ℕ} (hn : 2 ≤ n) (a : ℝ) : ((lead n a).re : ℂ) = lead n a := by
  apply Complex.conj_eq_iff_re.mp
  by_cases h : Even n
  · have ho : Odd (n-1) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at h
      omega
    simp [lead,phase,h,map_ofNat,mul_neg,ho.neg_pow]
  · have he : Even (n-1) := by
      rw [Nat.even_iff]
      rw [Nat.even_iff] at h
      omega
    simp [lead,phase,h,map_ofNat,mul_neg,he.neg_pow]

theorem lead_ne_zero {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ≠ 0) : lead n a ≠ 0 := by
  have hc : (Nat.choose (2*n-3) (n-1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₂ : (2:ℂ) ≠ 0 := by norm_num
  have h₄ : (4:ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero h₂ hp) Complex.I_ne_zero)))
        (phase_ne_zero n)) h₄) (pow_ne_zero _ h₄)) h₂) hc

theorem lead_re_ne_zero {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ≠ 0) :
    (lead n a).re ≠ 0 := by
  apply Complex.ofReal_ne_zero.mp
  rw [lead_real hn]
  exact lead_ne_zero hn ha

end GoncharovPeriod.KRS
open GoncharovPeriod.KRS
#print axioms phase_sub
#print axioms lead_real
#print axioms lead_ne_zero
#print axioms lead_re_ne_zero
