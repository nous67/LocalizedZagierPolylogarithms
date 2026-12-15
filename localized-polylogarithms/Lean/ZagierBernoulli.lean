import Mathlib
import PeriodCriterion

/-! The even correction from the exponential regulator to Zagier's Bernoulli coefficients. -/

noncomputable section
open PowerSeries Finset

namespace ZagierBernoulli

def e (n : ℕ) : ℚ := (-1)^n / n.factorial

def b (n : ℕ) : ℚ := 2^n * bernoulli n / n.factorial

private def B : ℚ⟦X⟧ := rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

private def series : ℚ⟦X⟧ := B * exp ℚ

/-- Coefficients of the even series exp(X)·2X/(exp(2X)−1). -/
def c (n : ℕ) : ℚ := coeff n series

private theorem neg_bernoulli :
    evalNegHom (bernoulliPowerSeries ℚ) = bernoulliPowerSeries ℚ * exp ℚ := by
  have h : exp ℚ - 1 ≠ 0 := by
    intro h
    have hh := bernoulliPowerSeries_mul_exp_sub_one ℚ
    rw [h, mul_zero] at hh
    exact X_ne_zero hh.symm
  calc
    _ = bernoulli'PowerSeries ℚ := by
      ext n
      simp [evalNegHom, bernoulliPowerSeries, bernoulli'PowerSeries,
        bernoulli'_eq_bernoulli, mul_div_assoc]
    _ = _ := by
      apply mul_right_cancel₀ h
      rw [bernoulli'PowerSeries_mul_exp_sub_one, mul_right_comm,
        bernoulliPowerSeries_mul_exp_sub_one]

private theorem neg_B : evalNegHom B = B * (exp ℚ)^2 := by
  have he : rescale (2 : ℚ) (exp ℚ) = (exp ℚ)^2 := by
    simpa using (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
  calc
    _ = rescale (2 : ℚ) (evalNegHom (bernoulliPowerSeries ℚ)) := by
      rw [B, evalNegHom, rescale_rescale, rescale_rescale, mul_comm (2 : ℚ)]
    _ = _ := by rw [neg_bernoulli, map_mul, he, B]

private theorem even_series : evalNegHom series = series := by
  rw [series, map_mul, neg_B, sq, mul_assoc, mul_assoc (exp ℚ),
    exp_mul_exp_neg_eq_one, mul_one]

theorem c_zero : c 0 = 1 := by
  rw [c, series, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [B, coeff_rescale, bernoulliPowerSeries, coeff_mk]
  simp

theorem c_odd {n : ℕ} (ho : Odd n) : c n = 0 := by
  have h := congrArg (coeff n) even_series
  rw [evalNegHom, coeff_rescale, ho.neg_one_pow, neg_one_mul] at h
  exact eq_zero_of_neg_eq h

private theorem coeff_B (n : ℕ) : coeff n B = b n := by
  simp [B, b, bernoulliPowerSeries, mul_div_assoc]

private theorem coeff_neg_exp (n : ℕ) : coeff n (evalNegHom (exp ℚ)) = e n := by
  simp [e, evalNegHom, div_eq_mul_inv]

theorem convolution (n : ℕ) :
    b n = ∑ k ∈ range (n+1), c k * e (n-k) := by
  have he : B = series * evalNegHom (exp ℚ) := by
    rw [series, mul_assoc, exp_mul_exp_neg_eq_one, mul_one]
  rw [← coeff_B, he, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_neg_exp, c]

/-- A weighted finite correction of a sequence of polylogarithm values. -/
def transform (a : ℕ → ℚ) (x : ℝ) (L : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, (a j : ℂ) * (x : ℂ)^j * L (n-j)

theorem correction (n : ℕ) (x : ℝ) (L : ℕ → ℂ) :
    transform b x L n = transform c x (transform e x L) n := by
  let f := fun k j : ℕ =>
    (c k : ℂ) * (x : ℂ)^k * ((e j : ℂ) * (x : ℂ)^j * L (n-k-j))
  calc
    _ = ∑ m ∈ range n, ∑ k ∈ range (m+1), f k (m-k) := by
      rw [transform]
      refine sum_congr rfl fun m _ => ?_
      rw [convolution]
      push_cast
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have h : k + (m-k) = m := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
      dsimp only [f]
      rw [Nat.sub_sub, h, ← show (x : ℂ)^k * (x : ℂ)^(m-k) = (x : ℂ)^m by rw [← pow_add, h]]
      ring
    _ = ∑ k ∈ range n, ∑ j ∈ range (n-k), f k j := sum_range_diag_flip n f
    _ = _ := by simp only [transform, mul_sum, f]

theorem zagier_eq (n : ℕ) (z : ℂ) :
    PeriodCriterion.zagier n z = PeriodCriterion.component n
      (transform c (Real.log ‖z‖)
        (transform e (Real.log ‖z‖) (fun j => PeriodCriterion.polylog j z)) n) := by
  rw [← correction, PeriodCriterion.zagier, transform]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [PeriodCriterion.correction_eq, b]
  push_cast
  rfl

/-- Component projection commutes with the correction since its odd terms vanish.
No convergence hypothesis on the sequence of complex values is needed. -/
theorem projected (n : ℕ) (x : ℝ) (L : ℕ → ℂ) :
    PeriodCriterion.component n (transform b x L n) =
      ∑ j ∈ range n, (c j : ℝ) *
        (x^j * PeriodCriterion.component (n-j) (transform e x L (n-j))) := by
  rw [correction, transform]
  have hsum (f : ℕ → ℂ) : PeriodCriterion.component n (∑ i ∈ range n, f i) =
      ∑ i ∈ range n, PeriodCriterion.component n (f i) := by
    by_cases hn : Even n <;> simp [PeriodCriterion.component, hn]
  rw [hsum]
  refine sum_congr rfl fun j hj => ?_
  rcases Nat.even_or_odd j with he | ho
  · have h : Even (n-j) ↔ Even n := by
      have hj' := mem_range.mp hj
      rw [Nat.even_iff] at he
      rw [Nat.even_iff, Nat.even_iff]
      omega
    by_cases hn : Even n <;>
      simp [PeriodCriterion.component, h, hn, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow, mul_assoc]
  · simp [c_odd ho, PeriodCriterion.component]

#print axioms projected
#print axioms c_zero
#print axioms c_odd
#print axioms convolution
#print axioms correction
#print axioms zagier_eq
end ZagierBernoulli
