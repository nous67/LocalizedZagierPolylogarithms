import GoncharovKRSExpansion

/-!
# The scalar expression in KRS §7.1.2

The formal power series fixes the sign of the linear coefficient. The
projection in even weight takes values on the imaginary axis. Levin's
sum uses only even logarithmic degrees from zero to n−2. This file
compares that expression with the expansion used in the formal model.
-/
noncomputable section
open scoped Classical
open Finset PeriodCriterion
namespace GoncharovPeriod.KRS
set_option maxHeartbeats 2200000

open PowerSeries in
def betaSeries : ℚ⟦X⟧ := rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

open PowerSeries in
theorem betaSeries_eq :
    betaSeries * (rescale (2 : ℚ) (exp ℚ) - 1) = (2 : ℚ⟦X⟧) * X := by
  have h := congrArg (rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  simpa [betaSeries, rescale_X] using h

def beta (k : ℕ) : ℚ := PowerSeries.coeff k betaSeries

theorem beta_eq (k : ℕ) : beta k = 2^k * bernoulli k / (k.factorial : ℚ) := by
  simp [beta,betaSeries,bernoulliPowerSeries,mul_div_assoc]

def projection (n : ℕ) (u : ℂ) : ℂ :=
  if Even n then Complex.I * (u.im : ℂ) else (u.re : ℂ)

/-- On the open unit disc use the convergent series for the classical
polylogarithms. -/
def singleValued (n : ℕ) (z : ℂ) : ℂ :=
  projection n (∑ k ∈ range n, (beta k : ℂ) * (Real.log ‖z‖ : ℂ)^k *
    polylog (n-k) z)

theorem singleValued_eq (n : ℕ) (z : ℂ) : singleValued n z = projected n z := by
  have h : (∑ k ∈ range n, (beta k : ℂ) * (Real.log ‖z‖ : ℂ)^k * polylog (n-k) z) =
      ∑ k ∈ range n, (correction k z : ℂ) * polylog (n-k) z := by
    refine sum_congr rfl fun k _ => ?_
    rw [beta_eq,correction_eq]
    push_cast
    rfl
  rw [singleValued,h,projected,zagier]
  by_cases he : Even n <;> simp [projection,phase,component,he]

def levin (n : ℕ) (z : ℂ) : ℂ :=
  ((4 : ℂ)^(n-1))⁻¹ * ∑ k ∈ (Icc 0 (n-2)).filter Even,
    (Nat.choose (2*n-k-3) (n-1) : ℂ) * 2^(k+1) / ((k+1).factorial : ℂ) *
      singleValued (n-k) z * (Real.log ‖z‖ : ℂ)^k

theorem levin_eq {n : ℕ} (hn : 2 ≤ n) (z : ℂ) : levin n z = sharp n z := by
  have hr : Icc 0 (n-2) = range (n-1) := by
    ext k
    rw [mem_Icc,mem_range]
    omega
  have hp : ((4 : ℂ)^(n-1))⁻¹ = 4 / (4:ℂ)^n := by
    apply (eq_div_iff (by norm_num : (4:ℂ)^n ≠ 0)).mpr
    rw [show (4:ℂ)^n = 4^(n-1) * 4 by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
      inv_mul_cancel_left₀ (by norm_num)]
  simp only [levin,hr,hp,sum_filter,singleValued_eq,sharp]

/-- Right side of Lemma 7.4 for the classical symbol, before normalizing. -/
def literal (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)^(n-1) * levin n z

theorem literal_eq {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (z : ℂ) :
    literal n a z = expansion n a z := by
  rw [literal,levin_eq hn,expansion]

end GoncharovPeriod.KRS
#print axioms GoncharovPeriod.KRS.betaSeries_eq
#print axioms GoncharovPeriod.KRS.beta_eq
#print axioms GoncharovPeriod.KRS.singleValued_eq
#print axioms GoncharovPeriod.KRS.levin_eq
#print axioms GoncharovPeriod.KRS.literal_eq
