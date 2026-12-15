import GoncharovClosedDiscHodge

/-!
# The Fourier boundary values of the KRS scalar expression

At exp(iθ), positive powers of the logarithm of the norm vanish. This
includes the multiplier of the series of order one. No interpretation
of that conditionally convergent series on the unit circle is needed.
All surviving series are absolutely summable, and the constant below
is the one in the display following KRS Lemma 7.4 (arXiv:2608.26392v1).
-/
noncomputable section
open scoped Classical
open PeriodCriterion ZagierIntegral Finset
namespace GoncharovPeriod.KRS
set_option maxHeartbeats 3400000

/-- Indexing from zero gives frequencies 1, 2, ... -/
def circleTerm (n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  let k : ℝ := ((j+1:ℕ):ℝ)
  if Even n then Real.sin (k * θ) / k^n else Real.cos (k * θ) / k^n

def circleSeries (n : ℕ) (θ : ℝ) : ℝ := ∑' j, circleTerm n θ j

theorem circleTerm_eq (n : ℕ) (θ : ℝ) (j : ℕ) :
    circleTerm n θ j = component n (term n (Complex.exp ((θ:ℂ) * Complex.I)) j) := by
  have hd : ((j+1:ℕ) : ℂ)^n = ((((j+1:ℕ) : ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
  have he : Complex.exp ((θ:ℂ) * Complex.I) ^ (j+1) =
      Complex.exp (((((j+1:ℕ):ℝ) * θ : ℝ):ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  simp only [circleTerm,component,term,hd,he,Complex.div_ofReal_im,Complex.div_ofReal_re,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]

theorem circle_hasSum {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    HasSum (circleTerm n θ) (globalPeriod n (Complex.exp ((θ:ℂ) * Complex.I))) := by
  rw [funext (circleTerm_eq n θ)]
  exact globalPeriod_unit_series hn (Complex.norm_exp_ofReal_mul_I θ)

theorem circle_abs {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    Summable (fun j => |circleTerm n θ j|) :=
  (circle_hasSum hn θ).summable.abs

theorem zagier_circle {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    zagier n (Complex.exp ((θ:ℂ) * Complex.I)) = circleSeries n θ := by
  rw [← globalPeriod_closed n (Complex.norm_exp_ofReal_mul_I θ).le]
  exact (circle_hasSum hn θ).tsum_eq.symm

/-- Even arbitrary substitutions for all lower orders give the same
series on the boundary, including the order-one term. -/
theorem singleValued_unit_substitute {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    (L : ℕ → ℂ) (h : L n = polylog n z) :
    projection n (∑ k ∈ range n, (beta k : ℂ) * (Real.log ‖z‖ : ℂ)^k * L (n-k)) =
      singleValued n z := by
  unfold singleValued
  apply congrArg (projection n)
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · rw [hj,Nat.sub_zero,h]
  · simp [hz,zero_pow hj]

theorem singleValued_circle {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    singleValued n (Complex.exp ((θ:ℂ) * Complex.I)) = phase n * (circleSeries n θ : ℂ) := by
  rw [singleValued_eq,projected,zagier_circle hn]

/-- The coefficient of the circle series before Hodge normalization. -/
def circleFactor (n : ℕ) : ℂ :=
  (2:ℂ) ^ (3 - 2*(n:ℤ)) * (Nat.choose (2*n-3) (n-1) : ℂ)

theorem circle_factor_eq {n : ℕ} (hn : 2 ≤ n) :
    circleFactor n = ((4:ℂ)^(n-1))⁻¹ * (Nat.choose (2*n-3) (n-1) : ℂ) * 2 := by
  have he : (3:ℤ) - 2*(n:ℤ) = -(↑(2*(n-1):ℕ):ℤ) + 1 := by omega
  rw [circleFactor,he,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),zpow_neg,zpow_natCast,
    zpow_one,pow_mul,show (2:ℂ)^2 = 4 by norm_num]
  ring

theorem levin_circle {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    levin n (Complex.exp ((θ:ℂ) * Complex.I)) =
      circleFactor n * phase n * (circleSeries n θ : ℂ) := by
  rw [levin,Finset.sum_eq_single_of_mem 0
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,(show Even (0:ℕ) from ⟨0,rfl⟩)⟩)]
  · rw [Nat.sub_zero,Nat.sub_zero,singleValued_circle hn,circle_factor_eq hn]
    norm_num
    ring
  intro k _ hk
  simp [Complex.norm_exp_ofReal_mul_I,zero_pow hk]

theorem normalized_circle {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    normalized n (Complex.exp ((θ:ℂ) * Complex.I)) = circleSeries n θ := by
  rw [normalized,zagier_circle hn]
  refine (add_eq_left.mpr (sum_eq_zero (fun j hj => ?_)))
  have hj' := mem_range.mp hj
  have hne : n - (j+2) ≠ 0 := by omega
  simp [Complex.norm_exp_ofReal_mul_I,zero_pow hne]

theorem literal_circle {n : ℕ} (hn : 2 ≤ n) (a θ : ℝ) :
    literal n a (Complex.exp ((θ:ℂ) * Complex.I)) =
      lead n a * (circleSeries n θ : ℂ) := by
  rw [literal_eq hn,expansion_eq n hn,normalized_circle hn]

/-- The two branches of the displayed formula on p.59, expanded with
positive frequencies and the complex coefficient 2^(3−2n). -/
theorem levin_circle_explicit {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    levin n (Complex.exp ((θ:ℂ) * Complex.I)) =
      (2:ℂ) ^ (3 - 2*(n:ℤ)) * (Nat.choose (2*n-3) (n-1) : ℂ) *
        (if Even n then Complex.I * ((∑' j : ℕ,
           Real.sin (((j+1:ℕ):ℝ) * θ) / ((j+1:ℕ):ℝ)^n : ℝ) : ℂ)
         else ((∑' j : ℕ,
           Real.cos (((j+1:ℕ):ℝ) * θ) / ((j+1:ℕ):ℝ)^n : ℝ) : ℂ)) := by
  rw [levin_circle hn,mul_assoc]
  by_cases he : Even n <;> simp only [circleFactor,phase,circleSeries,circleTerm,he,
    if_false,if_true,one_mul]

end GoncharovPeriod.KRS
open GoncharovPeriod.KRS
#print axioms circleTerm_eq
#print axioms circle_hasSum
#print axioms circle_abs
#print axioms singleValued_unit_substitute
#print axioms levin_circle
#print axioms levin_circle_explicit
#print axioms normalized_circle
#print axioms literal_circle
