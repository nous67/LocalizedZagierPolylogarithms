import KroneckerPoisson

/-! Absolute convergence of the binary Epstein series at every integer
weight at least two. The zero index contributes zero by field inversion. -/
noncomputable section
open Filter Real Asymptotics Topology MeasureTheory Set
namespace HigherKronecker.Analytic.Binary
set_option maxHeartbeats 1600000

variable {b : ℝ} {n : ℕ}

theorem form_nonneg (hb : 0 < b) (u : ℝ) (l : Lattice) : 0 ≤ form b u l := by
  unfold form
  positivity

theorem form_zero (hb : 0 < b) (u : ℝ) (l : Lattice) : form b u l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra he
    obtain ⟨c,hc,hc'⟩ := coercive hb u
    have hv := mul_pos hc (zero_lt_one.trans_le (gap l he))
    have hh := hc' l
    rw [h,mul_zero] at hh
    exact hv.not_ge hh
  · rintro rfl; simp [form]

def major (n : ℤ) : ℝ := 1 / (1+(n:ℝ)^2)

theorem summable_major : Summable major := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable fun n : ℕ => major (n:ℤ) := by
    rw [← summable_nat_add_iff 1]
    apply Summable.of_nonneg_of_le (fun _ => by unfold major; positivity) _
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by omega)))
    intro n
    simp only [major,Int.cast_natCast]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨h,by simpa [major] using h⟩

theorem summable_weights (hb : 0 < b) (u : ℝ) (hn : 2 ≤ n) :
    Summable fun l : Lattice => 1 / form b u l ^ n := by
  obtain ⟨c,hc,h⟩ := coercive hb u
  have hpos : 0 ≤ major := fun k => by unfold major; positivity
  let C := (π/c)^n * 4
  have hs := (summable_major.mul_of_nonneg summable_major hpos hpos).mul_left C
  apply Summable.of_nonneg_of_le (fun l => one_div_nonneg.mpr (pow_nonneg (form_nonneg hb u l) n)) _ hs
  intro l
  have hC : 0 < C := by unfold C; positivity
  by_cases hl : l = 0
  · rw [(form_zero hb u l).mpr hl,zero_pow (by omega : n ≠ 0),div_zero]
    exact mul_nonneg hC.le (mul_nonneg (hpos _) (hpos _))
  have hgap := gap l hl
  have hN := zero_lt_one.trans_le hgap
  have hf := (form_nonneg hb u l).lt_of_ne (Ne.symm (mt (form_zero hb u l).mp hl))
  have hxy : (1+(l.1:ℝ)^2) * (1+(l.2:ℝ)^2) ≤ normSq l ^ n * 4 := by
    calc
      _ ≤ (2*normSq l) * (2*normSq l) := by
        unfold normSq at *
        exact mul_le_mul (by nlinarith [sq_nonneg (l.2:ℝ)]) (by nlinarith [sq_nonneg (l.1:ℝ)])
          (by positivity) (by positivity)
      _ = normSq l ^ 2 * 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgap hn) (by norm_num)
  have hN' : normSq l ≤ (π/c)*form b u l := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact h l
  have hh : (1+(l.1:ℝ)^2) * (1+(l.2:ℝ)^2) ≤ C * form b u l ^ n := by
    apply hxy.trans
    unfold C
    rw [mul_right_comm _ 4,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN.le hN' n) (by norm_num)
  unfold major
  rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hh)

end HigherKronecker.Analytic.Binary
#print axioms HigherKronecker.Analytic.Binary.form_zero
#print axioms HigherKronecker.Analytic.Binary.summable_weights
