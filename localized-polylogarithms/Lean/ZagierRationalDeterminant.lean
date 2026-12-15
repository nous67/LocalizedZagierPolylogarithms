import ZagierRoots
import ZagierTotallyReal
import ZagierRationalField
import ZagierRationalZeta

/-!
# The classical zeta determinant over the rationals, without comparison assumptions

In every odd weight at least three the sole column is the integral
cycle 2[-1]. In even weight the determinant is empty and the value
comes from the Bernoulli evaluation. No support near 1/2 or identification
of the full rational algebraic K-group is asserted here.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral ZagierRationalField
open scoped Classical
namespace ZagierRoots
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4200

theorem rational_determinant (i : ℕ) :
    (∀ p : Place ℚ (i+2), sumBoundary ℚ (globalValues ℚ) i
      ((fun _ : Place ℚ (i+2) => witness) p) = 0) ∧
    (basis ℚ i).det (fun _ => classicalColumn ℚ i witness) ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta ℚ (↑(i+2:ℕ)) =
      (((q:ℝ) * PeriodCriterion.scale ℚ (i+2) *
      (basis ℚ i).det (fun _ => classicalColumn ℚ i witness) : ℝ) : ℂ) := by
  refine ⟨fun _ => cycle i,?_⟩
  by_cases he : Even (i+2)
  · letI := ZagierComparison.totally_real_places ℚ (i+2) he
    have hd : (basis ℚ i).det (fun _ => classicalColumn ℚ i witness) = 1 := by
      rw [(basis ℚ i).det_isEmpty]
      rfl
    rw [hd,scale_even _ he]
    simpa using And.intro (one_ne_zero : (1:ℝ) ≠ 0) (even_complex_value (i+2) (by omega) he)
  · have hm : 1 < i+2 := by omega
    have ho := Nat.not_even_iff_odd.mp he
    have hc := card_places (i+2)
    rw [if_neg he] at hc
    rw [det i hc,scale_odd _ he,dedekind_nat _ hm]
    obtain ⟨q,hq,heq⟩ := zeta_period_scalar hm ho
    refine ⟨mul_ne_zero (by norm_num) (globalPeriod_neg_one_ne_zero hm ho),
      q/2,div_ne_zero hq (by norm_num),?_⟩
    rw [heq]
    push_cast
    ring

end ZagierRoots
#print axioms ZagierRoots.rational_determinant
