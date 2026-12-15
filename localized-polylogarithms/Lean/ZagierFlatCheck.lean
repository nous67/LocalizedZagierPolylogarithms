import ZagierRadial
import ZagierInversionTest

/-!
# A weight-three test of the literal factorial correction

The rational argument 1/2 gives an integral primitive symbol in weight
three. On this symbol the factorial correction with the last term included
differs from the Bernoulli correction. This calculation tests the displayed
formula only, without an identification of either value with a regulator.
-/

noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped TensorProduct
namespace ZagierFlatCheck

/-- The exterior square has repeated entries and there are no complex
places of the rationals. Joint injectivity kills the entire lower symbol. -/
theorem half_two (v : Values ℚ) : s ℚ v 0 (1/2) = 0 := by
  apply ZagierIntegral.inj ℚ v 0
  · rw [δ_two ℚ v _ (by norm_num),ZagierInversion.bot_half_zero]
  · funext p
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr
      (p.property (by norm_num))) (IsTotallyReal.isReal p.val))

theorem half_primitive :
    δ ℚ (globalValues ℚ) 1 (s ℚ (globalValues ℚ) 1 (1/2)) = 0 := by
  rw [δ_succ ℚ (globalValues ℚ) 0 (1/2) (by norm_num),half_two,TensorProduct.zero_tmul]

/-- The literal factorial correction, including the term of order one. -/
def flatThree (z : ℂ) : ℝ :=
  (∑ a ∈ Finset.range 3,
    (((-Real.log ‖z‖)^a / (a.factorial : ℝ) : ℝ) : ℂ) * polylog (3-a) z).re

theorem gap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    flatThree z - globalPeriod 3 z = Real.log ‖z‖ ^ 2 * (polylog 1 z).re / 6 := by
  have hb : bernoulli 2 = 1/6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide),bernoulli'_two]
  rw [globalPeriod_closed 3 hz]
  norm_num [flatThree,zagier,component,Finset.sum_range_succ,correction_eq,hb,
    Nat.factorial,Complex.add_re,Complex.mul_re,pow_two]
  ring

theorem half_gap :
    flatThree (1/2) - globalPeriod 3 (1/2) = Real.log 2 ^ 3 / 6 := by
  have hn : ‖(1/2 : ℂ)‖ < 1 := by norm_num
  rw [gap hn.le,polylog_one hn,show (1 - 1/2 : ℂ) = 1/2 by norm_num,
    Complex.neg_re,Complex.log_re,show ‖(1/2 : ℂ)‖ = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  ring

theorem half_lt : globalPeriod 3 (1/2) < flatThree (1/2) := by
  rw [← sub_pos,half_gap]
  exact div_pos (pow_pos (Real.log_pos (by norm_num)) _) (by norm_num)

theorem half_ne : flatThree (1/2) ≠ globalPeriod 3 (1/2) := half_lt.ne'

/-- The actual period projection has this gap at every weight-three place. -/
theorem primitive_gap (σ : Place ℚ 3) :
    flatThree (σ.val.embedding (1/2)) -
      π ℚ (globalValues ℚ) 1 (s ℚ (globalValues ℚ) 1 (1/2)) σ = Real.log 2 ^ 3 / 6 := by
  rw [π_symbol ℚ (globalValues ℚ) 1 _ (by norm_num)]
  simpa only [globalValues,map_div₀,map_one,map_ofNat] using half_gap

end ZagierFlatCheck
#print axioms ZagierFlatCheck.half_two
#print axioms ZagierFlatCheck.half_primitive
#print axioms ZagierFlatCheck.gap
#print axioms ZagierFlatCheck.half_gap
#print axioms ZagierFlatCheck.half_ne
#print axioms ZagierFlatCheck.primitive_gap
