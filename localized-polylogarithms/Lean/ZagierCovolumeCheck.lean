import ZagierRegulator

/-!
# Absolute covolume and the signed regulator identity

The rational coefficient absorbs the orientation of the regulator.
Changing the rational basis divides the coefficient in the absolute
covolume formula by the absolute determinant of the basis change.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace Zagier
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4100

theorem absolute_iff_signed (z s p d : ℝ) (hs : s ≠ 0) :
    (∃ a : ℚ, a ≠ 0 ∧ z * s = (a:ℝ) * p * |d|) ↔
    (∃ a : ℚ, a ≠ 0 ∧ z = (a:ℝ) * (p / s) * d) := by
  have he (a : ℚ) : z = (a:ℝ) * (p / s) * d ↔ z * s = (a:ℝ) * p * d := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hs]
  simp_rw [he]
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
  · rw [abs_of_nonpos hd]
    constructor <;> rintro ⟨a,ha,h⟩ <;> refine ⟨-a,neg_ne_zero.mpr ha,?_⟩ <;>
      rw [h,Rat.cast_neg] <;> ring

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : Diagram F i)
    (k k' : Basis (Place F (i+2)) ℚ R.K)

def Diagram.absoluteCovolume (a : ℚ) : Prop :=
  (NumberField.dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
    (a:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - Fintype.card (Place F (i+2)))) *
      |(basis F i).det (fun j => R.reg (k j))|

theorem Diagram.regulator_det_change :
    (basis F i).det (fun j => R.reg (k' j)) =
      (k.det k' : ℝ) * (basis F i).det (fun j => R.reg (k j)) := by
  obtain ⟨r,hr⟩ := R.extend F i
  simpa only [LinearEquiv.coe_coe,hr] using
    IntegralCycles.regulator_change k (basis F i) r.toLinearMap k'

theorem Diagram.absolute_change (a : ℚ) :
    R.absoluteCovolume F i k' a ↔ R.absoluteCovolume F i k (a * |k.det k'|) := by
  unfold Diagram.absoluteCovolume
  rw [R.regulator_det_change F i k k',abs_mul,Rat.cast_mul,Rat.cast_abs]
  rw [← mul_assoc,mul_right_comm (a:ℝ) _ |(k.det k' : ℝ)|]

theorem Diagram.absolute_change_div (a : ℚ) :
    R.absoluteCovolume F i k a ↔ R.absoluteCovolume F i k' (a / |k.det k'|) := by
  rw [R.absolute_change F i k k',div_mul_cancel₀ _ (abs_ne_zero.mpr (k.isUnit_det k').ne_zero)]

theorem Diagram.borel_iff_absolute :
    R.borel F i ↔ ∃ a : ℚ, a ≠ 0 ∧ R.absoluteCovolume F i k a := by
  have hs : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  have href : R.borel F i ↔ ∃ a : ℚ, a ≠ 0 ∧ R.absoluteCovolume F i R.k a :=
    (absolute_iff_signed _ _ _ _ hs).symm
  rw [href]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,div_ne_zero ha (abs_ne_zero.mpr (R.k.isUnit_det k).ne_zero),
      (R.absolute_change_div F i R.k k a).mp h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,mul_ne_zero ha (abs_ne_zero.mpr (R.k.isUnit_det k).ne_zero),
      (R.absolute_change F i R.k k a).mp h⟩

/-- The exponent is N times the difference of the field degree and
the number of retained archimedean places, for N = i + 2. -/
theorem Diagram.borel_of_absolute (a : ℚ) (ha : a ≠ 0)
    (h : (NumberField.dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
      (a:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - Fintype.card (Place F (i+2)))) *
        |(basis F i).det (fun j => R.reg (k j))|) :
    R.borel F i :=
  (R.borel_iff_absolute F i k).mpr ⟨a,ha,h⟩

end Zagier
#print axioms Zagier.absolute_iff_signed
#print axioms Zagier.Diagram.regulator_det_change
#print axioms Zagier.Diagram.absolute_change
#print axioms Zagier.Diagram.absolute_change_div
#print axioms Zagier.Diagram.borel_iff_absolute
#print axioms Zagier.Diagram.borel_of_absolute
