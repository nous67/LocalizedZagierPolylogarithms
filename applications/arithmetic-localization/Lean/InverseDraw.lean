import BilinearDraw
import GroupLimit

/-! The pointwise inverse estimate (30) for arbitrary independent
weighted blocks over a number field. The threshold is strict. Neither
a bilinear estimate nor the existence of an approximant is an input. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

open ArcHeight
variable {W R V A B Y X Z P : ℝ} {x y : Draw F} {a : 𝓞 F}

theorem inverse (hp : Pair x y W V A B R) (hr : 1 ≤ R) (hv : 1 ≤ V)
    (hw : V^2 ≤ W) (hy : 0 < Y) (ha : a ≠ 0) (hfit : Fit a Y R V W)
    (hx : 0 < X) (hz : 0 < Z) (hvol : X^2 * Z^2 ≤ V^Module.finrank ℚ F)
    (hc : cost F R * (A*B) ≤ P) (hP : P ≤ X)
    (α : UnitAddTorus (Axis F)) (hl : 1 / (X * Z^2) < ‖wave x y a α‖^2) :
    ∃ (θ : F) (β : Axis F → ℝ), α = TorusBox.scaled (center F θ) Y β ∧
      ‖wave x y a α‖^2 * ((Ideal.absNorm (reduced F θ a) : ℝ) * volume F β) ≤ P := by
  let q := ‖wave x y a α‖^2
  let M := Module.finrank ℚ F + 1
  obtain ⟨D,C,U,hC,hU,hb,he,hm⟩ := bilinear hp hr hv hw a
  have hv' := zero_lt_one.trans_le hv
  have hlarge : 2 * C * 3^M * budget F R < q := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hv' (Module.finrank ℚ F))).mp
    calc
      _ ≤ X := he.trans (hc.trans hP)
      _ = 1 / (X * Z^2) * (X^2 * Z^2) := by field_simp
      _ < q * (X^2 * Z^2) := mul_lt_mul_of_pos_right hl (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
  have fit : Fit a Y R V U := fun v => (hfit v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity)) (norm_nonneg _))
  obtain ⟨θ,β,hα,hq⟩ := slope α D hr hv (hw.trans hU) hy
    (Nat.lt_succ_self _) hC ha fit hb hlarge (hm α)
  exact ⟨θ,β,hα,hq.trans (he.trans hc)⟩

theorem pointwise (hp : Pair x y W V A B R) (hr : 1 ≤ R) (hv : 1 ≤ V)
    (hw : V^2 ≤ W) (hy : 0 < Y) (ha : a ≠ 0) (hfit : Fit a Y R V W)
    (hx : 0 < X) (hz : 0 < Z) (hn : Lifts.norm a ≤ Z)
    (hvol : X^2 * Z^2 ≤ V^Module.finrank ℚ F)
    (hc : cost F R * (A*B) ≤ P) (hP : P ≤ X)
    (α : UnitAddTorus (Axis F)) (hl : 1 / (X * Z^2) < ‖wave x y a α‖^2) :
    ∃ (θ : F) (β : Axis F → ℝ), α = TorusBox.scaled (center F θ) Y β ∧
      (Ideal.absNorm (reduced F θ a) : ℝ) * volume F β ≤ X^2 * Z^2 ∧
      size F θ β ≤ X^2 * Z^3 ∧
      ‖wave x y a α‖^2 * size F θ β ≤ P * Ideal.absNorm (divisor F θ a) := by
  obtain ⟨θ,β,hα,hq⟩ := inverse hp hr hv hw hy ha hfit hx hz hvol hc hP α hl
  let r := (Ideal.absNorm (reduced F θ a) : ℝ) * volume F β
  have nr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (volume_one F β))
  have h : r ≤ X^2 * Z^2 := by
    have hh := (mul_le_mul_of_nonneg_right hl.le nr).trans (hq.trans hP)
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hh
    exact hh.trans_eq (by ring)
  have hn' : (Ideal.absNorm (divisor F θ a) : ℝ) ≤ Z :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (mt Ideal.span_singleton_eq_bot.mp ha))) (Ideal.absNorm_dvd_absNorm_of_le le_sup_right))) hn
  refine ⟨θ,β,hα,h,?_,?_⟩
  · rw [height_factor F θ a]
    exact (mul_le_mul hn' h nr hz.le).trans_eq (by ring)
  · rw [height_factor F θ a,mul_comm (Ideal.absNorm _ : ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.pointwise
