import ZagierRadial

/-!
# Continuity of the Bloch–Wigner dilogarithm on the sphere

On the closed disk the logarithm correction involves only the imaginary
part of the complex logarithm. It is bounded by π near 1 and vanishes
linearly near 0. Inversion extends continuity to the other chart.
-/
noncomputable section
open Bornology Filter PeriodCriterion ZagierIntegral
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 1300000

theorem D_zero : globalPeriod 2 0 = 0 := by
  have h := globalPeriod_inv 2 0
  norm_num at h
  linarith

theorem D_one : globalPeriod 2 1 = 0 := by
  have h := globalPeriod_inv 2 1
  norm_num at h
  linarith

theorem formula {z : ℂ} (hz : ‖z‖ ≤ 1) :
    globalPeriod 2 z = (polylog 2 z).im + Real.log ‖z‖ * (Complex.log (1-z)).im := by
  rcases hz.eq_or_lt with h|h
  · rw [globalPeriod_unit (by decide : 1 < 2) h]
    simp [component,h]
  · rw [globalPeriod_closed 2 h.le,zagier,Finset.sum_range_succ,Finset.sum_range_one,correction_one,
      show correction 0 z = 1 by simp [correction_eq]]
    norm_num [component,polylog_one h,Complex.mul_im]

private theorem corr_zero :
    ContinuousAt (fun z : ℂ => Real.log ‖z‖ * (Complex.log (1-z)).im) 0 := by
  rw [ContinuousAt,norm_zero,Real.log_zero,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => 3/2 * |‖z‖ * Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,zero_mul,abs_zero,mul_zero] using
      ((continuous_const (y := (3/2:ℝ))).mul
       (Real.continuous_mul_log.comp (continuous_norm (E := ℂ))).abs).tendsto 0
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1/2))] with z hz
  have hb : ‖Complex.log (1-z)‖ ≤ (3/2) * ‖z‖ := by
    simpa [sub_eq_add_neg] using
      Complex.norm_log_one_add_half_le_self (z := -z) (by simpa using hz.le)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg z)]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hb)
    (abs_nonneg (Real.log ‖z‖))).trans_eq (by ring)

private theorem corr_one :
    ContinuousAt (fun z : ℂ => Real.log ‖z‖ * (Complex.log (1-z)).im) 1 := by
  rw [ContinuousAt,norm_one,Real.log_one,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => |Real.log ‖z‖| * Real.pi) (𝓝 1) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => |Real.log ‖z‖| * Real.pi) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) ht
  rw [Real.norm_eq_abs,abs_mul,Complex.log_im]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

theorem continuous_D : Continuous (globalPeriod 2) := by
  have hd : ContinuousOn (globalPeriod 2) {z : ℂ | ‖z‖ ≤ 1} := by
    have hp := Complex.continuous_im.comp_continuousOn'
      (polylog_continuous_closed (by decide : 1 < 2))
    intro z hz
    rcases eq_or_ne z 0 with rfl|h0
    · exact ((hp 0 hz).add corr_zero.continuousWithinAt).congr
        (fun _ hx => formula hx) (formula hz)
    rcases eq_or_ne z 1 with rfl|h1
    · exact ((hp 1 hz).add corr_one.continuousWithinAt).congr
        (fun _ hx => formula hx) (formula hz)
    have ho : IsOpen {w : ℂ | w ≠ 0 ∧ w ≠ 1} :=
      (isOpen_ne_fun continuous_id continuous_const).inter
        (isOpen_ne_fun continuous_id continuous_const)
    exact ((globalPeriod_continuous (by decide : 1 < 2) z ⟨h0,h1⟩).continuousAt
      (ho.mem_nhds ⟨h0,h1⟩)).continuousWithinAt
  have hu : ContinuousOn (globalPeriod 2) {z : ℂ | 1 ≤ ‖z‖} := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z | 1 ≤ ‖z‖} :=
      continuousOn_id.inv₀ (fun z hz => norm_pos_iff.mp (zero_lt_one.trans_le hz))
    refine (continuousOn_const.mul (hd.comp' hi ?_)).congr
      (fun z _ => globalPeriod_inversion 2 z)
    intro z hz
    change ‖z⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have he : {z : ℂ | ‖z‖ ≤ 1} ∪ {z | 1 ≤ ‖z‖} = Set.univ :=
    Set.eq_univ_of_forall fun z => le_total ‖z‖ 1
  rw [← continuousOn_univ,← he]
  exact hd.union_of_isClosed hu (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)

theorem tendsto_D_infty :
    Tendsto (globalPeriod 2) (cobounded ℂ) (𝓝 0) := by
  have ht := ((continuous_D.tendsto 0).comp tendsto_inv₀_cobounded).const_mul
    ((-1:ℝ)^(2+1:ℕ))
  rw [D_zero,mul_zero] at ht
  exact ht.congr (fun z => (globalPeriod_inversion 2 z).symm)

end GoncharovBW
#print axioms GoncharovBW.D_zero
#print axioms GoncharovBW.D_one
#print axioms GoncharovBW.formula
#print axioms GoncharovBW.continuous_D
#print axioms GoncharovBW.tendsto_D_infty
