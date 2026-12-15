import GoncharovBWClosedBasic

/-!
# Inversion and the differential of the Bloch–Wigner dilogarithm

The inversion formula for the period and the pullback identity for the
differential transfer the derivative from the closed disk to its closed
exterior. At a point of norm one the two within-derivatives agree.
-/
noncomputable section
open ZagierIntegral Set
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 1600000

theorem D_inv (z : ℂ) : globalPeriod 2 z⁻¹ = -globalPeriod 2 z := by
  rw [globalPeriod_inv]
  norm_num

theorem dBW_inv {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (h : ℂ) :
    dBW z⁻¹ (h * -(z^2)⁻¹) = -dBW z h := by
  have hn := sub_ne_zero.mpr h1.symm
  have hv : 1 - z⁻¹ = -(1-z)/z := by field_simp; ring
  have ha : -(h * -(z^2)⁻¹) / (1-z⁻¹) = -h/(1-z) - h/z := by
    rw [hv]
    field_simp
    ring
  have hb : h * -(z^2)⁻¹ / z⁻¹ = -(h/z) := by field_simp
  rw [dBW_apply,dBW_apply,ha,hb,hv,norm_inv,Real.log_inv,norm_div,norm_neg,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hz),
    Complex.sub_im,Complex.neg_im]
  ring

theorem dBW_reflect (z h : ℂ) : dBW (1-z) (-h) = -dBW z h := by
  rw [dBW_apply,dBW_apply,sub_sub_cancel,neg_neg]
  ring

theorem D_exterior_of {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hc : HasFDerivWithinAt (globalPeriod 2) (dBW z⁻¹) {w : ℂ | ‖w‖ ≤ 1} z⁻¹) :
    HasFDerivWithinAt (globalPeriod 2) (dBW z) {w : ℂ | 1 ≤ ‖w‖} z := by
  let L := ((1 : ℂ →L[ℂ] ℂ).smulRight (-(z^2)⁻¹)).restrictScalars ℝ
  have hi : HasFDerivAt (fun w : ℂ => w⁻¹) L z := (hasFDerivAt_inv hz).restrictScalars ℝ
  have hm : MapsTo (fun w : ℂ => w⁻¹) {w | 1 ≤ ‖w‖} {w | ‖w‖ ≤ 1} := by
    intro w hw
    change ‖w⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have hd := hc.comp z hi.hasFDerivWithinAt hm
  have he : (dBW z⁻¹).comp L = -dBW z := by
    ext h
    exact dBW_inv hz h1 h
  have hf : globalPeriod 2 ∘ (fun w : ℂ => w⁻¹) = -(globalPeriod 2) := by
    funext w
    exact D_inv w
  rw [he,hf] at hd
  simpa only [neg_neg] using hd.neg

theorem D_deriv_of
    (closed : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 → ‖w‖ ≤ 1 →
      HasFDerivWithinAt (globalPeriod 2) (dBW w) {t : ℂ | ‖t‖ ≤ 1} w)
    {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt (globalPeriod 2) (dBW z) z := by
  have outside (h : 1 ≤ ‖z‖) := D_exterior_of hz h1
    (closed (inv_ne_zero hz) (inv_ne_one.mpr h1) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h))
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · exact (closed hz h1 h.le).hasFDerivAt
      (Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
        (fun w hw => (show ‖w‖ < 1 from hw).le))
  · have he : {w : ℂ | ‖w‖ ≤ 1} ∪ {w : ℂ | 1 ≤ ‖w‖} = univ :=
      eq_univ_of_forall fun w => le_total ‖w‖ 1
    have hd := (closed hz h1 h.le).union (outside h.ge)
    rwa [he,hasFDerivWithinAt_univ] at hd
  · exact (outside h.le).hasFDerivAt
      (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds h)
        (fun w hw => (show 1 < ‖w‖ from hw).le))

end GoncharovBW
open GoncharovBW
#print axioms D_inv
#print axioms dBW_inv
#print axioms dBW_reflect
#print axioms D_exterior_of
#print axioms D_deriv_of
