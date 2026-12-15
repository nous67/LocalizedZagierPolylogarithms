import GoncharovTriDerivBasic
import GoncharovBWDerivInv

/-!
# Inversion and the global trilogarithm differential

The weight-two period changes sign under inversion. The argument
differential changes sign as well, and the real logarithmic terms
transform together to leave the full weight-three differential invariant.
The two closed regions have matching derivatives on their common circle.
-/
noncomputable section
open ZagierIntegral Set
open scoped Topology
namespace GoncharovBW
set_option maxHeartbeats 1800000

theorem T_inv (z : ℂ) : globalPeriod 3 z⁻¹ = globalPeriod 3 z := by
  rw [globalPeriod_inv]
  norm_num

theorem dT_inv {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (h : ℂ) :
    dT z⁻¹ (h * -(z^2)⁻¹) = dT z h := by
  have hn := sub_ne_zero.mpr h1.symm
  have hv : 1 - z⁻¹ = -(1-z)/z := by field_simp; ring
  have ha : -(h * -(z^2)⁻¹) / (1-z⁻¹) = -h/(1-z) - h/z := by
    rw [hv]
    field_simp
    ring
  have hb : h * -(z^2)⁻¹ / z⁻¹ = -(h/z) := by field_simp
  rw [dT_apply,dT_apply,D_inv,ha,hb,hv,norm_inv,Real.log_inv,norm_div,norm_neg,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hz),
    Complex.sub_re,Complex.neg_re,Complex.neg_im]
  ring

theorem T_exterior_of {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hc : HasFDerivWithinAt (globalPeriod 3) (dT z⁻¹) {w : ℂ | ‖w‖ ≤ 1} z⁻¹) :
    HasFDerivWithinAt (globalPeriod 3) (dT z) {w : ℂ | 1 ≤ ‖w‖} z := by
  let L := ((1 : ℂ →L[ℂ] ℂ).smulRight (-(z^2)⁻¹)).restrictScalars ℝ
  have hi : HasFDerivAt (fun w : ℂ => w⁻¹) L z := (hasFDerivAt_inv hz).restrictScalars ℝ
  have hm : MapsTo (fun w : ℂ => w⁻¹) {w | 1 ≤ ‖w‖} {w | ‖w‖ ≤ 1} := by
    intro w hw
    change ‖w⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have hd := hc.comp z hi.hasFDerivWithinAt hm
  have he : (dT z⁻¹).comp L = dT z := by
    ext h
    exact dT_inv hz h1 h
  have hf : globalPeriod 3 ∘ (fun w : ℂ => w⁻¹) = globalPeriod 3 := by
    funext w
    exact T_inv w
  rwa [he,hf] at hd

theorem T_deriv_of
    (closed : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 → ‖w‖ ≤ 1 →
      HasFDerivWithinAt (globalPeriod 3) (dT w) {t : ℂ | ‖t‖ ≤ 1} w)
    {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt (globalPeriod 3) (dT z) z := by
  have outside (h : 1 ≤ ‖z‖) := T_exterior_of hz h1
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
#print axioms T_inv
#print axioms dT_inv
#print axioms T_exterior_of
#print axioms T_deriv_of
