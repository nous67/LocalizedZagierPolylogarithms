import Mathlib

/-!
# The real trilogarithm three-term identity from its derivative

On the open interval from zero to one half, all three arguments lie
strictly inside the disk and avoid zero. The derivative cancels there.
Continuity and the mean value theorem supply the endpoint values.
-/
noncomputable section
namespace ZagierThree
open Set Real
set_option maxHeartbeats 900000

def slopeD (x : ℝ) : ℝ := log |x| / 3 * (log (1-x)/x + log |x|/(1-x))

private theorem cancel (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    slopeD x + slopeD (1-x) * (-1) + slopeD (-x/(1-x)) * (-1/(1-x)^2) = 0 := by
  have hz : 1 - -x/(1-x) = (1-x)⁻¹ := by
    field_simp
    ring
  unfold slopeD
  rw [abs_of_pos hx,abs_of_pos hy,sub_sub_cancel,abs_div,abs_neg,abs_of_pos hx,
    abs_of_pos hy,log_div hx.ne' hy.ne',hz,log_inv]
  field_simp
  ring

theorem three_derivative_of (g : ℝ → ℝ)
    (hd : ∀ x : ℝ, x ≠ 0 → |x| < 1 → HasDerivAt g (slopeD x) x)
    (x : ℝ) (hx : 0 < x) (hb : x < 1/2) :
    HasDerivAt (fun t => g t + g (1-t) + g (-t/(1-t))) 0 x := by
  have hy : 0 < 1-x := by linarith
  have h1 := hd x hx.ne' (by rw [abs_of_pos hx]; linarith)
  have h2 := hd (1-x) hy.ne' (by rw [abs_of_pos hy]; linarith)
  have h3 := hd (-x/(1-x)) (div_ne_zero (neg_ne_zero.mpr hx.ne') hy.ne') (by
    rw [abs_div,abs_neg,abs_of_pos hx,abs_of_pos hy,div_lt_iff₀ hy]; linarith)
  have hu : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hv : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have hw : HasDerivAt (fun t : ℝ => -t/(1-t)) (-1/(1-x)^2) x := by
    have he : -1 * (1-x) - -x * -1 = -1 := by ring
    simpa only [he] using hv.fun_div hu hy.ne'
  rw [← cancel x hx hy]
  exact (h1.add (h2.comp x hu)).add (h3.comp x hw)

theorem three_identity_of (g : ℝ → ℝ)
    (hd : ∀ x : ℝ, x ≠ 0 → |x| < 1 → HasDerivAt g (slopeD x) x)
    (hc : Continuous g) (hz : g 0 = 0) (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    g x + g (1-x) + g (-x/(1-x)) = g 1 := by
  let H := fun t : ℝ => g t + g (1-t) + g (-t/(1-t))
  have h0 : H 0 = g 1 := by simp [H,hz]
  rcases hx.eq_or_lt with he|hp
  · exact he ▸ h0
  have hu : ContinuousOn (fun t : ℝ => 1-t) (Icc 0 x) :=
    (continuous_const.sub continuous_id).continuousOn
  have hv : ContinuousOn (fun t : ℝ => -t/(1-t)) (Icc 0 x) :=
    continuous_id.neg.continuousOn.div hu (fun t ht => by linarith [ht.2])
  have ht : ContinuousOn H (Icc 0 x) :=
    (hc.continuousOn.add (hc.comp_continuousOn hu)).add (hc.comp_continuousOn hv)
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hp ht
    (fun t h => three_derivative_of g hd t h.1 (h.2.trans_le hb))
  have hd0 := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hp.ne')
  exact (sub_eq_zero.mp hd0).trans h0

end ZagierThree
#print axioms ZagierThree.three_derivative_of
#print axioms ZagierThree.three_identity_of
