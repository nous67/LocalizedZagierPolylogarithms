import Mathlib

/-!
# An explicit first-order Fourier decay bound

Translation by half a period changes the sign of the oscillatory
integral. The difference of the two translates is supported on the
enlarged ball and bounded by the Lipschitz constant times the shift.
-/
noncomputable section
open MeasureTheory Metric
open scoped FourierTransform RealInnerProductSpace
namespace FirstDecay

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {f : V → ℂ} {R L : ℝ}

theorem sharp (hf : Continuous f) (hs : ∀ x : V, R < ‖x‖ → f x = 0)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖) {w : V} (hw : 1 ≤ ‖w‖) :
    ‖𝓕 f w‖ ≤ volume.real (closedBall (0 : V) (R+1)) * L / (4*‖w‖) := by
  have hw0 := zero_lt_one.trans_le hw
  have hne : w ≠ 0 := norm_pos_iff.mp hw0
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro' (isCompact_closedBall (0:V) R) isClosed_closedBall ?_
    intro x hx
    exact hs _ (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx)
  let u := (1 / (2 * ‖w‖^2) : ℝ) • w
  have hu : ‖u‖ = 1 / (2 * ‖w‖) := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have hu' : ‖u‖ ≤ 1 := by
    rw [hu,div_le_iff₀ (by positivity)]
    linarith
  let S := closedBall (0:V) (R+1)
  let G := fun x : V => 𝐞 (-⟪x,w⟫) • (f x - f (x+u))
  have he : 𝓕 f w = (1 / (2:ℂ)) • ∫ x in S, G x := by
    rw [Real.fourierIntegral_eq,
      fourierIntegral_eq_half_sub_half_period_translate hne (hf.integrable_of_hasCompactSupport hc)]
    suffices (∫ x in S, G x) = ∫ x, G x by rw [this]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₁ : R + 1 < ‖x‖ := by simpa only [S,mem_closedBall,dist_zero_right,not_le] using hx
    have h₂ : R < ‖x+u‖ := by
      have h₃ := norm_sub_le (x+u) u
      rw [add_sub_cancel_right] at h₃
      linarith
    simp only [G,hs x (by linarith),hs (x+u) h₂,sub_zero,smul_zero]
  have hb : ‖∫ x in S, G x‖ ≤ L * ‖u‖ * volume.real S := by
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top ?_
    intro x _
    rw [show G x = _ from rfl,Circle.norm_smul]
    simpa only [sub_add_cancel_left,norm_neg] using hl x (x+u)
  rw [he,norm_smul,show ‖(1/(2:ℂ))‖ = (2:ℝ)⁻¹ by simp]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq ?_
  rw [hu]
  unfold S
  ring

theorem bound (hf : Continuous f) (hs : ∀ x : V, R < ‖x‖ → f x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖) {w : V} (hw : 1 ≤ ‖w‖) :
    ‖𝓕 f w‖ ≤ volume.real (closedBall (0 : V) (R+1)) * L / ‖w‖ :=
  (sharp hf hs hl hw).trans (div_le_div_of_nonneg_left
    (mul_nonneg measureReal_nonneg hL) (zero_lt_one.trans_le hw) (by linarith))

theorem support (hf : Continuous f) (hs : Function.support f ⊆ closedBall (0 : V) R)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖) {w : V} (hw : 1 ≤ ‖w‖) :
    ‖𝓕 f w‖ ≤ volume.real (closedBall (0 : V) (R+1)) * L / ‖w‖ := by
  apply bound hf _ hL hl hw
  intro x hx
  by_contra hne
  exact not_le_of_gt hx (by simpa only [mem_closedBall,dist_zero_right] using hs hne)

end FirstDecay
#print axioms FirstDecay.sharp
#print axioms FirstDecay.bound
#print axioms FirstDecay.support
