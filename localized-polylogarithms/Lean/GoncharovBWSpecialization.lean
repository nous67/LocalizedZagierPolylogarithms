import GoncharovBWPath
import GoncharovBWDeriv
import GoncharovBWLog

/-!
# The Bloch–Wigner period kills every weight-two specialization relation

All hypotheses of family_const are discharged by the differential and
the two logarithmic linear forms. This does not require an input about
the existence of a regulator or the dimension of a primitive space.
-/

noncomputable section
open scoped Classical TensorProduct Topology
open Filter GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
variable {F : Type} [Field F] (σ : F →+* ℂ)

theorem differential (x : RatFunc F) :
    ∀ᶠ z in cofinite, ∃ T : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => globalPeriod 2 (ev σ x w)) T z ∧
      ∀ h : ℂ, T h = action (logNorm σ z) (logDeriv σ z) h
        (Full.d (RatFunc F) ((affine (RatFunc F)).poly 2 x)) := by
  by_cases hx : x = 0
  · subst x
    refine Eventually.of_forall fun z => ⟨0,?_,?_⟩
    · simpa only [ev_zero] using (hasFDerivAt_const (𝕜:=ℝ) (globalPeriod 2 0) z)
    intro h
    simp [action_poly,Full.log_zero,Full.log_one]
  by_cases hx' : x = 1
  · subst x
    refine Eventually.of_forall fun z => ⟨0,?_,?_⟩
    · simpa only [ev_one] using (hasFDerivAt_const (𝕜:=ℝ) (globalPeriod 2 1) z)
    intro h
    simp [action_poly,Full.log_zero,Full.log_one]
  filter_upwards [ev_regular σ x hx,ev_regular σ (1-x) (sub_ne_zero.mpr (Ne.symm hx'))]
    with z h₀ h₁
  have he := ev_one_sub σ z x h₀.1
  have hu : ev σ x z ≠ 1 := (sub_ne_zero.mp (he ▸ h₁.1 : 1-ev σ x z ≠ 0)).symm
  exact diff_chain σ x z _ _ h₀.1 (D_deriv h₀.1 hu) (logNorm_log σ z x h₀.1)
    (by rw [logNorm_log σ z _ h₁.1,he]) (logDeriv_log σ z x h₀.1)
    (by rw [logDeriv_log σ z _ h₁.1,deriv_one_sub σ z x h₀.1,he])

theorem family (c : RatFunc F →₀ ℚ)
    (hd : Full.d (RatFunc F) (∑ x ∈ c.support, c x • (affine (RatFunc F)).poly 2 x) = 0)
    (a b : ℂ) : (∑ x ∈ c.support, c x • globalPeriod 2 (ev σ x a)) =
      ∑ x ∈ c.support, c x • globalPeriod 2 (ev σ x b) :=
  family_const (fun x w => globalPeriod 2 (ev σ x w)) (period_continuous σ)
    (logNorm σ) (logDeriv σ) (differential σ) c hd a b

theorem specialization (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 2)
    (hd : cutMod (R 1 (RatFunc F)) y = 0) :
    affineD σ D_reflect (atPoint (0:F) y) = affineD σ D_reflect (atPoint (1:F) y) :=
  endpoints σ D_reflect (family σ) y hy hd 0 1

end GoncharovBW
#print axioms GoncharovBW.differential
#print axioms GoncharovBW.family
#print axioms GoncharovBW.specialization
