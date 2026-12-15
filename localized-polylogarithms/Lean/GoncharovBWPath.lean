import GoncharovBWFamily
import GoncharovBWClosedBasic
import GoncharovBWEvalPeriod
import GoncharovBWAffine
import GoncharovPolySpecialize

/-! # The weight-two differential on a rational family -/

noncomputable section
open scoped Classical TensorProduct Topology
open Filter GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type} [Field F] (σ : F →+* ℂ)

theorem diff_chain (x : RatFunc F) (z : ℂ)
    (L : Full.G (RatFunc F) →ₗ[ℚ] ℝ) (M : Full.G (RatFunc F) →ₗ[ℚ] ℂ)
    (hx : ev σ x z ≠ 0)
    (hd : HasFDerivAt (globalPeriod 2) (dBW (ev σ x z)) (ev σ x z))
    (hL : L (Full.log x) = Real.log ‖ev σ x z‖)
    (hL' : L (Full.log (1-x)) = Real.log ‖1-ev σ x z‖)
    (hM : M (Full.log x) = deriv (ev σ x) z / ev σ x z)
    (hM' : M (Full.log (1-x)) = -deriv (ev σ x) z / (1-ev σ x z)) :
    ∃ T : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => globalPeriod 2 (ev σ x w)) T z ∧
      ∀ h : ℂ, T h = action L M h (Full.d (RatFunc F) ((affine (RatFunc F)).poly 2 x)) := by
  have hg := (ev_differentiableAt σ z x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨_,hd.comp z hg,fun h => ?_⟩
  rw [action_poly,hL,hL',hM,hM',ContinuousLinearMap.comp_apply,dBW_apply]
  change Real.log ‖ev σ x z‖ * (-(h * deriv (ev σ x) z) / (1-ev σ x z)).im -
    Real.log ‖1-ev σ x z‖ * (h * deriv (ev σ x) z / ev σ x z).im = _
  rw [mul_div_assoc,← mul_neg, mul_div_assoc]

theorem endpoints (h : ∀ z : ℂ, globalPeriod 2 (1-z) = -globalPeriod 2 z)
    (he : ∀ c : RatFunc F →₀ ℚ,
      Full.d (RatFunc F) (∑ x ∈ c.support, c x • (affine (RatFunc F)).poly 2 x) = 0 →
      ∀ a b : ℂ, (∑ x ∈ c.support, c x • globalPeriod 2 (ev σ x a)) =
      ∑ x ∈ c.support, c x • globalPeriod 2 (ev σ x b))
    (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 2)
    (hd : cutMod (R 1 (RatFunc F)) y = 0) (a b : F) :
    affineD σ h (atPoint a y) = affineD σ h (atPoint b y) := by
  obtain ⟨c,ec⟩ := weight_two_sum _ y hy
  have hz := he c (by rw [ec]; exact cut_zero hd) (σ a) (σ b)
  have hp (u : F) (x : RatFunc F) :
      atPoint u ((affine (RatFunc F)).poly 2 x) =
        (affine F).poly 2 (res (finiteResidue u) x) := atPoint_poly 0 u x
  rw [← ec]
  simpa only [map_sum,map_smul,hp,affineD_poly,ev_at] using hz

end GoncharovBW
#print axioms GoncharovBW.diff_chain
#print axioms GoncharovBW.endpoints
