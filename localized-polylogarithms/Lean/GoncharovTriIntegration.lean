import GoncharovTriTrace
import GoncharovTriEval
import GoncharovTriAction
import GoncharovTriDerivEval
import GoncharovTriProjection

/-!
# Integrating the classical weight-three differential along a rational family

The weight-two slot is evaluated continuously using specialization and
density. The logarithmic slots use linear functionals agreeing with
logarithms and logarithmic derivatives wherever evaluation is regular
and nonzero. No uniform choice at the exceptional points is needed.
-/
noncomputable section
open scoped Classical TensorProduct
open Filter GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4000

variable {F : Type} [Field F] [Infinite F] (σ : F →+* ℂ)
local instance ratInf : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

def T_action (t : ℝ) : Full.Square (W (RatFunc F)) →ₗ[ℚ] ℝ :=
  triAction (logNorm σ t) (logDeriv σ t) (D_at σ t)

def T_value (a : F) (x : RatFunc F) : ℝ :=
  globalPeriod 3 (σ (res (finiteResidue a) x))

theorem T_chain (x : RatFunc F) :
    ∀ᶠ t : ℝ in cofinite, HasDerivAt (fun s : ℝ => globalPeriod 3 (ev σ x s))
      (T_action σ t (Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
        ((formal (RatFunc F)).poly 3 x))) t := by
  by_cases hx : x = 0
  · subst x
    refine Eventually.of_forall fun t => ?_
    simp only [T_action,triAction_poly,Full.log_zero,sub_zero,Full.log_one,map_zero,
      ev_zero,Complex.zero_im,Complex.zero_re,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  by_cases hx' : x = 1
  · subst x
    refine Eventually.of_forall fun t => ?_
    simp only [T_action,triAction_poly,Full.log_one,sub_self,Full.log_zero,map_zero,
      ev_one,Complex.zero_im,Complex.zero_re,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  have ht := Complex.ofReal_injective.tendsto_cofinite
  filter_upwards [ht.eventually (ev_regular σ x hx),
    ht.eventually (ev_regular σ (1-x) (sub_ne_zero.mpr (Ne.symm hx')))] with t h₀ h₁
  have he := ev_one_sub σ t x h₀.1
  have hu : ev σ x t ≠ 1 := (sub_ne_zero.mp (he ▸ h₁.1 : 1-ev σ x t ≠ 0)).symm
  have hd := (T_deriv h₀.1 hu).comp_hasDerivAt t h₀.2.hasDerivAt.comp_ofReal
  rw [dT_apply] at hd
  rw [T_action,triAction_poly,D_at_poly,logNorm_log σ _ _ h₀.1,
    logDeriv_log σ _ _ h₀.1,logNorm_log σ _ _ h₁.1,logDeriv_log σ _ _ h₁.1,
    deriv_one_sub σ _ _ h₀.1,he]
  exact hd

theorem T_trace (x : RatFunc F) :
    Trace (T_action σ)
      (Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
        ((formal (RatFunc F)).poly 3 x))
      (T_value σ 0 x - T_value σ 1 x) := by
  refine ⟨fun s : ℝ => globalPeriod 3 (ev σ x s),
    (T_comp_ev σ x).comp Complex.continuous_ofReal,T_chain σ x,?_⟩
  dsimp only
  rw [T_value,T_value,← ev_at,← ev_at,map_zero,map_one,Complex.ofReal_zero,Complex.ofReal_one]

theorem T_endpoints (U : A (RatFunc F) →ₗ[ℚ] ℝ) (hU : ∀ a b c d : RatFunc F,
    U (cor (Arel (RatFunc F)) [a,b,c,d]) =
      quad (T_value σ 0) a b c d - quad (T_value σ 1) a b c d)
    (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 3)
    (hd : cutMod (R 2 (RatFunc F)) y = 0) : U y = 0 := by
  have he : T_value σ 0 1 = T_value σ 1 1 := by simp [T_value,res_one]
  exact (weight_trace (T_action σ) (T_value σ 0) (T_value σ 1) he (T_trace σ) U hU y hy).vanish
    (descend_zero 2 hd)

end GoncharovBW
#print axioms GoncharovBW.T_chain
#print axioms GoncharovBW.T_trace
#print axioms GoncharovBW.T_endpoints
