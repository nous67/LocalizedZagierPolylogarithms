import GoncharovBWEval
import GoncharovBWContinuity

/-!
# Continuity of the Bloch–Wigner value on a rational family

At a pole the reduced numerator cannot vanish. The reciprocal is then
a regular analytic coordinate. The period in this coordinate extends
continuously to zero since its value at infinity agrees with its value
at zero.
-/
noncomputable section
open Bornology Filter ZagierIntegral
open scoped Topology
namespace GoncharovBW

variable {F : Type} [Field F] (σ : F →+* ℂ)

theorem ev_inv_diff_at_pole (x : RatFunc F) (z : ℂ) (h : x.denom.eval₂ σ z = 0) :
    DifferentiableAt ℂ (fun w => (ev σ x w)⁻¹) z := by
  have hn : x.num.eval₂ σ z ≠ 0 := by
    intro he
    obtain ⟨p,q,hpq⟩ := RatFunc.isCoprime_num_denom x
    have hh := congrArg (Polynomial.eval₂ σ z) hpq
    simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_one,
      he,h,mul_zero,add_zero] at hh
    exact zero_ne_one hh
  simp only [ev_eq,inv_div]
  exact (x.denom.map σ).differentiableAt.div (x.num.map σ).differentiableAt
    (by simpa only [Polynomial.eval_map] using hn)

theorem continuous_comp_ev {Y : Type*} [TopologicalSpace Y] (g : ℂ → Y)
    (hg : Continuous g) (hi : Tendsto g (cobounded ℂ) (𝓝 (g 0))) (x : RatFunc F) :
    Continuous (fun z => g (ev σ x z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : x.denom.eval₂ σ z = 0
  · have hinv : ContinuousAt (fun w => g w⁻¹) (0:ℂ) := by
      rw [continuousAt_iff_punctured_nhds,inv_zero]
      exact hi.comp tendsto_inv₀_nhdsWithin_ne_zero
    have hz : ev σ x z = 0 := RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero h
    have hinv' : ContinuousAt (fun w => g w⁻¹) (ev σ x z)⁻¹ := by
      rw [hz,inv_zero]
      exact hinv
    simpa only [Function.comp_def,inv_inv] using
      hinv'.comp (f:=fun w => (ev σ x w)⁻¹) (ev_inv_diff_at_pole σ x z h).continuousAt
  · exact hg.continuousAt.comp (ev_diff σ x z h).continuousAt

theorem period_continuous (x : RatFunc F) :
    Continuous (fun z => globalPeriod 2 (ev σ x z)) :=
  continuous_comp_ev σ (globalPeriod 2) continuous_D (by rw [D_zero]; exact tendsto_D_infty) x

end GoncharovBW
open GoncharovBW
#print axioms ev_inv_diff_at_pole
#print axioms continuous_comp_ev
#print axioms period_continuous
