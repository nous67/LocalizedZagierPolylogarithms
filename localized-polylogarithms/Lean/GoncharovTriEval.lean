import GoncharovBWFinal
import GoncharovBWEvalPeriod
import GoncharovPolySpecialize
import GoncharovRelations

/-!
# Evaluation of a period on the formal quotient over F(t)

For each rational parameter the formal specialization followed by a
period on the ground field gives a linear functional. Its values on
classical symbols determine continuous functions on the real line,
including the parameters at poles. A relation over F(t) therefore gives
a continuous function zero on the rationals, hence zero everywhere.
The linear extension is chosen once with values in continuous functions.
-/
noncomputable section
open scoped Classical
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 900
set_option maxRecDepth 3600

variable {F : Type} [Field F] [Infinite F] (σ : F →+* ℂ)

local instance infiniteRatFunc : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem point_poly (m : ℕ) (a : F) (x : RatFunc F) :
    point (specializes F) a ((formal (RatFunc F)).poly (m+2) x) =
      (formal F).poly (m+2) (res (finiteResidue a) x) := by
  rw [← bar_poly,point_bar,atPoint_poly,bar_poly]

theorem exists_period_curve (m : ℕ) (g : ℂ → ℝ)
    (hc : ∀ x : RatFunc F, Continuous (fun z => g (ev σ x z)))
    (P : Space (W F) →ₗ[ℚ] ℝ) (hp : ∀ x, P ((formal F).poly (m+2) x) = g (σ x)) :
    ∃ T : Space (W (RatFunc F)) →ₗ[ℚ] C(ℝ,ℝ),
      ∀ x t, T ((formal (RatFunc F)).poly (m+2) x) t = g (ev σ x (t:ℂ)) := by
  letI : CharZero F := ⟨by
    intro a b he
    apply Nat.cast_injective (R:=ℂ)
    simpa using congrArg σ he⟩
  let A : RatFunc F → Space (W (RatFunc F)) := (formal (RatFunc F)).poly (m+2)
  let B : RatFunc F → C(ℝ,ℝ) := fun x =>
    ⟨fun t => g (ev σ x (t:ℂ)), (hc x).comp Complex.continuous_ofReal⟩
  have hr (q : ℚ) : ∃ f : Space (W (RatFunc F)) →ₗ[ℚ] ℝ, ∀ x, f (A x) = B x q := by
    refine ⟨P.comp (point (specializes F) (q:F)),fun x => ?_⟩
    change P (point _ _ ((formal (RatFunc F)).poly (m+2) x)) = g (ev σ x ((q:ℝ):ℂ))
    rw [point_poly,hp,← ev_at,map_ratCast,Complex.ofReal_ratCast]
  have hker : LinearMap.ker (Finsupp.linearCombination ℚ A) ≤
      LinearMap.ker (Finsupp.linearCombination ℚ B) := by
    intro c h
    rw [LinearMap.mem_ker]
    apply ContinuousMap.coe_injective
    apply Rat.denseRange_cast.equalizer (ContinuousMap.continuous _)
      (ContinuousMap.continuous _)
    funext q
    have he := (relations_iff_linear A (fun x => B x q)).mpr (hr q) h
    rw [LinearMap.mem_ker] at he
    simpa only [Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.zero_apply] using he
  obtain ⟨T,hT⟩ := (relations_iff_linear A B).mp hker
  exact ⟨T,fun x t => DFunLike.congr_fun (hT x) t⟩

def D_curve : Space (W (RatFunc F)) →ₗ[ℚ] C(ℝ,ℝ) :=
  (exists_period_curve σ 0 (globalPeriod 2)
    (period_continuous σ) (realizeD σ) (classicalD σ)).choose

def D_at (t : ℝ) : Space (W (RatFunc F)) →ₗ[ℚ] ℝ :=
  (ContinuousMap.evalCLM ℚ t).toLinearMap.comp (D_curve σ)

theorem D_at_poly (t : ℝ) (x : RatFunc F) :
    D_at σ t ((formal (RatFunc F)).poly 2 x) = globalPeriod 2 (ev σ x (t:ℂ)) :=
  (exists_period_curve σ 0 (globalPeriod 2)
    (period_continuous σ) (realizeD σ) (classicalD σ)).choose_spec x t

theorem D_at_continuous (y : Space (W (RatFunc F))) : Continuous (fun t => D_at σ t y) :=
  (D_curve σ y).continuous

end GoncharovBW
#print axioms GoncharovBW.point_poly
#print axioms GoncharovBW.exists_period_curve
#print axioms GoncharovBW.D_at_poly
#print axioms GoncharovBW.D_at_continuous
