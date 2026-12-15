import GoncharovPeriodInjective
import GoncharovPeriodSymbols
import GoncharovFullBasic
import ZagierExteriorEquiv

/-! # Realizing a rational sequence of classical differentials

The signed rational bottom map lands in the exterior square of the
rationalized multiplicative group. The higher maps land in the tensor
product of the preceding classical space and that group. Scalar extension
and the canonical comparison isomorphisms supply the real models. -/
noncomputable section
open scoped Classical TensorProduct
open DirectSymbol GoncharovCut GoncharovCut.Presentation Goncharov
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace GoncharovPeriod
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 700
set_option maxRecDepth 3600

variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V]

theorem real_log (x : F) :
    (1:ℝ) ⊗ₜ[ℚ] Full.log x = logValue (canonical F) x := by
  by_cases hx : x = 0
  · simp [hx, logValue]
  rw [canonical_apply hx, Full.log, dif_pos hx]

structure RationalData (B : Coalgebra F V) where
  base : ↥(B.K 2) →ₗ[ℚ] ⋀[ℚ]^2 (Full.G F)
  step : ∀ m : ℕ, ↥(B.K (m+1+2)) →ₗ[ℚ] ↥(B.K (m+2)) ⊗[ℚ] Full.G F
  period : ∀ m : ℕ, ↥(B.K (m+2)) →ₗ[ℚ] (PeriodCriterion.Place F (m+2) → ℝ)

section Det
variable {M D I : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup D] [Module ℚ D]
    [Fintype I] (d : M →ₗ[ℚ] D) (p : M →ₗ[ℚ] (I → ℝ))

def Det : Prop :=
  ∃ e : Module.Basis I ℚ (LinearMap.ker d),
    Matrix.det (Matrix.of fun i j : I => p (e j).val i) ≠ 0

theorem Det.regular (h : Det d p) : Regular d (p.liftBaseChange ℝ) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,by simpa only [LinearMap.liftBaseChange_tmul, one_smul] using he⟩

end Det

namespace RationalData
variable {B : Coalgebra F V} (R : RationalData B)

def real : Data B where
  base := (IntegralCycles.realExteriorEquiv (Full.G F) 2).symm.toLinearMap.comp
    (R.base.baseChange ℝ)
  step m := (distribBaseChange ℚ ℝ ↥(B.K (m+2)) (Full.G F)).toLinearMap.comp
    ((R.step m).baseChange ℝ)
  period m := (R.period m).liftBaseChange ℝ

theorem real_base (x : B.K 2) (q p : Full.G F)
    (h : R.base x = exteriorPower.ιMulti ℚ 2 ![q,p]) :
    R.real.base ((1:ℝ) ⊗ₜ[ℚ] x) =
      exteriorPower.ιMulti ℝ 2 ![(1:ℝ) ⊗ₜ[ℚ] q, (1:ℝ) ⊗ₜ[ℚ] p] := by
  change (IntegralCycles.realExteriorEquiv (Full.G F) 2).symm
    ((1:ℝ) ⊗ₜ[ℚ] R.base x) = _
  rw [h, LinearEquiv.symm_apply_eq]
  exact (IntegralCycles.realExterior_pair (Full.G F) q p).symm

theorem real_step (m : ℕ) (x : B.K (m+1+2)) (y : B.K (m+2)) (p : Full.G F)
    (h : R.step m x = y ⊗ₜ[ℚ] p) :
    R.real.step m ((1:ℝ) ⊗ₜ[ℚ] x) = ((1:ℝ) ⊗ₜ[ℚ] y) ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] p) := by
  change distribBaseChange ℚ ℝ ↥(B.K (m+2)) (Full.G F) ((1:ℝ) ⊗ₜ[ℚ] R.step m x) = _
  rw [h]
  rfl

theorem real_period (m : ℕ) (x : B.K (m+2)) :
    R.real.period m ((1:ℝ) ⊗ₜ[ℚ] x) = R.period m x := by
  rw [real, LinearMap.liftBaseChange_tmul, one_smul]

variable [NumberField F] (i : ℕ)

structure Determinants : Prop where
  bottom : Det R.base (R.period 0)
  next : ∀ m, m < i → Det (R.step m) (R.period (m+1))

theorem certified (h : R.Determinants i) : R.real.Certified i := by
  constructor
  · exact ⟨{ D := ⋀[ℚ]^2 (Full.G F)
             d := R.base
             embed := (IntegralCycles.realExteriorEquiv (Full.G F) 2).symm.toLinearMap
             inj := (IntegralCycles.realExteriorEquiv (Full.G F) 2).symm.injective
             realization := rfl
             regular := h.bottom.regular _ _ }⟩
  · intro m hm
    exact ⟨{ D := ↥(B.K (m+2)) ⊗[ℚ] Full.G F
             d := R.step m
             embed := (distribBaseChange ℚ ℝ ↥(B.K (m+2)) (Full.G F)).toLinearMap
             inj := (distribBaseChange ℚ ℝ ↥(B.K (m+2)) (Full.G F)).injective
             realization := rfl
             regular := (h.next m hm).regular _ _ }⟩

theorem injective (h : R.Determinants i) : Function.Injective (R.real.A i) :=
  R.real.injective i (R.certified i h)

variable (η : ℝ)

/-- These conditions are checked on individual rational letters only. -/
structure Formulas : Prop where
  base : ∀ x : Points F η, R.base (B.letter 2 (by decide) (asUnit x)) =
    exteriorPower.ιMulti ℚ 2 ![Full.log (1-x.val), Full.log x.val]
  step : ∀ m, m < i → ∀ x : Points F η,
    R.step m (B.letter (m+1+2) (by omega) (asUnit x)) =
      B.letter (m+2) (by omega) (asUnit x) ⊗ₜ[ℚ] Full.log x.val
  period : ∀ m, m ≤ i → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (m+2)),
    R.period m (B.letter (m+2) (by omega) (asUnit x)) σ =
      normalized (m+2) (σ.val.embedding x.val)

theorem evaluates (h : R.Formulas i η) : R.real.Evaluates i η := by
  constructor
  · intro x
    simpa only [letter, real_log] using R.real_base _ _ _ (h.base x)
  · intro m hm x
    simpa only [letter, real_log] using R.real_step m _ _ _ (h.step m hm x)
  · intro m hm x σ
    rw [letter, R.real_period, h.period m hm]

end RationalData
end GoncharovPeriod
#print axioms GoncharovPeriod.RationalData.certified
#print axioms GoncharovPeriod.RationalData.injective
#print axioms GoncharovPeriod.RationalData.evaluates
