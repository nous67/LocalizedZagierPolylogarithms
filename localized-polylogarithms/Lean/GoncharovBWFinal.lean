import GoncharovBWSpecialization
import GoncharovBWDescent
import GoncharovLocalJoint

/-!
# Unconditional Bloch–Wigner realization on the formal weight-two quotient

The scalar period at each embedding is constructed on all correlators.
It respects every relation, including specializations with poles. On the
full primitive space the resulting real period map is onto. Injectivity
is a further arithmetic statement equivalent here to the upper bound.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovPeriod ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

variable {F : Type} [Field F] (σ : F →+* ℂ)

def realizeD : Space (W F) →ₗ[ℚ] ℝ :=
  formalD σ D_reflect (specialization σ)

theorem triangle (a b c : F) :
    realizeD σ (cor (W F) [a,b,c]) = -globalPeriod 2 (σ ((c-b)/(a-b))) :=
  formalD_cor σ D_reflect (specialization σ) a b c

theorem classicalD [Infinite F] (x : F) :
    realizeD σ ((formal F).poly 2 x) = globalPeriod 2 (σ x) :=
  formalD_poly σ D_reflect (specialization σ) x

variable (F : Type) [Field F] [NumberField F]

def coordinates : Periods F := fun j =>
  LinearMap.pi fun τ : PeriodCriterion.Place F (j+2) =>
    (realizeD τ.val.embedding).comp ((formal F).K (j+2)).subtype

theorem global_values : GlobalValues F 0 (coordinates F) := by
  intro j hj a τ
  obtain rfl : j = 0 := by omega
  change realizeD τ.val.embedding ((formal F).poly 2 a.val) = _
  rw [classicalD]
  simp [BBDR.lowerLogSum]

theorem global_test : GlobalTest F 0 :=
  (global_iff F 0).mpr ⟨coordinates F,global_values F⟩

theorem functional (η : ℝ) : FunctionalEquation F 0 η :=
  global_local_test F 0 η (global_test F)

theorem onto :
    Function.Surjective ((((coordinates F) 0).comp
      (LinearMap.ker (primitiveCut F 0)).subtype).liftBaseChange ℝ) :=
  period_surjective F 0 1 one_pos (coordinates F) (fun j hj => by omega)
    (global_local F 0 1 (coordinates F) (global_values F))

theorem injective_iff :
    Function.Injective ((((coordinates F) 0).comp
      (LinearMap.ker (primitiveCut F 0)).subtype).liftBaseChange ℝ) ↔ PrimitiveBound F 0 := by
  constructor
  · intro hinj j hj
    obtain rfl : j = 0 := by omega
    exact Det.bound _ _ (det_of_bijective (primitiveCut F 0) (coordinates F 0) ⟨hinj,onto F⟩)
  intro hb
  have hd := recover_periods F 0 1 one_pos (coordinates F)
    (global_local F 0 1 (coordinates F) (global_values F)) (fun j hj => Or.inl (hb j hj))
  exact (Det.bijective _ _ (hd.determinant 0 le_rfl)).1

end GoncharovBW
#print axioms GoncharovBW.triangle
#print axioms GoncharovBW.classicalD
#print axioms GoncharovBW.global_values
#print axioms GoncharovBW.global_test
#print axioms GoncharovBW.functional
#print axioms GoncharovBW.onto
#print axioms GoncharovBW.injective_iff
