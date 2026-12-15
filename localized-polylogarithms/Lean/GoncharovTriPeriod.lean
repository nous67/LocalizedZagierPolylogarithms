import GoncharovTriIntegration
import GoncharovTriAffineSpec
import GoncharovTriLetterFormal
import GoncharovTriThree

/-!
# The global trilogarithm on the formal quotient

Arbitrary four-point families are allowed, including repeated vertices
and degenerations at either endpoint. The full cut is essential.
-/
noncomputable section
open scoped Classical
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable {F : Type} [Field F] (σ : F →+* ℂ)

def P3 (x : F) : ℝ := globalPeriod 3 (σ x)

theorem P3_zero : P3 σ 0 = 0 := by rw [P3,map_zero,T_zero]

theorem P3_inv (x : F) : P3 σ x⁻¹ = P3 σ x := by rw [P3,map_inv₀,T_inv,P3]

theorem P3_three (x : F) :
    P3 σ x + P3 σ (1-x) + P3 σ (-x/(1-x)) = P3 σ 1 := by
  simpa only [P3,map_one,map_neg,map_sub,map_div₀] using T_three (σ x)

variable [Infinite F]

theorem T_specialization (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 3)
    (hd : cutMod (R 2 (RatFunc F)) y = 0) :
    affineT (P3 σ) (P3_zero σ) (P3_inv σ) (atPoint (0:F) y) =
      affineT (P3 σ) (P3_zero σ) (P3_inv σ) (atPoint (1:F) y) := by
  let T := affineT (P3 σ) (P3_zero σ) (P3_inv σ)
  let U := T.comp (atPoint (0:F)) - T.comp (atPoint (1:F))
  suffices U y = 0 from sub_eq_zero.mp this
  apply T_endpoints σ U _ y hy hd
  intro a b c d
  unfold U
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  unfold T
  rw [affineT_atPoint,affineT_atPoint]
  rfl

def realizeT : Space (W F) →ₗ[ℚ] ℝ :=
  formalT (P3 σ) (P3_zero σ) (P3_inv σ) (T_specialization σ)

theorem classicalT (x : F) :
    realizeT σ ((formal F).poly 3 x) = globalPeriod 3 (σ x) :=
  formalT_poly (P3 σ) (P3_zero σ) (P3_inv σ) (T_specialization σ) (P3_three σ) x

variable (F : Type) [Field F] [NumberField F]

def pairCoordinates : Periods F := fun j =>
  LinearMap.pi fun τ : PeriodCriterion.Place F (j+2) =>
    (if j=0 then realizeD τ.val.embedding else realizeT τ.val.embedding).comp
      ((formal F).K (j+2)).subtype

theorem pair_global_values : GlobalValues F 1 (pairCoordinates F) := by
  intro j hj a τ
  interval_cases j
  · change realizeD τ.val.embedding ((formal F).poly 2 a.val) = _
    rw [classicalD]
    simp [BBDR.lowerLogSum]
  · change realizeT τ.val.embedding ((formal F).poly 3 a.val) = _
    rw [classicalT]
    have he : (Finset.Icc (1:ℕ) 1).filter Even = ∅ := by decide
    rw [BBDR.lowerLogSum,he,Finset.sum_empty,add_zero]

theorem pair_global : GlobalTest F 1 :=
  (global_iff F 1).mpr ⟨pairCoordinates F,pair_global_values F⟩

theorem pair_functional (η : ℝ) : FunctionalEquation F 1 η :=
  global_local_test F 1 η (pair_global F)

theorem pair_localized_of_bound (η : ℝ) (hη : 0 < η) (hb : PrimitiveBound F 1) :
    Claim F 1 η :=
  depth_from_arithmetic F 1 η hη (pair_functional F η) hb

end GoncharovBW
#print axioms GoncharovBW.T_specialization
#print axioms GoncharovBW.classicalT
#print axioms GoncharovBW.pair_global_values
#print axioms GoncharovBW.pair_global
#print axioms GoncharovBW.pair_functional
#print axioms GoncharovBW.pair_localized_of_bound
