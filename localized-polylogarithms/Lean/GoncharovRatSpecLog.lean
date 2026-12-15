import GoncharovRatSpecLeading
import GoncharovFullBasic

/-!
# Weight-one specialization by the leading coefficient

The multiplicative leading coefficient, including at a pole, induces a
linear map on the rationalized multiplicative group. In particular every
integral power of the chosen parameter has zero specialized logarithm.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation.Full
open Spec
variable {K F : Type*} [Field K] [Field F]

def logMap (φ : K →*₀ F) : G K →ₗ[ℚ] G F :=
  (MonoidHom.toAdditive (Units.map φ.toMonoidHom)).toIntLinearMap.baseChange ℚ

theorem logMap_apply (φ : K →*₀ F) (x : K) : logMap φ (log x) = log (φ x) := by
  by_cases h : x = 0
  · simp [h]
  rw [log,dif_pos h,log,dif_pos ((map_ne_zero φ).mpr h),logMap,LinearMap.baseChange_tmul]
  have hu : Units.map φ.toMonoidHom (Units.mk0 x h) =
      Units.mk0 (φ x) ((map_ne_zero φ).mpr h) := Units.ext rfl
  rw [← hu]
  rfl

variable (a : F)

def logSpec : G (RatFunc F) →ₗ[ℚ] G F := logMap (leadingMap a)

theorem logSpec_apply (x : RatFunc F) : logSpec a (log x) = log (leadingMap a x) :=
  logMap_apply _ x

@[simp] theorem logSpec_C (x : F) : logSpec a (log (RatFunc.C x)) = log x := by
  rw [logSpec_apply,leadingMap_C]

@[simp] theorem logSpec_parameter (n : ℤ) :
    logSpec a (log ((RatFunc.X - RatFunc.C a)^n)) = 0 := by
  rw [logSpec_apply,map_zpow₀,leadingMap_parameter,one_zpow,log_one]

theorem logSpec_residue (x : RatFunc F) (h : res (finiteResidue a) x ≠ 0) :
    logSpec a (log x) = log (res (finiteResidue a) x) := by
  rw [logSpec_apply,leadingMap_residue a x h]

theorem logSpec_line (x y : RatFunc F) :
    logSpec a (line [x,y]) = log (leadingMap a (y-x)) := logSpec_apply a _

end GoncharovCut.Presentation.Full
open GoncharovCut.Presentation.Full
#print axioms logMap_apply
#print axioms logSpec_apply
#print axioms logSpec_C
#print axioms logSpec_parameter
#print axioms logSpec_line
