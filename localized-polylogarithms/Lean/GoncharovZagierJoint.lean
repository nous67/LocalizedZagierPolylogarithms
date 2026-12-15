import GoncharovZagierComparison
import GoncharovZagierTransfer

/-!
# Simultaneous depth and localized Zagier determinants from common inputs

The periods must have the global triangular values through weight i+2.
The only rank input is the finite upper bound on the full primitives.
A special-value identity on an arbitrary rational basis of those
primitives enters only in the final determinant theorem.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod ZagierIntegral ZagierReference PeriodCriterion
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (p : Periods F)

/-- A statement about a rational basis of the formal full primitives.
It does not refer to cycles, to localized symbols or to their generation. -/
def PrimitiveVolume : Prop :=
  ∃ (b : Module.Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i))) (a : ℚ), a ≠ 0 ∧
    (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
      (a:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det (fun j => p i (b j).val)

theorem volume_at_basis (hv : PrimitiveVolume F i p)
    (k : Module.Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i))) :
    ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
      (a:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det (fun j => p i (k j).val) := by
  obtain ⟨b,a,ha,hz⟩ := hv
  have he : (basis F i).det (fun j => p i (b j).val) =
      (k.det b : ℝ) * (basis F i).det (fun j => p i (k j).val) := by
    simpa only [LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
      Submodule.subtype_apply] using IntegralCycles.regulator_change k (basis F i)
        (((p i).comp (LinearMap.ker (primitiveCut F i)).subtype).liftBaseChange ℝ) b
  refine ⟨a * k.det b,mul_ne_zero ha (k.isUnit_det b).ne_zero,?_⟩
  rw [hz,he,Rat.cast_mul]
  ring

variable (h : GlobalValues F i p) (hb : PrimitiveBound F i)

def zagierComparison : Comparison F (globalValues F) i :=
  comparison F i p (global_periods F i p h hb i le_rfl)
    (cycleMap F i p h hb) (cycleMap_value F i p h hb)

theorem zagierVolume (hv : PrimitiveVolume F i p) :
    (zagierComparison F i p h hb).covolume F (globalValues F) i :=
  (comparison_covolume_iff F i p _ _ _).mpr (volume_at_basis F i p hv _)

include h hb
theorem lowerComparisons (j : ℕ) (hj : j < i) :
    Nonempty (Comparison F (globalValues F) j) :=
  ⟨zagierComparison F j p (restrict_global F i p h j hj.le)
    (fun m hm => hb m (hm.trans hj.le))⟩

variable {η : ℝ} (hη : 0 < η)
include hη

theorem global_depth : Claim F i η :=
  depth_from_periods F i η hη p ⟨global_periods F i p h hb,global_local F i η p h⟩

/-- Localized integral cycles with a nonzero classical period determinant
and a rational basis in the full primitive target. No volume input. -/
theorem global_localized :
    ∃ w : Place F (i+2) → ↥(Cycles F (globalValues F) i),
      (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      (∃ b : Module.Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)),
        ∀ j, b j = (i+1).factorial • cycleMap F i p h hb (w j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 :=
  Zagier.localized_basis F i hη (lowerComparisons F i p h hb) (zagierComparison F i p h hb)

/-- Conditional joint result for the formal number-field model.
All normalized formulas, the primitive bound and the volume are explicit. -/
theorem joint (hv : PrimitiveVolume F i p) :
    Claim F i η ∧ ClassicalConclusion F (globalValues F) i η (zagierComparison F i p h hb) :=
  ⟨global_depth F i p h hb hη,
    Zagier.determinant F i hη (lowerComparisons F i p h hb)
      (zagierComparison F i p h hb) (zagierVolume F i p h hb hv)⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.volume_at_basis
#print axioms GoncharovCut.Presentation.Spec.zagierVolume
#print axioms GoncharovCut.Presentation.Spec.global_depth
#print axioms GoncharovCut.Presentation.Spec.global_localized
#print axioms GoncharovCut.Presentation.Spec.joint
