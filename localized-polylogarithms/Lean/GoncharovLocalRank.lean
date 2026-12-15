import GoncharovLocalTransfer
import GoncharovLocalValues
import ZagierLocalRank
import ZagierManuscript

/-!
# A localized arithmetic comparison for both statements

Only the relations of classical symbols with support in the window
are used. A supported integral cycle lifts to a rational full primitive.
Its coefficients in a rational basis give real coordinates in the
corresponding period basis. The restricted boundary test then supplies
a determinant of genuine integral cycles in the next weight.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (p : Periods F)
    (hp : PeriodInput F i η p)

include hp

theorem local_primitive (z : FormalZ F) (hs : Supported F η z)
    (hz : sumBoundary F (globalValues F) i z = 0) :
    primitiveCut F i (toFormal F i z) = 0 :=
  local_cycle_compatibility F i η p (fun j hj =>
    local_cycle_value F j η p (fun m hm => hp.symbol m (hm.trans hj.le)))
    (fun j hj => hp.determinant j hj.le) z hs hz

theorem local_rational : LocalRational F (globalValues F) η i := by
  let hd := hp.determinant i le_rfl
  let k := hd.choose
  let r := LinearEquiv.ofBijective _ (Det.bijective _ _ hd)
  refine ⟨(k.baseChange ℝ).map r,?_⟩
  intro z hs hz j
  let x : LinearMap.ker (primitiveCut F i) := ⟨_,local_primitive F i η p hp z hs hz⟩
  have h : r ((1:ℝ) ⊗ₜ[ℚ] x) = sumPeriods F (globalValues F) i z := by
    change ((p i).comp (LinearMap.ker (primitiveCut F i)).subtype).liftBaseChange ℝ
        ((1:ℝ) ⊗ₜ[ℚ] x) = _
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    exact local_cycle_value F i η p hp.symbol z hs hz
  exact ⟨k.coord j x,h ▸ reference_coord k r x j⟩

omit hp
variable (hη : 0 < η)
include hη

theorem local_lower_only
    (lower : ∀ j, j < i → FunctionalEquation F j η ∧ PrimitiveBound F j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j, Supported F η (w j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  apply local_rank F (globalValues F) i hη (global_agrees F i η)
  intro j hj
  obtain ⟨q,hq⟩ := (arithmetic_iff_periods F j η hη).mp (lower j hj)
  exact local_rational F j η q hq

include hp

theorem supported_basis :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j, Supported F η (w j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
      ∃ b : Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)),
        ∀ j, (b j).val = toFormal F i (w j) ∧
          p i (b j).val = classicalColumn F i (w j) := by
  obtain ⟨w,hw,hl,hd⟩ := local_lower_only F i η hη (fun j hj =>
    (arithmetic_iff_periods F j η hη).mpr ⟨p,
      fun m hm => hp.determinant m (hm.trans hj.le),
      fun m hm => hp.symbol m (hm.trans hj.le)⟩)
  let x : Place F (i+2) → LinearMap.ker (primitiveCut F i) :=
    fun j => ⟨_,local_primitive F i η p hp (w j) (hl j) (hw j)⟩
  have he (j) : p i (x j).val = classicalColumn F i (w j) :=
    (local_cycle_value F i η p hp.symbol (w j) (hl j) (hw j)).trans
      (classical_eq F (globalValues F) i (global_agrees F i η) _ (hl j))
  let k := (hp.determinant i le_rfl).choose
  have changeBasis : (basis F i).det (fun j => p i (x j).val) =
      (k.det x : ℝ) * (basis F i).det (fun j => p i (k j).val) := by
    simpa only [LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
      Submodule.subtype_apply] using IntegralCycles.regulator_change k (basis F i)
        (((p i).comp (LinearMap.ker (primitiveCut F i)).subtype).liftBaseChange ℝ) x
  have hn : k.det x ≠ 0 := by
    intro hz
    rw [funext he,hz,Rat.cast_zero,zero_mul] at changeBasis
    exact hd changeBasis
  have h := (k.is_basis_iff_det (v := x)).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨w,hw,hl,hd,Basis.mk h.1 h.2.ge,fun j => ?_⟩
  rw [Basis.mk_apply]
  exact ⟨rfl,he j⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms local_primitive
#print axioms local_rational
#print axioms local_lower_only
#print axioms supported_basis
