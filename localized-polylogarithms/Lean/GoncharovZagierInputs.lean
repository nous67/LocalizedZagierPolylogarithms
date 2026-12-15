import GoncharovZagierJoint
import GoncharovZagierRelations
import GoncharovZagierUnique

/-!
# Shared arithmetic tests for Zagier and Goncharov over number fields

The lower weights alone suffice for nonvanishing of a localized Zagier
determinant. Adding the top weight gives simultaneous generation and
depth. The value formula needs a further volume law, stated universally
so the hypothesis does not supply a basis or posit its existence.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod ZagierIntegral ZagierReference PeriodCriterion
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

def VolumeLaw : Prop :=
  ∀ p : Periods F, GlobalValues F i p →
    ∀ b : Module.Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)),
      ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
        (a:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det (fun j => p i (b j).val)

theorem volume_law_iff (p : Periods F) (h : GlobalValues F i p) (hb : PrimitiveBound F i) :
    VolumeLaw F i ↔ PrimitiveVolume F i p := by
  constructor
  · intro hv
    let b := (global_periods F i p h hb i le_rfl).choose
    exact ⟨b,hv p h b⟩
  · intro hv q hq b
    rw [← unique_values F i p q h hq hb i le_rfl]
    exact volume_at_basis F i p hv b

include hη

/-- In top weight two the range of strict lower weights is empty. -/
theorem lower_only
    (hl : ∀ j, j < i → GlobalTest F j ∧ PrimitiveBound F j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  apply Zagier.integral_cycles F i hη
  apply Zagier.lower_rational F i
  intro j hj
  obtain ⟨hg,hb⟩ := hl j hj
  obtain ⟨p,hp⟩ := (global_iff F j).mp hg
  exact ⟨zagierComparison F j p hp hb⟩

variable (hg : GlobalTest F i) (hb : PrimitiveBound F i)
include hg hb

theorem depth_and_nonvanishing :
    Claim F i η ∧
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  obtain ⟨p,hp⟩ := (global_iff F i).mp hg
  exact ⟨global_depth F i p hp hb hη,lower_only F i hη (fun j hj =>
    ⟨(global_iff F j).mpr ⟨p,restrict_global F i p hp j hj.le⟩,fun m hm => hb m (hm.trans hj.le)⟩)⟩

/-- The two conclusions use the same arithmetic relation test and bound.
Only the zeta-value assertion uses VolumeLaw. -/
theorem joint_from_tests (hv : VolumeLaw F i) :
    Claim F i η ∧
    ∃ (w : Place F (i+2) → FormalZ F),
      (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det
          (fun j => classicalColumn F i (w j)) : ℝ) : ℂ) := by
  obtain ⟨p,hp⟩ := (global_iff F i).mp hg
  obtain ⟨hc,w,hw,hs,_,_,hd,hz⟩ := joint F i p hp hb hη ((volume_law_iff F i p hp hb).mp hv)
  exact ⟨hc,w,hw,hs,hd,hz⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.volume_law_iff
#print axioms GoncharovCut.Presentation.Spec.lower_only
#print axioms GoncharovCut.Presentation.Spec.depth_and_nonvanishing
#print axioms GoncharovCut.Presentation.Spec.joint_from_tests
