import GoncharovInducedInput
import GoncharovEdgeIso
import GoncharovKRSVolume
import GoncharovClosedDisc

/-!
# From the cokernel of stabilization to the integral cycle quotient

This identifies two actual rational spaces in the project, conditional
on the homological spanning and comparison statements and the scalar
functional equations. An independent identity with Quillen K-groups is
not part of the construction.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
open GoncharovHomology

variable (H : ∀ j, j ≤ i → BorelYang F (j+2))
    (T : ∀ j, j ≤ i → HomologyComparison F (j+2))
    (p : Periods F) (hp : GlobalValues F i p)

def homologyPrimitive : Coker F (i+2) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F i)) :=
  edgeIso F i (H i le_rfl) (T i le_rfl) p
    (global_periods F i p hp (primitiveBound_of_homology F i H T) i le_rfl)

def quotientHomology :
    (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] Coker F (i+2) :=
  (primitiveQuotEquiv F i p hp (primitiveBound_of_homology F i H T)).trans
    (homologyPrimitive F i H T p hp).symm

theorem quotientHomology_rep (z : BBDR.Cycle F i) (x : Absolute F (i+2)) :
    quotientHomology F i H T p hp ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i z) =
      GoncharovHomology.project F (i+2) x ↔
    (toFormal F i z.val).val = (T i le_rfl).edge x := by
  rw [quotientHomology,LinearEquiv.trans_apply,primitiveQuotEquiv_mk,
    LinearEquiv.symm_apply_eq,homologyPrimitive]
  rw [← edgeIso_apply F i (H i le_rfl) (T i le_rfl) p
    (global_periods F i p hp (primitiveBound_of_homology F i H T) i le_rfl) x]
  exact ⟨fun e => congrArg (fun u : LinearMap.ker (primitiveCut F i) => u.val.val) e,
    fun e => Subtype.ext (Subtype.ext e)⟩

theorem quotientHomology_unique
    (f : (ℚ ⊗[ℤ] BBDR.Quot F i) →ₗ[ℚ] Coker F (i+2))
    (hf : ∀ (z : BBDR.Cycle F i) (x : Absolute F (i+2)),
      (toFormal F i z.val).val = (T i le_rfl).edge x →
      f ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i z) = GoncharovHomology.project F (i+2) x) :
    f = (quotientHomology F i H T p hp).toLinearMap := by
  apply LinearMap.ext
  intro t
  obtain ⟨n,z,hn,hz⟩ := ZagierLocalization.clear t
  obtain ⟨y,rfl⟩ := BBDR.mk_surjective F i z
  let m := quotientHomology F i H T p hp
  obtain ⟨x,hx⟩ := (LinearMap.range (stabilize F (i+2))).mkQ_surjective
    (m ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i y))
  have he := hf y x ((quotientHomology_rep F i H T p hp y x).mp hx.symm)
  apply sub_eq_zero.mp
  apply (ZagierLocalization.zsmul_zero hn _).mp
  rw [smul_sub,← map_zsmul,← map_zsmul,hz,he]
  exact sub_eq_zero.mpr hx

include H T in
theorem homology_of_closed (hc : ClosedRelations F i) :
    Nonempty ((ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] Coker F (i+2)) := by
  obtain ⟨q,hq⟩ := (closed_iff_values F i).mp hc
  exact ⟨quotientHomology F i H T q hq⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.quotientHomology
#print axioms GoncharovCut.Presentation.Spec.quotientHomology_rep
#print axioms GoncharovCut.Presentation.Spec.quotientHomology_unique
#print axioms GoncharovCut.Presentation.Spec.homology_of_closed
