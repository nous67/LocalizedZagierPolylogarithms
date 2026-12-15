import GoncharovLocalJoint
import ZagierParityExtend

/-!
# The period quotient maps faithfully to full primitives

The integral quotient here uses all archimedean periods. Its map is
defined on representatives, before tensoring with the rationals. Its
rational extension is bijective, since localized cycles span.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (p : Periods F)
    (h : GlobalValues F i p) (hb : PrimitiveBound F i)

def primitiveQuotMap : BBDR.Quot F i →+ ↥(LinearMap.ker (primitiveCut F i)) :=
  QuotientAddGroup.lift (BBDR.zeroPeriods F i) (cycleMap F i p h hb) (by
    intro z hz
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact primitive_zero F i p (global_periods F i p h hb i le_rfl) _
      (LinearMap.mem_ker.mp (cycleMap F i p h hb z).property)
      ((cycleMap_value F i p h hb z).trans ((BBDR.mem_zeroPeriods F i z).mp hz)))

theorem primitiveQuotMap_mk (z : BBDR.Cycle F i) :
    primitiveQuotMap F i p h hb (BBDR.mk F i z) = cycleMap F i p h hb z := rfl

theorem primitiveQuotMap_eval (z : BBDR.Quot F i) :
    p i (primitiveQuotMap F i p h hb z).val = BBDR.period F i z := by
  obtain ⟨x,rfl⟩ := BBDR.mk_surjective F i z
  exact cycleMap_value F i p h hb x

theorem primitiveQuotMap_injective : Function.Injective (primitiveQuotMap F i p h hb) := by
  intro x y hxy
  apply BBDR.period_injective F i
  rw [← primitiveQuotMap_eval F i p h hb,← primitiveQuotMap_eval F i p h hb,hxy]

theorem primitiveQuotMap_span :
    Submodule.span ℚ (Set.range (primitiveQuotMap F i p h hb)) = ⊤ := by
  obtain ⟨w,_,⟨b,hb'⟩,_⟩ := global_localized F i p h hb (η:=1) one_pos
  apply top_unique
  have ht : Submodule.span ℚ (Set.range (fun j => b j)) = ⊤ := b.span_eq
  rw [← ht]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨(i+1).factorial • BBDR.mk F i (w j),by rw [map_nsmul,primitiveQuotMap_mk]; exact (hb' j).symm⟩

def primitiveQuotEquiv :
    (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F i)) :=
  Zagier.rationalEquiv (primitiveQuotMap F i p h hb)
    (primitiveQuotMap_injective F i p h hb) (primitiveQuotMap_span F i p h hb)

theorem primitiveQuotEquiv_mk (z : BBDR.Cycle F i) :
    primitiveQuotEquiv F i p h hb ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i z) =
      cycleMap F i p h hb z := by
  change (1:ℚ) • primitiveQuotMap F i p h hb (BBDR.mk F i z) = _
  rw [one_smul,primitiveQuotMap_mk]

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.primitiveQuotMap_eval
#print axioms GoncharovCut.Presentation.Spec.primitiveQuotMap_injective
#print axioms GoncharovCut.Presentation.Spec.primitiveQuotMap_span
#print axioms GoncharovCut.Presentation.Spec.primitiveQuotEquiv_mk
