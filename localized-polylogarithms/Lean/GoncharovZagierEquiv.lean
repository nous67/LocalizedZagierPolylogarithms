import ZagierManuscript

/-!
# Identifying formal full primitives with a supplied regulator target

A common localized family gives rational bases on both sides. The basis
identification intertwines the selected regulator coordinates, so it is
unique and carries every factorial-scaled integral cycle to its image
under the supplied map. Conversely, agreement on cycles alone determines
the equivalence, even without specifying its regulator values.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 910
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : BBDR.Input F i)

private theorem diagram_separates (D : Zagier.Diagram F i) : Function.Injective D.reg := by
  obtain ⟨r,hr⟩ := D.extend F i
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : (1:ℝ) ⊗ₜ[ℚ] x = 0 := by
    apply r.injective
    rw [hr,hx,map_zero]
  rwa [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at he

theorem selected_injective :
    Function.Injective (fun y : R.K => BBDR.project F i (R.regulator y)) :=
  diagram_separates F i (R.diagram F i)

variable (p : Periods F) (h : GlobalValues F i p) (hb : PrimitiveBound F i)

theorem selected_cycle (z : BBDR.Cycle F i) :
    BBDR.project F i (R.regulator (R.ψ (BBDR.mk F i z))) =
      p i ((i+1).factorial • cycleMap F i p h hb z).val := by
  rw [R.formula,BBDR.evaluate_eq,map_smul,BBDR.project_periods,Nat.cast_smul_eq_nsmul]
  change _ = p i ((i+1).factorial • (cycleMap F i p h hb z).val)
  rw [map_nsmul,cycleMap_value]

include h hb in
theorem exists_zagierEquiv :
    ∃ e : ↥(LinearMap.ker (primitiveCut F i)) ≃ₗ[ℚ] R.K,
      ∀ x, BBDR.project F i (R.regulator (e x)) = p i x.val := by
  obtain ⟨w,hl,⟨b,hb'⟩,hd⟩ := global_localized F i p h hb (η:=1) one_pos
  obtain ⟨⟨c,hc⟩,_⟩ := BBDR.basis_and_rank F i R 1 w hl hd
  let e := b.equiv c (Equiv.refl _)
  have he : ((R.diagram F i).reg).comp e.toLinearMap =
      (p i).comp (LinearMap.ker (primitiveCut F i)).subtype := by
    apply b.ext
    intro j
    change BBDR.project F i (R.regulator (e (b j))) = p i (b j).val
    have he' : e (b j) = c j := Basis.equiv_apply _ _ _ _
    rw [he',hc,hb']
    exact selected_cycle F i R p h hb (w j)
  exact ⟨e,fun x => LinearMap.congr_fun he x⟩

/-- The unique rational comparison in the supplied regulator coordinates. -/
def zagierEquiv : ↥(LinearMap.ker (primitiveCut F i)) ≃ₗ[ℚ] R.K :=
  (exists_zagierEquiv F i R p h hb).choose

theorem zagierEquiv_regulator (x : LinearMap.ker (primitiveCut F i)) :
    BBDR.project F i (R.regulator (zagierEquiv F i R p h hb x)) = p i x.val :=
  (exists_zagierEquiv F i R p h hb).choose_spec x

theorem zagierEquiv_cycle (z : BBDR.Cycle F i) :
    zagierEquiv F i R p h hb ((i+1).factorial • cycleMap F i p h hb z) =
      R.ψ (BBDR.mk F i z) := by
  apply selected_injective F i R
  exact (zagierEquiv_regulator F i R p h hb _).trans (selected_cycle F i R p h hb z).symm

theorem zagierEquiv_unique (e : ↥(LinearMap.ker (primitiveCut F i)) ≃ₗ[ℚ] R.K)
    (he : ∀ x, BBDR.project F i (R.regulator (e x)) = p i x.val) :
    e = zagierEquiv F i R p h hb := by
  apply LinearEquiv.ext
  intro x
  exact selected_injective F i R ((he x).trans (zagierEquiv_regulator F i R p h hb x).symm)

theorem zagierEquiv_unique_on_cycles
    (e : ↥(LinearMap.ker (primitiveCut F i)) ≃ₗ[ℚ] R.K)
    (he : ∀ z : BBDR.Cycle F i,
      e ((i+1).factorial • cycleMap F i p h hb z) = R.ψ (BBDR.mk F i z)) :
    e = zagierEquiv F i R p h hb := by
  obtain ⟨w,_,⟨b,hb'⟩,_⟩ := global_localized F i p h hb (η:=1) one_pos
  have hu : e.toLinearMap = (zagierEquiv F i R p h hb).toLinearMap := by
    apply b.ext
    intro j
    rw [hb' j]
    exact (he _).trans (zagierEquiv_cycle F i R p h hb (w j)).symm
  exact LinearEquiv.ext fun x => LinearMap.congr_fun hu x

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms selected_injective
#print axioms selected_cycle
#print axioms exists_zagierEquiv
#print axioms zagierEquiv
#print axioms zagierEquiv_regulator
#print axioms zagierEquiv_cycle
#print axioms zagierEquiv_unique
#print axioms zagierEquiv_unique_on_cycles
