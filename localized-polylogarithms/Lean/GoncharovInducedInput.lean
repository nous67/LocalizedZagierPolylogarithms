import GoncharovPrimitiveQuot

/-!
# Realizing the integral comparison in a rational target

The data give a linear identification with the full primitives and a
formula on those primitives in selected coordinates. The target basis,
real independence, parity, quotient map and factorial identity are
constructed. In particular no map on integral cycles has to be supplied.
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
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (e : ↥(LinearMap.ker (primitiveCut F i)) ≃ₗ[ℚ] E) (r : E →ₗ[ℚ] Reg F i)
    (hr : ∀ x, r (e x) = p i x.val)

def inducedPsi : BBDR.Quot F i →+ E :=
  e.toLinearMap.toAddMonoidHom.comp ((i+1).factorial • primitiveQuotMap F i p h hb)

theorem inducedPsi_mk (z : BBDR.Cycle F i) :
    inducedPsi F i p h hb e (BBDR.mk F i z) =
      e ((i+1).factorial • cycleMap F i p h hb z) := rfl

def fullRegulator : E →ₗ[ℚ] BBDR.All F :=
  ((BBDR.extendPlaces F i).restrictScalars ℚ).comp r

omit [NumberField F] in
theorem selected_fullRegulator (x : E) :
    BBDR.project F i (fullRegulator F i r x) = r x :=
  BBDR.project_extend F i (r x)

include hr in
theorem induced_lattice (hd : Det (primitiveCut F i) (p i)) :
    LinearIndependent ℝ (fun j => fullRegulator F i r ((hd.choose.map e) j)) := by
  letI : DecidableEq (Place F (i+2)) := Classical.typeDecidableEq _
  have hl : LinearIndependent ℝ (fun j => p i (hd.choose j).val) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hd.choose_spec
  have ht := hl.map' (BBDR.extendPlaces F i) (LinearMap.ker_eq_bot.mpr
    (BBDR.extend_injective F i))
  simp only [Basis.map_apply,fullRegulator,LinearMap.comp_apply,hr]
  exact ht

def inducedInput : BBDR.Input F i where
  K := E
  k := (global_periods F i p h hb i le_rfl).choose.map e
  regulator := fullRegulator F i r
  parity x := BBDR.extend_parity F i (r x)
  lattice := induced_lattice F i p e r hr _
  poly := BBDR.canonical i
  ψ := inducedPsi F i p h hb e
  formula z := by
    rw [inducedPsi_mk,BBDR.evaluate_eq]
    change BBDR.extendPlaces F i (r (e _)) = _
    rw [hr]
    change BBDR.extendPlaces F i (p i ((i+1).factorial • (cycleMap F i p h hb z).val)) = _
    rw [map_nsmul,cycleMap_value,map_nsmul,BBDR.extend_periods,Nat.cast_smul_eq_nsmul]

theorem inducedInput_equiv :
    zagierEquiv F i (inducedInput F i p h hb e r hr) p h hb = e := by
  symm
  refine zagierEquiv_unique F i (inducedInput F i p h hb e r hr) p h hb e ?_
  intro x
  exact (selected_fullRegulator F i r (e x)).trans (hr x)

include hr in
theorem inducedPsi_unique (g : BBDR.Quot F i →+ E)
    (hg : ∀ z : BBDR.Cycle F i, r (g (BBDR.mk F i z)) =
      ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z.val) :
    g = inducedPsi F i p h hb e := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := BBDR.mk_surjective F i x
  apply selected_injective F i (inducedInput F i p h hb e r hr)
  change BBDR.project F i (fullRegulator F i r (g _)) =
    BBDR.project F i (fullRegulator F i r (inducedPsi F i p h hb e _))
  rw [selected_fullRegulator,selected_fullRegulator,hg,inducedPsi_mk,hr]
  change _ = p i ((i+1).factorial • (cycleMap F i p h hb z).val)
  rw [map_nsmul,cycleMap_value,Nat.cast_smul_eq_nsmul]

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.inducedPsi_mk
#print axioms GoncharovCut.Presentation.Spec.selected_fullRegulator
#print axioms GoncharovCut.Presentation.Spec.induced_lattice
#print axioms GoncharovCut.Presentation.Spec.inducedInput
#print axioms GoncharovCut.Presentation.Spec.inducedInput_equiv
#print axioms GoncharovCut.Presentation.Spec.inducedPsi_unique
