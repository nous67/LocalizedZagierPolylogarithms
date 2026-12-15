import GoncharovZagierCycles
import GoncharovZagierStep
import GoncharovZagierValues

/-!
# Every integral Zagier cycle maps to a full primitive

The global symbol formula supplies the value on a cycle. All of its
logarithmic correction terms vanish on integral cycles. Only lower-weight
separation is needed to transport the integral boundary to the full cut.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 830
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (p : Periods F)

theorem cycle_value (h : GlobalValues F i p) (z : FormalZ F)
    (hz : sumBoundary F (globalValues F) i z = 0) :
    p i (toFormal F i z) = sumPeriods F (globalValues F) i z := by
  exact BBDR.krs_cycles F i ((p i).toAddMonoidHom.comp (toFormal F i))
    (fun a v => by rw [AddMonoidHom.comp_apply,toFormal_single]; exact h i le_rfl a v) z hz

theorem restrict_global (h : GlobalValues F i p) (j : ℕ) (hj : j ≤ i) : GlobalValues F j p :=
  fun m hm => h m (hm.trans hj)

theorem cycle_compatibility (h : GlobalValues F i p)
    (hd : ∀ j, j < i → Det (primitiveCut F j) (p j)) :
    PreservesCycles F i := by
  induction i with
  | zero => exact preserves_zero F
  | succ i ih =>
    have hg := restrict_global F (i+1) p h i (by omega)
    have hc := ih hg (fun j hj => hd j (by omega))
    obtain ⟨f,hf⟩ := descend_integral F i p hc (hd i (by omega)) (cycle_value F i p hg)
    obtain ⟨g,hg⟩ := integral_next F i
    let b := g.comp (TensorProduct.map f.toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)).toAddMonoidHom
    apply preserves_of_generators F (i+1) b
    intro a
    refine (hg a).trans ?_
    change g (integralSymbol F i a ⊗ₜ[ℤ] logZ F a.val) =
      g (TensorProduct.map f.toIntLinearMap (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)
        (s F (globalValues F) i a.val ⊗ₜ[ℤ] logZ F a.val))
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => g (y ⊗ₜ[ℤ] logZ F a.val)) (hf a).symm

theorem global_periods (h : GlobalValues F i p) (hb : PrimitiveBound F i) :
    ∀ j, j ≤ i → Det (primitiveCut F j) (p j) :=
  (recover_periods F i 1 one_pos p (global_local F i 1 p h)
    (fun j hj => Or.inl (hb j hj))).determinant

variable (h : GlobalValues F i p) (hb : PrimitiveBound F i)

def cycleMap : ↥(Cycles F (globalValues F) i) →+ ↥(LinearMap.ker (primitiveCut F i)) :=
  ((toFormal F i).comp (Cycles F (globalValues F) i).subtype).codRestrict _
    (fun z => cycle_compatibility F i p h (fun j hj => global_periods F i p h hb j hj.le)
      z.val z.property)

theorem cycleMap_value (z : Cycles F (globalValues F) i) :
    p i (cycleMap F i p h hb z).val = sumPeriods F (globalValues F) i z.val :=
  cycle_value F i p h z.val z.property

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.cycle_value
#print axioms GoncharovCut.Presentation.Spec.cycle_compatibility
#print axioms GoncharovCut.Presentation.Spec.global_periods
#print axioms GoncharovCut.Presentation.Spec.cycleMap_value
