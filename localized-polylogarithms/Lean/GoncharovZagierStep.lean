import GoncharovArithmeticReduction
import ZagierExternal

/-!
# The integral higher symbol boundary maps to the full cyclic cut

First rationalize the unit in the second tensor factor. Antisymmetrization
places the lower symbol on the left, so its minus sign agrees with the
minus sign of the higher classical symbol in the cyclic presentation.
-/
noncomputable section
open scoped Classical TensorProduct
open ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 760
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

def integralNextMap :
    (↥((formal F).K (i+2)) ⊗[ℤ] Additive Fˣ) →+ Full.Square (W F) :=
  (Full.restoreMixed (W F)).toAddMonoidHom.comp
    ((TensorProduct.mapOfCompatibleSMul ℚ ℤ (Space (W F)) (Full.G F)).comp
      (TensorProduct.map (((formal F).K (i+2)).subtype.restrictScalars ℤ)
        (TensorProduct.mk ℤ ℚ (Additive Fˣ) 1))).toAddMonoidHom

theorem integralNextMap_tmul (x : ↥((formal F).K (i+2))) (y : Additive Fˣ) :
    integralNextMap F i (x ⊗ₜ[ℤ] y) =
      Full.restoreMixed (W F) (x.val ⊗ₜ[ℚ] ((1:ℚ) ⊗ₜ[ℤ] y)) := rfl

theorem integralNextMap_apply (a : Args F) :
    primitiveCut F (i+1) ((formal F).letter (i+1+2) (by omega) (Units.mk0 a.val a.property.1)) =
      integralNextMap F i (((formal F).letter (i+2) (by omega) (Units.mk0 a.val a.property.1))
        ⊗ₜ[ℤ] logZ F a.val) := by
  let x := Units.mk0 a.val a.property.1
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  have hl : (1:ℚ) ⊗ₜ[ℤ] logZ F a.val = Full.log (x:F) := by
    rw [Full.log_unit, logZ, DirectSymbol.logValue, dif_pos a.property.1]
    rfl
  rw [integralNextMap_tmul, hl]
  change fullCut F (-cor (W F) (1 :: (List.replicate (i+2) 0 ++ [(x:F)]))) =
    Full.restoreMixed (W F)
      ((-cor (W F) (1 :: (List.replicate (i+1) 0 ++ [(x:F)]))) ⊗ₜ[ℚ] Full.log (x:F))
  rw [map_neg, hd, Full.cut_step (W F) (Arel_le_W F), TensorProduct.neg_tmul,
    map_neg, Full.restoreMixed_tmul]

theorem integral_next :
    ∃ s : (↥((formal F).K (i+2)) ⊗[ℤ] Additive Fˣ) →+ Full.Square (W F), ∀ a : Args F,
      primitiveCut F (i+1) ((formal F).letter (i+1+2) (by omega) (Units.mk0 a.val a.property.1)) =
        s (((formal F).letter (i+2) (by omega) (Units.mk0 a.val a.property.1)) ⊗ₜ[ℤ] logZ F a.val) :=
  ⟨integralNextMap F i, integralNextMap_apply F i⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.integralNextMap_apply
#print axioms GoncharovCut.Presentation.Spec.integral_next
