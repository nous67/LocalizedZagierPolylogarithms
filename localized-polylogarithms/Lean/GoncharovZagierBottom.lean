import GoncharovArithmeticReduction
import ZagierExternal

/-!
# The weight-two integral Zagier boundary maps to the formal full cut

Rationalization on each logarithm gives an alternating integral pairing.
The signed reconstruction of its exterior square accounts for the
negative correlator used to define the classical symbol.
-/
noncomputable section
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 760
set_option maxRecDepth 3600

variable (F : Type) [Field F]

def rationalizePair : Additive Fˣ [⋀^Fin 2]→ₗ[ℤ] (⋀[ℚ]^2 (Full.G F)) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti ℚ 2 (M := Full.G F)).toMultilinearMap.restrictScalars ℤ).compLinearMap
      (fun _ => TensorProduct.mk ℤ ℚ (Additive Fˣ) 1)
  map_eq_zero_of_eq' v i j he hn :=
    (exteriorPower.ιMulti ℚ 2).map_eq_zero_of_eq
      (fun k => (1:ℚ) ⊗ₜ[ℤ] v k) (i:=i) (j:=j)
      (congrArg (fun x : Additive Fˣ => (1:ℚ) ⊗ₜ[ℤ] x) he) hn

def rationalizeExterior : (⋀[ℤ]^2 (Additive Fˣ)) →+ (⋀[ℚ]^2 (Full.G F)) :=
  (exteriorPower.alternatingMapLinearEquiv (rationalizePair F)).toAddMonoidHom

theorem rationalize_log (x : F) :
    (1:ℚ) ⊗ₜ[ℤ] ZagierIntegral.logZ F x = Full.log x := by
  by_cases h : x = 0
  · simp [h,ZagierIntegral.logZ,DirectSymbol.logValue]
  rw [ZagierIntegral.logZ,DirectSymbol.logValue,dif_pos h,Full.log,dif_pos h]
  rfl

theorem rationalize_bot (x : F) :
    rationalizeExterior F (ZagierIntegral.bot F x) =
      exteriorPower.ιMulti ℚ 2 ![Full.log (1-x),Full.log x] := by
  rw [rationalizeExterior,LinearMap.toAddMonoidHom_coe,ZagierIntegral.bot,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti ℚ 2
    (fun k => (1:ℚ) ⊗ₜ[ℤ] ![ZagierIntegral.logZ F (1-x),ZagierIntegral.logZ F x] k) = _
  apply congrArg (exteriorPower.ιMulti ℚ 2 (M:=Full.G F))
  funext k
  fin_cases k <;> exact rationalize_log F _

variable [NumberField F]

def integralBottomMap : (⋀[ℤ]^2 (Additive Fˣ)) →+ Full.Square (W F) :=
  (Full.restoreBase (W F)).toAddMonoidHom.comp (rationalizeExterior F)

theorem integralBottomMap_apply (a : ZagierIntegral.Args F) :
    primitiveCut F 0 ((formal F).letter 2 (by decide) (Units.mk0 a.val a.property.1)) =
      integralBottomMap F (ZagierIntegral.bot F a.val) := by
  let u := Units.mk0 a.val a.property.1
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  have h := Full.reconstruct_base (W F) (Arel_le_W F) (compatible F) (fullCut F) hd
    ((Full.truncated (W F) (Arel_le_W F) (compatible F)).letter 2 (by decide) u)
  rw [Full.baseMap_letter (W F) (Arel_le_W F) (compatible F) (fullCut F) hd] at h
  rw [integralBottomMap,AddMonoidHom.comp_apply,rationalize_bot]
  exact h.symm

theorem integral_bottom :
    ∃ b : (⋀[ℤ]^2 (Additive Fˣ)) →+ Full.Square (W F), ∀ a : ZagierIntegral.Args F,
      primitiveCut F 0 ((formal F).letter 2 (by decide) (Units.mk0 a.val a.property.1)) =
        b (ZagierIntegral.bot F a.val) :=
  ⟨integralBottomMap F,integralBottomMap_apply F⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.rationalize_bot
#print axioms GoncharovCut.Presentation.Spec.integral_bottom
