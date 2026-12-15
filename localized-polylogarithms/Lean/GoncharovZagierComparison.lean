import GoncharovArithmeticReduction
import ZagierExternal

/-!
# The formal primitive space as the integral Zagier comparison target

The real equivalence is the scalar extension of the period map restricted
to the full primitive kernel. The cycle map absorbs the factorial used in
the integral comparison. The reference period determinant therefore keeps
the normalization of the original primitive period map.
-/

noncomputable section
open NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (p : Periods F)
    (hd : GoncharovPeriod.Det (primitiveCut F i) (p i))
    (f : ↥(Cycles F (globalValues F) i) →+ ↥(LinearMap.ker (primitiveCut F i)))
    (hf : ∀ z, p i (f z).val = sumPeriods F (globalValues F) i z.val)

def comparison : ZagierIntegral.Comparison F (globalValues F) i where
  K := ↥(LinearMap.ker (primitiveCut F i))
  k := hd.choose
  r := LinearEquiv.ofBijective _ (GoncharovPeriod.Det.bijective _ _ hd)
  ψ := (i+1).factorial • f
  reg z := by
    change ((p i).comp (LinearMap.ker (primitiveCut F i)).subtype).liftBaseChange ℝ
      ((1:ℝ) ⊗ₜ[ℚ] (((i+1).factorial • f) z)) =
        ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z.val
    rw [LinearMap.liftBaseChange_tmul,one_smul,AddMonoidHom.smul_apply,map_nsmul,
      LinearMap.comp_apply,Submodule.subtype_apply,hf,Nat.cast_smul_eq_nsmul]

theorem comparison_k : (comparison F i p hd f hf).k = hd.choose := rfl

theorem comparison_psi (z : Cycles F (globalValues F) i) :
    (comparison F i p hd f hf).ψ z = (i+1).factorial • f z :=
  AddMonoidHom.smul_apply _ _ _

theorem comparison_lift (z : LinearMap.ker (primitiveCut F i)) :
    (comparison F i p hd f hf).r ((1:ℝ) ⊗ₜ[ℚ] z) = p i z.val := by
  change ((p i).comp (LinearMap.ker (primitiveCut F i)).subtype).liftBaseChange ℝ
    ((1:ℝ) ⊗ₜ[ℚ] z) = p i z.val
  rw [LinearMap.liftBaseChange_tmul,one_smul]
  rfl

theorem comparison_period (j : Place F (i+2)) :
    (comparison F i p hd f hf).r ((1:ℝ) ⊗ₜ[ℚ] (comparison F i p hd f hf).k j) =
      p i (hd.choose j).val :=
  comparison_lift F i p hd f hf (hd.choose j)

theorem comparison_covolume_iff :
    (comparison F i p hd f hf).covolume F (globalValues F) i ↔
      ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
        (a:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det (fun j => p i (hd.choose j).val) := by
  unfold ZagierIntegral.Comparison.covolume
  rw [funext (comparison_period F i p hd f hf)]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms comparison
#print axioms comparison_k
#print axioms comparison_psi
#print axioms comparison_lift
#print axioms comparison_period
#print axioms comparison_covolume_iff
