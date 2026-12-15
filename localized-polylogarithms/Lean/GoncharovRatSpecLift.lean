import GoncharovRatSpecFull
import GoncharovFullAct

/-! # Lifting field isomorphisms to rational coefficients and logarithms -/
noncomputable section
open scoped Polynomial TensorProduct
namespace GoncharovCut.Presentation
set_option maxHeartbeats 2200000
variable {F K : Type*} [Field F] [Field K] (e : F ≃+* K)

namespace Spec

def liftCoeffs : RatFunc F ≃+* RatFunc K :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)

theorem liftCoeffs_poly (p : F[X]) :
    liftCoeffs e (algebraMap F[X] (RatFunc F) p) =
      algebraMap K[X] (RatFunc K) (p.map e.toRingHom) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

@[simp] theorem liftCoeffs_C (a : F) : liftCoeffs e (RatFunc.C a) = RatFunc.C (e a) := by
  rw [← RatFunc.algebraMap_C,liftCoeffs_poly,Polynomial.map_C,RatFunc.algebraMap_C]
  rfl

@[simp] theorem liftCoeffs_X : liftCoeffs e RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,liftCoeffs_poly,Polynomial.map_X,RatFunc.algebraMap_X]

theorem liftCoeffs_eval_poly (a : F) (p : F[X]) :
    (Polynomial.mapEquiv e p).eval (e a) = e (p.eval a) := by
  change (p.map e.toRingHom).eval (e.toRingHom a) = e.toRingHom (p.eval a)
  rw [Polynomial.eval_map,Polynomial.eval₂_hom]

end Spec

namespace Full
open Spec

theorem firstCoeff_map (a : F) (p : F[X]) :
    firstCoeff (e a) (p.map e.toRingHom) = e (firstCoeff a p) := by
  have he : Polynomial.taylor (e a) (p.map e.toRingHom) =
      (Polynomial.taylor a p).map e.toRingHom := by
    rw [Polynomial.taylor_apply,Polynomial.taylor_apply,Polynomial.map_comp,
      Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
    rfl
  rw [firstCoeff_apply,firstCoeff_apply,he]
  have hs : ((Polynomial.taylor a p).map e.toRingHom).support =
      (Polynomial.taylor a p).support :=
    Polynomial.support_map_of_injective _ e.injective
  rw [Polynomial.trailingCoeff,Polynomial.natTrailingDegree,Polynomial.trailingDegree,
    hs,Polynomial.coeff_map]
  rfl

theorem leadingMap_liftCoeffs (a : F) (f : RatFunc F) :
    leadingMap (e a) (liftCoeffs e f) = e (leadingMap a f) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (A := F[X]) f
  rw [map_div₀,liftCoeffs_poly,liftCoeffs_poly,map_div₀,leadingMap_poly,leadingMap_poly,
    firstCoeff_map,firstCoeff_map,map_div₀,leadingMap_poly,leadingMap_poly,map_div₀]

theorem logSpec_liftCoeffs (a : F) (z : G (RatFunc F)) :
    logSpec (e a) (logAct (liftCoeffs e) z) = logAct e (logSpec a z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul b u =>
    have he : b ⊗ₜ[ℤ] u = b • log (u.toMul : RatFunc F) := by
      rw [log_unit,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
    rw [he,map_smul,map_smul,map_smul,map_smul,logAct_log,logSpec_apply,
      logSpec_apply,logAct_log,leadingMap_liftCoeffs]

end Full
end GoncharovCut.Presentation
open GoncharovCut.Presentation.Spec GoncharovCut.Presentation.Full
#print axioms liftCoeffs
#print axioms liftCoeffs_eval_poly
#print axioms leadingMap_liftCoeffs
#print axioms logSpec_liftCoeffs
