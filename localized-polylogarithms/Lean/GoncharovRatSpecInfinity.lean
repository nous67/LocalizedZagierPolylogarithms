import GoncharovRatSpecLog

/-!
# The place at infinity

The involution t ↦ t⁻¹ transports the valuation subring and residue map
at zero to infinity. The residue of t⁻¹ is zero, while t has a pole.
The same change of variable specializes the logarithmic summand.
-/
noncomputable section
open scoped Polynomial
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2800000
variable (F : Type*) [Field F]

private theorem invX_injective :
    Function.Injective ((Polynomial.aeval (RatFunc.X : RatFunc F)⁻¹ :
      F[X] →ₐ[F] RatFunc F).toRingHom) := by
  apply transcendental_iff_injective.mp
  exact fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

def reciprocal : RatFunc F →+* RatFunc F :=
  IsFractionRing.lift (invX_injective F)

theorem reciprocal_poly (p : F[X]) :
    reciprocal F (algebraMap F[X] (RatFunc F) p) =
      Polynomial.aeval (RatFunc.X : RatFunc F)⁻¹ p :=
  IsFractionRing.lift_algebraMap (invX_injective F) p

@[simp] theorem reciprocal_C (x : F) : reciprocal F (RatFunc.C x) = RatFunc.C x := by
  rw [← RatFunc.algebraMap_C,reciprocal_poly,Polynomial.aeval_C]
  rfl

@[simp] theorem reciprocal_X : reciprocal F RatFunc.X = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X,reciprocal_poly,Polynomial.aeval_X]
  rfl

theorem reciprocal_involutive : Function.Involutive (reciprocal F) := by
  have h : (reciprocal F).comp (reciprocal F) = RingHom.id (RatFunc F) := by
    apply IsFractionRing.injective_comp_algebraMap (A:=F[X])
    apply Polynomial.ringHom_ext
    · intro x
      simp
    · simp
  exact fun f => DFunLike.congr_fun h f

def inftyRing : ValuationSubring (RatFunc F) :=
  (finiteRing (0:F)).comap (reciprocal F)

theorem inftyRing_iff (f : RatFunc F) :
    f ∈ inftyRing F ↔ reciprocal F f ∈ finiteRing (0:F) := Iff.rfl

@[simp] theorem inftyRing_C (x : F) : RatFunc.C x ∈ inftyRing F := by
  rw [inftyRing_iff,reciprocal_C]
  exact finiteRing_C _ _

@[simp] theorem inftyRing_inv_X : RatFunc.X⁻¹ ∈ inftyRing F := by
  rw [inftyRing_iff,map_inv₀,reciprocal_X,inv_inv]
  exact finiteRing_X _

@[simp] theorem inftyRing_not_X : RatFunc.X ∉ inftyRing F := by
  rw [inftyRing_iff,reciprocal_X,finiteRing_inverse_iff (0:F) (finiteRing_X _) RatFunc.X_ne_zero,
    finiteResidue_X]
  simp

def intoZero : inftyRing F →+* finiteRing (0:F) where
  toFun f := ⟨reciprocal F f.val,f.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def inftyResidue : inftyRing F →+* F :=
  (finiteResidue (0:F)).comp (intoZero F)

theorem infty_res (f : RatFunc F) :
    res (inftyResidue F) f = res (finiteResidue (0:F)) (reciprocal F f) := by
  by_cases h : f ∈ inftyRing F
  · rw [res,dif_pos h,res,dif_pos ((inftyRing_iff F _).mp h)]
    rfl
  · rw [res,dif_neg h,res,dif_neg (mt (inftyRing_iff F _).mpr h)]

@[simp] theorem inftyResidue_C (x : F) : res (inftyResidue F) (RatFunc.C x) = x := by
  rw [infty_res,reciprocal_C,finiteResidue_C]

@[simp] theorem inftyResidue_inv_X : res (inftyResidue F) RatFunc.X⁻¹ = 0 := by
  rw [infty_res,map_inv₀,reciprocal_X,inv_inv,finiteResidue_X]

theorem inftyResidue_surjective : Function.Surjective (inftyResidue F) := by
  intro x
  refine ⟨⟨RatFunc.C x,inftyRing_C F x⟩,?_⟩
  have h := inftyResidue_C F x
  rw [res,dif_pos (inftyRing_C F x)] at h
  exact h

end GoncharovCut.Presentation.Spec

namespace GoncharovCut.Presentation.Full
open Spec
variable (F : Type*) [Field F]

def inftyLeading : RatFunc F →*₀ F :=
  (leadingMap (0:F)).comp (reciprocal F).toMonoidWithZeroHom

@[simp] theorem inftyLeading_C (x : F) : inftyLeading F (RatFunc.C x) = x := by
  change leadingMap (0:F) (reciprocal F (RatFunc.C x)) = x
  rw [reciprocal_C,leadingMap_C]

@[simp] theorem inftyLeading_parameter : inftyLeading F RatFunc.X⁻¹ = 1 := by
  change leadingMap (0:F) (reciprocal F RatFunc.X⁻¹) = 1
  rw [map_inv₀,reciprocal_X,inv_inv]
  simpa using leadingMap_parameter (0:F)

theorem inftyLeading_residue (f : RatFunc F) (h : res (inftyResidue F) f ≠ 0) :
    inftyLeading F f = res (inftyResidue F) f := by
  rw [infty_res] at h ⊢
  exact leadingMap_residue (0:F) (reciprocal F f) h

def logSpecInfinity : G (RatFunc F) →ₗ[ℚ] G F :=
  logMap (inftyLeading F)

theorem logSpecInfinity_apply (f : RatFunc F) :
    logSpecInfinity F (log f) = log (inftyLeading F f) := logMap_apply _ f

end GoncharovCut.Presentation.Full
open GoncharovCut.Presentation.Spec GoncharovCut.Presentation.Full
#print axioms reciprocal_involutive
#print axioms inftyRing_not_X
#print axioms inftyResidue_surjective
#print axioms inftyResidue_inv_X
#print axioms inftyLeading_residue
#print axioms logSpecInfinity_apply
