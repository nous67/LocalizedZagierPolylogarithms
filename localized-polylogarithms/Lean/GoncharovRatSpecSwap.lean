import GoncharovRatSpec

/-!
# Interchanging the two rational variables

The map sending the first rational variable to the second and vice versa
is defined by clearing denominators once and using the polynomial swap.
It is an involution over every field.
-/
noncomputable section
open scoped Polynomial Polynomial.Bivariate nonZeroDivisors
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3400000
set_option maxRecDepth 2800
variable (F : Type*) [Field F]

private def outerPoly : F[X] →+* RatFunc (RatFunc F) :=
  (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F))).comp
    (Polynomial.mapRingHom RatFunc.C)

private theorem outerPoly_injective : Function.Injective (outerPoly F) :=
  (RatFunc.algebraMap_injective (RatFunc F)).comp
    (Polynomial.map_injective _ (RatFunc.C : F →+* RatFunc F).injective)

def outer : RatFunc F →+* RatFunc (RatFunc F) :=
  IsFractionRing.lift (outerPoly_injective F)

theorem outer_poly (p : F[X]) :
    outer F (algebraMap F[X] (RatFunc F) p) =
      algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (p.map RatFunc.C) :=
  IsFractionRing.lift_algebraMap (outerPoly_injective F) p

@[simp] theorem outer_C (x : F) : outer F (RatFunc.C x) = RatFunc.C (RatFunc.C x) := by
  rw [← RatFunc.algebraMap_C,outer_poly,Polynomial.map_C,RatFunc.algebraMap_C,RatFunc.algebraMap_C]

@[simp] theorem outer_X : outer F RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,outer_poly,Polynomial.map_X,RatFunc.algebraMap_X]

private def embedTwo : F[X][Y] →+* RatFunc (RatFunc F) :=
  (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F))).comp
    (Polynomial.mapRingHom (algebraMap F[X] (RatFunc F)))

private theorem embedTwo_injective : Function.Injective (embedTwo F) :=
  (RatFunc.algebraMap_injective (RatFunc F)).comp
    (Polynomial.map_injective _ (RatFunc.algebraMap_injective F))

private theorem swap_integral :
    Polynomial.eval₂RingHom ((outer F).comp (algebraMap F[X] (RatFunc F))) (RatFunc.C RatFunc.X) =
      (embedTwo F).comp (Polynomial.Bivariate.swap (R:=F)).toAlgHom.toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro x
      simp [embedTwo,Polynomial.coe_eval₂RingHom,Polynomial.coe_mapRingHom]
    · simp [embedTwo,Polynomial.coe_eval₂RingHom,Polynomial.coe_mapRingHom]
  · simp [embedTwo,Polynomial.coe_eval₂RingHom,Polynomial.coe_mapRingHom]

private theorem swapPoly_injective :
    Function.Injective (Polynomial.eval₂RingHom (outer F) (RatFunc.C RatFunc.X)) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  change Polynomial.eval₂ (outer F) (RatFunc.C RatFunc.X) p = 0 at hp
  have h := IsLocalization.integerNormalization_eval₂_eq_zero F[X]⁰ (outer F) p hp
  change Polynomial.eval₂RingHom ((outer F).comp (algebraMap F[X] (RatFunc F)))
    (RatFunc.C RatFunc.X) (IsLocalization.integerNormalization F[X]⁰ p) = 0 at h
  rw [swap_integral,RingHom.comp_apply] at h
  have h₁ := embedTwo_injective F (h.trans (map_zero (embedTwo F)).symm)
  have h₂ := (Polynomial.Bivariate.swap (R:=F)).injective
    (h₁.trans (map_zero (Polynomial.Bivariate.swap (R:=F))).symm)
  exact IsFractionRing.integerNormalization_eq_zero_iff.mp h₂

private def exchange : RatFunc (RatFunc F) →+* RatFunc (RatFunc F) :=
  IsFractionRing.lift (swapPoly_injective F)

private theorem exchange_poly (p : (RatFunc F)[X]) :
    exchange F (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) p) =
      Polynomial.eval₂ (outer F) (RatFunc.C RatFunc.X) p :=
  IsFractionRing.lift_algebraMap (swapPoly_injective F) p

@[simp] private theorem exchange_C (x : RatFunc F) :
    exchange F (RatFunc.C x) = outer F x := by
  rw [← RatFunc.algebraMap_C,exchange_poly,Polynomial.eval₂_C]

@[simp] private theorem exchange_X : exchange F RatFunc.X = RatFunc.C (RatFunc.X : RatFunc F) := by
  rw [← RatFunc.algebraMap_X,exchange_poly,Polynomial.eval₂_X]

@[simp] private theorem exchange_outer (x : RatFunc F) :
    exchange F (outer F x) = RatFunc.C x := by
  have h : (exchange F).comp (outer F) = RatFunc.C := by
    apply IsFractionRing.injective_comp_algebraMap (A:=F[X])
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  exact DFunLike.congr_fun h x

private theorem exchange_involutive : Function.Involutive (exchange F) := by
  have h : (exchange F).comp (exchange F) = RingHom.id (RatFunc (RatFunc F)) := by
    apply IsFractionRing.injective_comp_algebraMap (A:=(RatFunc F)[X])
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  exact fun x => DFunLike.congr_fun h x

def swap : RatFunc (RatFunc F) ≃+* RatFunc (RatFunc F) where
  toFun := exchange F
  invFun := exchange F
  left_inv := exchange_involutive F
  right_inv := exchange_involutive F
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem swap_C (x : RatFunc F) : swap F (RatFunc.C x) = outer F x :=
  exchange_C F x

@[simp] theorem swap_X : swap F RatFunc.X = RatFunc.C (RatFunc.X : RatFunc F) :=
  exchange_X F

@[simp] theorem swap_outer (x : RatFunc F) : swap F (outer F x) = RatFunc.C x :=
  exchange_outer F x

@[simp] theorem swap_swap (x : RatFunc (RatFunc F)) : swap F (swap F x) = x :=
  exchange_involutive F x

theorem swap_poly (p : (RatFunc F)[X]) :
    swap F (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) p) =
      Polynomial.eval₂ (outer F) (RatFunc.C RatFunc.X) p :=
  exchange_poly F p

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms outer_poly
#print axioms swap_C
#print axioms swap_X
#print axioms swap_outer
#print axioms swap_swap
#print axioms swap_poly
