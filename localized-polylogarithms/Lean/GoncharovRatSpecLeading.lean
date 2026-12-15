import GoncharovRatSpec

/-!
# Leading coefficient at finite points of the rational function field

Replace the variable by a + X and take the lowest nonzero coefficient.
This is multiplicative, so it extends to all rational functions including
those with a zero or a pole at a. On units of the local ring it agrees
with the residue.
-/
noncomputable section
open scoped Polynomial Classical nonZeroDivisors
namespace GoncharovCut.Presentation.Full
open Spec
set_option maxHeartbeats 1800000

variable {F : Type*} [Field F] (a : F)

def firstCoeff : F[X] →*₀ F where
  toFun p := (Polynomial.taylor a p).trailingCoeff
  map_zero' := by rw [map_zero, Polynomial.trailingCoeff_zero]
  map_one' := by simp [Polynomial.trailingCoeff]
  map_mul' p q := by rw [Polynomial.taylor_mul,Polynomial.trailingCoeff_mul]

theorem firstCoeff_apply (p : F[X]) :
    firstCoeff a p = (Polynomial.taylor a p).trailingCoeff := rfl

@[simp] theorem firstCoeff_eq_zero (p : F[X]) : firstCoeff a p = 0 ↔ p = 0 := by
  rw [firstCoeff_apply,Polynomial.trailingCoeff_eq_zero,Polynomial.taylor_eq_zero]

theorem firstCoeff_eval (p : F[X]) (h : p.eval a ≠ 0) : firstCoeff a p = p.eval a := by
  have he : (Polynomial.taylor a p).coeff 0 ≠ 0 := by simpa using h
  have hd : (Polynomial.taylor a p).natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero he)
  rw [firstCoeff_apply,Polynomial.trailingCoeff,hd,Polynomial.taylor_coeff_zero]

def leadingMap : RatFunc F →*₀ F :=
  RatFunc.liftMonoidWithZeroHom (firstCoeff a) (by
    intro p hp
    change firstCoeff a p ∈ F⁰
    exact mem_nonZeroDivisors_of_ne_zero ((firstCoeff_eq_zero a p).not.mpr
      (nonZeroDivisors.ne_zero hp)))

theorem leadingMap_fraction (f : RatFunc F) :
    leadingMap a f = firstCoeff a f.num / firstCoeff a f.denom :=
  RatFunc.liftMonoidWithZeroHom_apply _ _ _

theorem leadingMap_poly (p : F[X]) :
    leadingMap a (algebraMap F[X] (RatFunc F) p) = firstCoeff a p := by
  rw [leadingMap_fraction,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,map_one,div_one]

@[simp] theorem leadingMap_C (x : F) : leadingMap a (RatFunc.C x) = x := by
  rw [leadingMap_fraction,RatFunc.num_C,RatFunc.denom_C,map_one,div_one,
    firstCoeff_apply,Polynomial.taylor_C,Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_C,Polynomial.coeff_C_zero]

@[simp] theorem leadingMap_parameter :
    leadingMap a (RatFunc.X - RatFunc.C a) = 1 := by
  rw [← RatFunc.algebraMap_X,← RatFunc.algebraMap_C,← map_sub,leadingMap_poly,
    firstCoeff_apply,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,
    add_sub_cancel_right,Polynomial.trailingCoeff,Polynomial.natTrailingDegree_X,
    Polynomial.coeff_X_one]

theorem leadingMap_residue (f : RatFunc F) (h : res (finiteResidue a) f ≠ 0) :
    leadingMap a f = res (finiteResidue a) f := by
  rw [finite_res,RatFunc.eval,Polynomial.eval₂_id,Polynomial.eval₂_id] at h ⊢
  have hn : f.num.eval a ≠ 0 := fun e => h (by rw [e,zero_div])
  have hd : f.denom.eval a ≠ 0 := fun e => h (by rw [e,div_zero])
  rw [leadingMap_fraction,firstCoeff_eval a _ hn,firstCoeff_eval a _ hd]

theorem leadingMap_normalized (f : RatFunc F) (n : ℤ)
    (h : res (finiteResidue a) ((RatFunc.X - RatFunc.C a)^n * f) ≠ 0) :
    leadingMap a f = res (finiteResidue a) ((RatFunc.X - RatFunc.C a)^n * f) := by
  rw [← leadingMap_residue a _ h,map_mul,map_zpow₀,leadingMap_parameter,one_zpow,one_mul]

end GoncharovCut.Presentation.Full
open GoncharovCut.Presentation.Full
#print axioms leadingMap
#print axioms leadingMap_parameter
#print axioms leadingMap_residue
#print axioms leadingMap_normalized
