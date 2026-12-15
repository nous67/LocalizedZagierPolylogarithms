import GoncharovSpecInduction
import GoncharovGenericCommute
import GoncharovRatAffineSpec
import GoncharovRatSpecCoeffs

/-!
# Specialization and descent over every infinite field

The recursive relations are stable under specializing a rational
parameter (Lemma 7). The full cobracket hence descends, and specialization
on the quotient commutes with it (Corollaries 8 and 9). The truncated
coalgebra on weights at least two has an independent grading and the
antisymmetry and Jacobi laws used in the depth reduction.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3200

theorem automorphismLift (F : Type*) [Field F] : AutomorphismLift F :=
  fun e => ⟨liftCoeffs e,fun x => ⟨sp_liftCoeffs_zero e x,sp_liftCoeffs_one e x⟩⟩

theorem reparameterize (F : Type*) [Field F] : Reparameterize F :=
  fun a b h => ⟨ρ a b h,fun x => ⟨sp_act_zero a b h x,sp_act_one a b h x⟩⟩

variable (F : Type*) [Field F] [Infinite F]

theorem regularSwap : RegularSwap F := ⟨swap F,exists_generic⟩

theorem specializes : Specializes F :=
  specializes_of automorphismLift reparameterize regularSwap F

theorem fullCompatible : Full.Compatible (W F) :=
  full_compatible_W F (specializes F)

theorem compatible : Compatible (W F) :=
  compatible_W F (specializes F)

/-- Higher weights of the formal quotient with the truncated cyclic cut. -/
def formal : Coalgebra F (Space (W F)) :=
  coalgebra _ ((basic_le_Arel F).trans (Arel_le_W F)) (compatible F)

theorem independent : iSupIndep (formal F).weights :=
  weights_indep _ ((basic_le_Arel F).trans (Arel_le_W F)) (compatible F) (homogeneous_W F)

theorem exhaustive : (⨆ n, (formal F).weights n) = ⊤ :=
  weights_top _ ((basic_le_Arel F).trans (Arel_le_W F)) (compatible F)

theorem anti : (formal F).Anti :=
  dualBracket_antisymm _ ((basic_le_Arel F).trans (Arel_le_W F)) (compatible F)

theorem jacobi : (formal F).Jacobi :=
  Presentation.jacobi _ ((basic_le_Arel F).trans (Arel_le_W F)) (compatible F)

local instance ratFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem full_point_cut (a : F) (x : Space (W (RatFunc F))) :
    Full.descend _ (fullCompatible F) (point (specializes F) a x) =
    TensorProduct.map (fullPoint (specializes F) a) (fullPoint (specializes F) a)
      (Full.descend _ (fullCompatible (RatFunc F)) x) :=
  point_cut (specializes F) a (specializes (RatFunc F)) x

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms specializes
#print axioms fullCompatible
#print axioms compatible
#print axioms formal
#print axioms independent
#print axioms exhaustive
#print axioms anti
#print axioms jacobi
#print axioms full_point_cut
