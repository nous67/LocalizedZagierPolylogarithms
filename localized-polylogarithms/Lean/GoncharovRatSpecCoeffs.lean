import GoncharovRatSpecLift
import GoncharovRatAffine

/-! # Specialization commutes with field isomorphisms on coefficients -/
noncomputable section
namespace GoncharovCut.Presentation
variable {F K : Type*} [Field F] [Field K] (e : F ≃+* K)

namespace Spec

theorem finite_liftCoeffs (a : F) (f : RatFunc F) (hf : f ∈ finiteRing a) :
    liftCoeffs e f ∈ finiteRing (e a) ∧
      res (finiteResidue (e a)) (liftCoeffs e f) = e (res (finiteResidue a) f) :=
  finite_of_poly (Polynomial.mapEquiv e) e a (e a) (liftCoeffs_eval_poly e a) f hf

theorem sp_liftCoeffs (a : F) (z : Space (Arel (RatFunc F))) :
    sp (finiteResidue (e a)) (act (liftCoeffs e) z) = act e (sp (finiteResidue a) z) :=
  sp_of_poly (Polynomial.mapEquiv e) e a (e a) (liftCoeffs_eval_poly e a) z

theorem sp_liftCoeffs_zero (z : Space (Arel (RatFunc F))) :
    sp (finiteResidue (0:K)) (act (liftCoeffs e) z) = act e (sp (finiteResidue (0:F)) z) := by
  have h (b : K) (hb : e 0 = b) :
      sp (finiteResidue b) (act (liftCoeffs e) z) = act e (sp (finiteResidue (0:F)) z) := by
    subst b
    exact sp_liftCoeffs e 0 z
  exact h _ (map_zero e)

theorem sp_liftCoeffs_one (z : Space (Arel (RatFunc F))) :
    sp (finiteResidue (1:K)) (act (liftCoeffs e) z) = act e (sp (finiteResidue (1:F)) z) := by
  have h (b : K) (hb : e 1 = b) :
      sp (finiteResidue b) (act (liftCoeffs e) z) = act e (sp (finiteResidue (1:F)) z) := by
    subst b
    exact sp_liftCoeffs e 1 z
  exact h _ (map_one e)

end Spec
namespace Full
open Spec

theorem fullSpec_liftCoeffs (a : F) (z : V (Arel (RatFunc F))) :
    fullSpec (e a) (fullAct (liftCoeffs e) z) = fullAct e (fullSpec a z) :=
  Prod.ext (sp_liftCoeffs e a z.1) (logSpec_liftCoeffs e a z.2)

theorem fullSpec_liftCoeffs_zero (z : V (Arel (RatFunc F))) :
    fullSpec (0:K) (fullAct (liftCoeffs e) z) = fullAct e (fullSpec (0:F) z) := by
  simpa only [map_zero] using fullSpec_liftCoeffs e 0 z

theorem fullSpec_liftCoeffs_one (z : V (Arel (RatFunc F))) :
    fullSpec (1:K) (fullAct (liftCoeffs e) z) = fullAct e (fullSpec (1:F) z) := by
  simpa only [map_one] using fullSpec_liftCoeffs e 1 z

end Full
end GoncharovCut.Presentation
open GoncharovCut.Presentation.Spec GoncharovCut.Presentation.Full
#print axioms finite_liftCoeffs
#print axioms sp_liftCoeffs
#print axioms sp_liftCoeffs_zero
#print axioms sp_liftCoeffs_one
#print axioms fullSpec_liftCoeffs
#print axioms fullSpec_liftCoeffs_zero
#print axioms fullSpec_liftCoeffs_one
