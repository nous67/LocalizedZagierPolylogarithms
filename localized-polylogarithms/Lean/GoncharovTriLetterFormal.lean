import GoncharovTriLetter
import GoncharovTriAffineDescent

/-! # Evaluation of the descended weight-three period on classical symbols -/
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 2200000

theorem formalT_poly {F : Type} [Field F] [Infinite F]
    (P : F → ℝ) (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)
    (hs : ∀ y : A (RatFunc F), y ∈ (affine (RatFunc F)).weights 3 →
      cutMod (R 2 (RatFunc F)) y = 0 →
      affineT P h0 hi (atPoint (0:F) y) = affineT P h0 hi (atPoint (1:F) y))
    (h3 : ∀ x : F, P x + P (1-x) + P (-x/(1-x)) = P 1) (x : F) :
    formalT P h0 hi hs ((formal F).poly 3 x) = P x := by
  rw [← bar_poly_three,formalT_bar,affineT_poly P h0 hi h3]

end GoncharovBW
#print axioms GoncharovBW.formalT_poly
