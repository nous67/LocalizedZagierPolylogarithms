import GoncharovTriAffine

/-!
# The value of the affine quadrilateral functional on a classical letter

Two zero vertices leave the reciprocals of the two transformed arguments
in the three-term equation. Inversion applies even at zero because the
field and the scalar function use totalized inversion.
-/
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 1400000

variable {F : Type} [Field F] (P : F → ℝ) (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)
  (h3 : ∀ x : F, P x + P (1-x) + P (-x/(1-x)) = P 1)
include h0 hi h3

theorem quad_letter (x : F) : -quad P 1 0 0 x = P x := by
  have ha : (1-x)/(0-x) = (-x/(1-x))⁻¹ := by rw [zero_sub,inv_div]
  have hb : (0-1)/(x-1) = (1-x)⁻¹ := by
    rw [zero_sub,← neg_sub 1 x,neg_div_neg_eq,one_div]
  rw [quad,if_neg (fun h => one_ne_zero h.1),quadValue,ha,hb,hi,hi]
  simp only [sub_zero,sub_self,zero_div,div_zero,mul_zero,h0]
  linarith [h3 x]

theorem affineT_poly (x : F) : affineT P h0 hi ((affine F).poly 3 x) = P x := by
  change affineT P h0 hi (-cor (Arel F) [1,0,0,x]) = P x
  rw [map_neg,affineT_cor,quad_letter P h0 hi h3]

end GoncharovBW
#print axioms GoncharovBW.quad_letter
#print axioms GoncharovBW.affineT_poly
