import GoncharovSymmetryFormal
import GoncharovQuadCut
import GoncharovQuadSpecialize
import GoncharovQuadDescent

/-!
# Inversion in the formal trilogarithm

Both the logarithm and dilogarithm change sign under inversion, so the
difference of the two trilogarithms has zero full cut. Along the line
from one to the prescribed point this difference specializes to zero
at the first endpoint. The weight-three relations identify the endpoints.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3700

variable (F : Type) [Field F]

private theorem neg_w_neg (L : Full.G F) (T : Space (W F)) :
    w F (-L) (-T) = w F L T := by
  have hL : ((0,-L) : Full.V (W F)) = -(0,L) := Prod.ext neg_zero.symm rfl
  have hT : ((-T,0) : Full.V (W F)) = -(T,0) := Prod.ext rfl neg_zero.symm
  simp only [w,hL,hT,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]

private theorem log_inverse (x : F) (hx : x ≠ 0) : Full.log x⁻¹ = -Full.log x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Full.log_mul (inv_ne_zero hx) hx,inv_mul_cancel₀ hx,Full.log_one]

private theorem inverse_value (a : F) (z : RatFunc F)
    (hz : res (finiteResidue a) z ≠ 0) :
    res (finiteResidue a) z⁻¹ = (res (finiteResidue a) z)⁻¹ := by
  have hm : z ∈ finiteRing a := by
    by_contra hn
    exact hz (by rw [res,dif_neg hn])
  rw [← one_div,finiteResidue_div a (finiteRing a).one_mem hm hz,res_one,one_div]

variable [Infinite F]

theorem fullCut_poly_three_inv (x : F) (hx : x ≠ 0) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly 3 x⁻¹) =
    Full.descend (W F) (fullCompatible F) ((formal F).poly 3 x) := by
  rw [fullCut_poly_three F _ (inv_ne_zero hx),fullCut_poly_three F x hx,
    log_inverse F x hx,formal_inv,neg_w_neg]

local instance inversionRatFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem formal_three_inv (x : F) (hx : x ≠ 0) :
    (formal F).poly 3 x⁻¹ = (formal F).poly 3 x := by
  let z := dilogPath 1 x
  have hr0 : res (finiteResidue (0:F)) z = 1 := dilogPath_zero 1 x
  have hr1 : res (finiteResidue (1:F)) z = x := dilogPath_one 1 x
  have hn : z ≠ 0 := by
    intro he
    rw [he,res_zero] at hr0
    exact zero_ne_one hr0
  let y := (affine (RatFunc F)).poly 3 z⁻¹ - (affine (RatFunc F)).poly 3 z
  have hy : y ∈ (affine (RatFunc F)).weights 3 :=
    Submodule.sub_mem _ ((affine _).poly_mem_weights 3 _ (by decide))
      ((affine _).poly_mem_weights 3 _ (by decide))
  have hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
      (bar (RatFunc F) y) = 0 := by
    unfold y
    rw [map_sub,bar_poly_three,bar_poly_three,map_sub,fullCut_poly_three_inv _ z hn,sub_self]
  have he := quad_diff F y hy hd
  simp only [y,map_sub,atPoint_poly_three,bar_poly_three] at he
  rw [inverse_value F 0 z (by rw [hr0]; exact one_ne_zero),
    inverse_value F 1 z (by rw [hr1]; exact hx),hr0,hr1,inv_one,sub_self] at he
  exact sub_eq_zero.mp he.symm

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.fullCut_poly_three_inv
#print axioms GoncharovCut.Presentation.Spec.formal_three_inv
