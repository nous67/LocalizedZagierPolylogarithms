import GoncharovFiveBasic

/-!
# The five-term combination has vanishing full cobracket

The complementary arguments have a common numerator x − y. Expanding
their logarithms reduces the calculation to an alternating tensor identity
in five vectors. No specialization relation has been applied yet.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type*} [Field F]

theorem Full.log_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Full.log (x / y) = Full.log x - Full.log y := by
  rw [eq_sub_iff_add_eq,← Full.log_mul (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

private def entry (x : F) : Full.V (Arel F) := (0, Full.log x)

private theorem entry_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    entry (x * y) = entry x + entry y :=
  Prod.ext (zero_add _).symm (Full.log_mul hx hy)

private theorem entry_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    entry (x / y) = entry x - entry y :=
  Prod.ext (sub_zero _).symm (Full.log_div hx hy)

theorem affine_cut_two (x : F) :
    Full.d F ((affine F).poly 2 x) =
      -Full.wedge (0,Full.log (1-x)) (0,Full.log x) := by
  change Full.d F (-cor (Arel F) [1,0,x]) = _
  rw [map_neg,Full.d_cor,Full.cut_two _ le_rfl]

private theorem alternating_cancel {U : Type*} [AddCommGroup U] [Module ℚ U]
    (a b c d e : U) :
    -Full.wedge c a - -Full.wedge d b + -Full.wedge (e-a) (b-a) -
      -Full.wedge (e-(a+d)) ((b-a)+(c-d)) + -Full.wedge (e-d) (c-d) = 0 := by
  simp only [Full.wedge,TensorProduct.tmul_sub,TensorProduct.sub_tmul,
    TensorProduct.tmul_add,TensorProduct.add_tmul]
  abel

theorem five_cut (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1)
    (hxy : x ≠ y) : Full.d F (five x y) = 0 := by
  have h₁ : 1-x ≠ 0 := sub_ne_zero.mpr hx'.symm
  have h₂ : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  have h₃ : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have e₁ : 1 - y / x = (x-y) / x := by field_simp
  have e₂ : 1 - (1-x) / (1-y) = (x-y) / (1-y) := by field_simp; ring
  have e₃ : 1 - y / x * ((1-x) / (1-y)) = (x-y) / (x * (1-y)) := by field_simp; ring
  have h (z : F) : Full.d F ((affine F).poly 2 z) =
      -Full.wedge (entry (1-z)) (entry z) := affine_cut_two z
  simp only [five,map_add,map_sub,h]
  rw [e₁,e₂,e₃,entry_div h₃ hx,entry_div h₃ h₂,entry_div h₃ (mul_ne_zero hx h₂),
    entry_mul hx h₂,entry_mul (div_ne_zero hy hx) (div_ne_zero h₁ h₂),
    entry_div hy hx,entry_div h₁ h₂]
  exact alternating_cancel _ _ _ _ _

end GoncharovCut.Presentation
#print axioms GoncharovCut.Presentation.affine_cut_two
#print axioms GoncharovCut.Presentation.five_cut
