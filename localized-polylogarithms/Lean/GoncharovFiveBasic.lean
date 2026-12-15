import GoncharovFullDescent
import GoncharovFullSymbol

/-!
# The five-term combination before imposing specialization relations
-/
noncomputable section
namespace GoncharovCut.Presentation

variable {F : Type*} [Field F]

def five (x y : F) : Space (Arel F) :=
  (affine F).poly 2 x - (affine F).poly 2 y + (affine F).poly 2 (y / x) -
  (affine F).poly 2 (y / x * ((1-x) / (1-y))) + (affine F).poly 2 ((1-x) / (1-y))

theorem five_weight (x y : F) : five x y ∈ (affine F).weights 2 := by
  have h (a : F) := (affine F).poly_mem_weights 2 a (by decide)
  let U := (affine F).weights 2
  exact U.add_mem (U.sub_mem (U.add_mem (U.sub_mem (h x) (h y)) (h _)) (h _)) (h _)

theorem five_diag (x : F) (hx : x ≠ 0) (hx' : x ≠ 1) :
    five x x = (affine F).poly 2 1 := by
  simp [five,div_self hx,div_self (sub_ne_zero.mpr hx'.symm)]

end GoncharovCut.Presentation
#print axioms GoncharovCut.Presentation.five_weight
#print axioms GoncharovCut.Presentation.five_diag
