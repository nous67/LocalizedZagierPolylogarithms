import SupportTensorPiece
import SupportPolynomialExternal

/-!
# Every explicit piece has a finite external degree

The bound is the maximum polynomial degree among the finitely many
generators used in the expression. No degree bound is needed on input.
-/
noncomputable section
open Finset SupportDifference
namespace SupportTensor

variable {I J : Type} [Fintype I] [Fintype J] {T : Finset I} {r : ℝ} {f : Space I J → ℝ}

theorem Piece.external (hf : Piece T r f) : ∃ d : ℕ, ∀ d' : ℕ, d ≤ d' → External T d' f := by
  induction hf with
  | basic g hg hd P =>
    let φ : Space I J →+ (I × J → ℝ) :=
      { toFun := Function.uncurry
        map_add' := fun _ _ => rfl
        map_zero' := rfl }
    refine ⟨P.totalDegree, fun d h => ?_⟩
    simpa only [zero_add] using external_polynomial T d φ 0 P g h hd
  | @add f g _ _ a b =>
    obtain ⟨d,hd⟩ := a
    obtain ⟨e,he⟩ := b
    refine ⟨max d e,?_⟩
    intro n hn vs hvs hv
    rw [map_add,hd n ((le_max_left _ _).trans hn) vs hvs hv,
      he n ((le_max_right _ _).trans hn) vs hvs hv,add_zero]

end SupportTensor
#print axioms SupportTensor.Piece.external
