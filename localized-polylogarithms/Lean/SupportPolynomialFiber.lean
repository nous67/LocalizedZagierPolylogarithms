import SupportTensorPiece
import SupportPolynomial

/-!
# Polynomial restrictions of supported functions

On a fiber with fixed labels in T, each continuous coefficient is constant.
An arbitrary list of differences gives a polynomial on the same fiber,
since a translate of this fiber again fixes the labels in T.
-/

noncomputable section
open MvPolynomial SupportDifference
namespace SupportTensor

variable {I J : Type} [Fintype I] [Fintype J] {T : Finset I} {r : ℝ} {f : Space I J → ℝ}

theorem Piece.on_fiber (hf : Piece T r f) (x : Space I J) :
    ∃ P : MvPolynomial (I × J) ℝ, ∀ y : Space I J, (∀ a ∈ T, y a = x a) →
      f y = eval (Function.uncurry y) P := by
  induction hf with
  | basic g _ hd P =>
    refine ⟨C (g x) * P, fun y hy => ?_⟩
    simp only [map_mul,eval_C,hd y x hy]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P,hP⟩ := ih₁
    obtain ⟨Q,hQ⟩ := ih₂
    refine ⟨P + Q, fun y hy => ?_⟩
    rw [Pi.add_apply,hP y hy,hQ y hy,map_add]

theorem Piece.fiber (hf : Piece T r f) (p : List (Space I J)) (x : Space I J) :
    ∃ P : MvPolynomial (I × J) ℝ, ∀ y : Space I J, (∀ a ∈ T, y a = x a) →
      product p f y = eval (Function.uncurry y) P := by
  induction p generalizing x with
  | nil => exact hf.on_fiber x
  | cons v l ih =>
    obtain ⟨P,hP⟩ := ih (x+v)
    obtain ⟨Q,hQ⟩ := ih x
    refine ⟨SupportPolynomial.translate (Function.uncurry v) P - Q, fun y hy => ?_⟩
    have hv : ∀ i ∈ T, (y+v) i = (x+v) i := by
      intro i hi
      rw [Pi.add_apply,Pi.add_apply,hy i hi]
    rw [product_cons,Module.End.mul_apply,delta_apply,hP (y+v) hv,hQ y hy,
      map_sub,SupportPolynomial.eval_translate]
    rfl

end SupportTensor
#print axioms SupportTensor.Piece.fiber
