import SupportDifferenceTransfer
import SupportPolynomialDifference

/-!
# External degree of a polynomial with a supported coefficient

A shift that fixes all labels of U fixes the coefficient. The finite
difference product then acts just on the polynomial factor.
-/

noncomputable section
open MvPolynomial Finset
namespace SupportDifference

variable {I V : Type} [AddCommGroup V] {σ J : Type*} (U : Finset I) (d : ℕ)
    (φ : (I → V) →+ (σ → ℝ)) (a : σ → ℝ)

theorem external_polynomial (P : MvPolynomial σ ℝ) (g : (I → V) → ℝ)
    (hp : P.totalDegree ≤ d)
    (hg : ∀ x y, (∀ i ∈ U, x i = y i) → g x = g y) :
    External U d (fun x => g x * eval (a + φ x) P) := by
  intro vs hl hv
  refine SupportPolynomial.kill_with_factor φ a P vs (by rw [hl]; exact Nat.lt_succ_of_le hp) g ?_
  intro v hmem x
  apply hg
  intro i hi
  rw [Pi.add_apply,hv v hmem i hi,add_zero]

theorem external_polynomial_sum (s : Finset J)
    (P : J → MvPolynomial σ ℝ) (g : J → (I → V) → ℝ)
    (hp : ∀ j ∈ s, (P j).totalDegree ≤ d)
    (hg : ∀ j ∈ s, ∀ x y, (∀ i ∈ U, x i = y i) → g j x = g j y) :
    External U d (fun x => ∑ j ∈ s, g j x * eval (a + φ x) (P j)) := by
  have h : External U d (∑ j ∈ s, fun x => g j x * eval (a + φ x) (P j)) :=
    external_sum d s _ fun j hj => external_polynomial U d φ a (P j) (g j) (hp j hj) (hg j hj)
  convert h using 1
  funext x
  rw [Finset.sum_apply]

end SupportDifference

#print axioms SupportDifference.external_polynomial
#print axioms SupportDifference.external_polynomial_sum
