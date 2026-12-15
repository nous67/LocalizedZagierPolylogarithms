import ZagierThreeIdentity
import ZagierThreeDerivative
import ZagierThreeContinuous

/-! # Three-term identity for the real Zagier trilogarithm -/
namespace ZagierThree

theorem three_derivative (x : ℝ) (hx : 0 < x) (hb : x < 1/2) :
    HasDerivAt (fun t => D t + D (1-t) + D (-t/(1-t))) 0 x :=
  three_derivative_of D deriv_D x hx hb

theorem three_identity (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    D x + D (1-x) + D (-x/(1-x)) = D 1 :=
  three_identity_of D deriv_D D_cont D_zero x hx hb

theorem three_term : 2 * D (1/2) + D (-1) = D 1 := by
  have he := three_identity (1/2) (by norm_num) le_rfl
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show -(1/2:ℝ)/(1/2) = -1 by norm_num,← two_mul] at he
  exact he

end ZagierThree
#print axioms ZagierThree.three_derivative
#print axioms ZagierThree.three_identity
#print axioms ZagierThree.three_term
