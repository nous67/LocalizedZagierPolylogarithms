import ArtinReturns

/-! Lemma 4.1 over ℚ. Extend the value of a symbol by zero at 0 and 1.
Only the five-term relation for distinct nondegenerate arguments is
needed. -/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

variable {V : Type} [AddCommGroup V] [Module ℚ V]

structure FiveTerm (f : F → V) : Prop where
  zero : f 0 = 0
  one : f 1 = 0
  rel : ∀ x y, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y →
    f x - f y + f (y/x) - f (y/x*((1-x)/(1-y))) + f ((1-x)/(1-y)) = 0

namespace FiveTerm
variable {f : F → ℚ} (h : FiveTerm f)
include h

omit [CharZero F] in
theorem pair (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1) :
    f x - f y + f (y/x) - f (y/x*((1-x)/(1-y))) + f ((1-x)/(1-y)) = 0 := by
  by_cases e : x = y
  · subst y
    rw [div_self hx,div_self (sub_ne_zero.mpr (Ne.symm hx')),one_mul,h.one]
    ring
  exact h.rel _ _ hx hx' hy hy' e

omit [CharZero F] in
theorem symmetric (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1) :
    f x + f x⁻¹ - (f y + f y⁻¹) + (f (y/x) + f (y/x)⁻¹) = 0 := by
  have e := h.pair x⁻¹ y⁻¹ (inv_ne_zero hx) (inv_ne_one.mpr hx') (inv_ne_zero hy)
    (inv_ne_one.mpr hy')
  have h1 : 1-y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
  have h2 : (1-x⁻¹)/(1-y⁻¹) = y/x*((1-x)/(1-y)) := by
    have h3 : y-1 ≠ 0 := sub_ne_zero.mpr hy'
    field_simp
    ring
  have h3 : y⁻¹/x⁻¹ = (y/x)⁻¹ := by simp [div_eq_mul_inv,mul_comm]
  rw [h2,h3,inv_mul_cancel_left₀ (div_ne_zero hy hx)] at e
  linarith only [e,h.pair x y hx hx' hy hy']

theorem inverse (a : F) : f a⁻¹ = -f a := by
  by_cases ha : a = 0
  · simp [ha,h.zero]
  by_cases ha' : a = 1
  · simp [ha',h.one]
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset ({0,1,a⁻¹} : Finset F)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  have hy := mul_ne_zero ha hx.1
  have hy' : a*x ≠ 1 := fun e => hx.2.2 (eq_inv_of_mul_eq_one_right e)
  have e := h.symmetric x (a*x) hx.1 hx.2.1 hy hy'
  have e' := h.symmetric (a*x) x hy hy' hx.1 hx.2.1
  rw [mul_div_cancel_right₀ a hx.1] at e
  rw [← inv_div,mul_div_cancel_right₀ a hx.1,inv_inv] at e'
  linarith only [e,e']

theorem complement_pair (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1) :
    f x + f (1-x) = f y + f (1-y) := by
  have e := h.pair (1-x) (1-y) (sub_ne_zero.mpr (Ne.symm hx')) (by simpa)
    (sub_ne_zero.mpr (Ne.symm hy')) (by simpa)
  rw [sub_sub_cancel,sub_sub_cancel,← inv_div (1-x) (1-y),← inv_div y x,
    ← mul_inv_rev,h.inverse,h.inverse,h.inverse] at e
  linarith only [e,h.pair x y hx hx' hy hy']

theorem complement (x : F) : f (1-x) = -f x := by
  by_cases hx : x = 0
  · simp [hx,h.one,h.zero]
  by_cases hx' : x = 1
  · simp [hx',h.one,h.zero]
  have e := h.complement_pair 2 2⁻¹ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := h.inverse (-1)
  rw [inv_neg,inv_one] at he
  rw [show (1:F)-2 = -1 by ring,show (1:F)-2⁻¹ = 2⁻¹ by norm_num,h.inverse] at e
  have hy := h.complement_pair x 2 hx hx' (by norm_num) (by norm_num)
  rw [show (1:F)-2 = -1 by ring] at hy
  linarith only [e,he,hy]

theorem duplicate (x : F) : f (x^2) = 2 * (f x + f (-x)) := by
  by_cases hx : x = 0
  · simp [hx,h.zero]
  by_cases hx' : x = 1 ∨ x = -1
  · have e := h.inverse (-1)
    rw [inv_neg,inv_one] at e
    rcases hx' with rfl|rfl <;> simp [h.one] <;> linarith
  have he := h.pair x (x^2) hx (not_or.mp hx').1 (pow_ne_zero _ hx)
    (mt sq_eq_one_iff.mp hx')
  have hm : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm (not_or.mp hx').1)
  have hp : 1+x ≠ 0 := fun e => (not_or.mp hx').2 (by linear_combination e)
  rw [show x^2/x = x by field_simp,show (1-x)/(1-x^2) = (1+x)⁻¹ by
        rw [show 1-x^2 = (1-x)*(1+x) by ring]; field_simp,
      show x*(1+x)⁻¹ = 1-(1+x)⁻¹ by field_simp; ring,h.complement,h.inverse] at he
  have hc := h.complement (-x)
  rw [sub_neg_eq_add] at hc
  linarith only [he,hc]

end FiveTerm
end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.FiveTerm.inverse
#print axioms ArtinRegulators.Squares.FiveTerm.complement
#print axioms ArtinRegulators.Squares.FiveTerm.duplicate
