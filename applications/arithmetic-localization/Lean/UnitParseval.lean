import PrimitiveBlock

/-! Multiplicative Parseval on the unit group, with counting measure on
both sides. Works also for the quotient by the unit ideal. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1600000

namespace ArithmeticLocalization.Units
variable {R : Type*} [CommRing R] [Fintype R]

variable [Fintype (MulChar R ℂ)]

theorem orthogonal (x y : Rˣ) :
    (∑ χ : MulChar R ℂ, χ x * conj (χ y)) =
      if x = y then (Fintype.card Rˣ : ℂ) else 0 := by
  have twist (χ : MulChar R ℂ) : χ x * conj (χ y) = χ (↑(x * y⁻¹) : R) := by
    change χ x * star (χ y) = _
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, Units.val_mul, map_mul]
  simp_rw [twist]
  split_ifs with h
  · subst y
    have e : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
      simpa only [Nat.card_eq_fintype_card] using
        MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
    simp [e]
  have hn : (↑(x * y⁻¹) : R) ≠ 1 := by
    rw [Ne, Units.val_eq_one, mul_inv_eq_one]; exact h
  obtain ⟨η, hη⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hn
  let z : R := ↑(x * y⁻¹)
  have e : η z * (∑ χ : MulChar R ℂ, χ z) = ∑ χ : MulChar R ℂ, χ z := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft η) _ _ (fun χ => (MulChar.mul_apply η χ z).symm)
  exact (mul_eq_zero.mp (show (η z - 1) * (∑ χ : MulChar R ℂ, χ z) = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hη)

def transform (f : Rˣ → ℂ) (χ : MulChar R ℂ) : ℂ := ∑ u : Rˣ, f u * χ u

theorem parseval (f : Rˣ → ℂ) :
    (∑ χ : MulChar R ℂ, ‖transform f χ‖ ^ 2) =
      Fintype.card Rˣ * ∑ u, ‖f u‖ ^ 2 := by
  have e : (∑ χ : MulChar R ℂ, transform f χ * conj (transform f χ)) =
      (Fintype.card Rˣ : ℂ) * ∑ u, f u * conj (f u) := by
    simp only [transform, map_sum, map_mul, Fintype.sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    have h (y : Rˣ) : (∑ χ : MulChar R ℂ,
        f x * χ x * (conj (f y) * conj (χ y))) =
        f x * conj (f y) * (if x = y then (Fintype.card Rˣ : ℂ) else 0) := by
      simp_rw [mul_mul_mul_comm (f x) _ (conj (f y))]
      rw [← mul_sum, orthogonal]
    simp_rw [h]
    simp [mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using e

end ArithmeticLocalization.Units
#print axioms ArithmeticLocalization.Units.parseval
