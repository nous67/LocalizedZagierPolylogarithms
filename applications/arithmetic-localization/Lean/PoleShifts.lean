import SquareZeroStep

/-! First-order translations of both residual phases on their unit
locus. The nilpotent ideal makes the first-order formulas exact. -/
noncomputable section
open IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 2500000
namespace ArithmeticLocalization.PrimePower
variable {R S : Type*} [CommRing R] [CommRing S]

open Ring
namespace Band
variable {π : R →+* S} (B : Band π)

theorem factor {x : R} (hx : IsUnit x) (h : S) :
    x + B.u h = x * (1 + B.u (π (inverse x) * h)) := by
  rw [B.scale, mul_add, mul_one, ← mul_assoc, mul_inverse_cancel _ hx, one_mul]

theorem preserves {x : R} (hx : IsUnit x) (h : S) : IsUnit (x + B.u h) := by
  rw [B.factor hx]
  exact hx.mul (IsNilpotent.isUnit_one_add ⟨2, by rw [sq, B.nil]⟩)

theorem iff_unit (x : R) (h : S) : IsUnit (x + B.u h) ↔ IsUnit x :=
  ⟨fun h₁ => by simpa using B.preserves h₁ (-h), fun h₁ => B.preserves h₁ h⟩

theorem reciprocal {x : R} (hx : IsUnit x) (h : S) :
    inverse (x + B.u h) = inverse x * (1 + B.u (-(π (inverse x) * h))) := by
  have hh (y : S) : (1+B.u y)*(1+B.u (-y)) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_one, B.nil, map_neg]; ring
  have he := B.preserves hx h
  apply he.mul_left_cancel
  rw [mul_inverse_cancel _ he, B.factor hx, mul_mul_mul_comm,
    mul_inverse_cancel _ hx, one_mul, hh]

theorem linear (y : S) (t : ℕ) : (1+B.u y)^t = 1 + B.u (t*y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, B.nil, Nat.cast_succ, add_mul,
      one_mul, map_add]
    ring

theorem additive_pole (ψ : AddChar R ℂ) (c : R) (t : ℕ) {x : R} (hx : IsUnit x) (h : S) :
    ψ (c * inverse (x+B.u h)^t) = ψ (c * inverse x^t) *
      B.additive ψ (π (-(t:R) * c) * π (inverse x)^(t+1) * h) := by
  change _ = _ * ψ _
  rw [← AddChar.map_add_eq_mul, B.reciprocal hx, mul_pow, B.linear, mul_add, mul_one,
    mul_add, ← B.scale, ← B.scale]
  congr 3
  simp only [map_mul, map_pow, map_neg, map_natCast]
  ring

def signed {A : Type*} [CommRing A] (neg : Bool) (x : A) := if neg then inverse x else x

def sign {A : Type*} [CommRing A] (neg : Bool) : A := if neg then -1 else 1

theorem multiplicative_pole (χ : MulChar R ℂ) (neg : Bool) {x : R} (hx : IsUnit x) (h : S) :
    χ (signed neg (x+B.u h)) = χ (signed neg x) *
      B.multiplicative χ (π (sign neg) * π (inverse x)^(0+1) * h) := by
  cases neg
  · change χ (x+B.u h) = χ x * χ (1+B.u _)
    rw [B.factor hx, map_mul]
    simp [sign]
  · change χ (inverse (x+B.u h)) = χ (inverse x) * χ (1+B.u _)
    rw [B.reciprocal hx, map_mul]
    simp [sign]

end Band
end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.Band.additive_pole
#print axioms ArithmeticLocalization.PrimePower.Band.multiplicative_pole
