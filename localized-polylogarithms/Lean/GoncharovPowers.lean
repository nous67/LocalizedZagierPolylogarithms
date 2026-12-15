import DirectSymbol

/-!
# Positive powers of a signed coefficient triple

The coefficient convention is aU + bV + cW = 0. Thus the denominator
coefficient is -c. The offset coordinates are ordered as log(1-x), log(x).
-/
noncomputable section
open NumberField
namespace DirectSymbol

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    (ℓ : Additive Fˣ →+ V)

theorem log_pow (x : F) (t : ℕ) : logValue ℓ (x ^ t) = t • logValue ℓ x := by
  induction t with
  | zero => rw [pow_zero, log_one, zero_smul]
  | succ t ih =>
    by_cases hx : x = 0
    · subst x
      simp [logValue]
    · rw [pow_succ, log_mul ℓ (pow_ne_zero _ hx) hx, ih, succ_nsmul]

end DirectSymbol

namespace MainData.Coeff
open DirectSymbol
set_option maxHeartbeats 1300000

variable {F : Type} [Field F] [NumberField F] (d : MainData.Coeff F)

/-- Raise each of the coefficients in aU + bV = (-c)W to a positive power. -/
def power (t : ℕ) (ht : 0 < t) : MainData.Coeff F where
  a := d.a ^ t
  b := d.b ^ t
  c := -((-d.c) ^ t)
  ne := by
    rw [mul_neg, ← mul_pow, ← mul_pow, mul_neg]
    exact neg_ne_zero.mpr (pow_ne_zero t (neg_ne_zero.mpr d.ne))
  ab := d.ab.pow
  ac := d.ac.neg_right.pow.neg_right
  bc := d.bc.neg_right.pow.neg_right
  two := by
    intro p hp
    rw [mul_neg, ← mul_pow, ← mul_pow, mul_neg]
    exact p.asIdeal.neg_mem (p.asIdeal.pow_mem_of_mem (p.asIdeal.neg_mem (d.two p hp)) t ht)

@[simp] theorem power_a (t : ℕ) (ht : 0 < t) : (d.power t ht).a = d.a ^ t := rfl

@[simp] theorem power_b (t : ℕ) (ht : 0 < t) : (d.power t ht).b = d.b ^ t := rfl

@[simp] theorem power_c (t : ℕ) (ht : 0 < t) : (d.power t ht).c = -((-d.c) ^ t) := rfl

theorem left_ratio_power (t : ℕ) (ht : 0 < t) :
    ((d.power t ht).a : F) / -((d.power t ht).c : F) =
      ((d.a : F) / -(d.c : F)) ^ t := by
  simp [div_pow]

theorem right_ratio_power (t : ℕ) (ht : 0 < t) :
    ((d.power t ht).b : F) / -((d.power t ht).c : F) =
      ((d.b : F) / -(d.c : F)) ^ t := by
  simp [div_pow]

variable {V : Type*} [AddCommGroup V] (ℓ : Additive Fˣ →+ V)

def offsets : V × V :=
  (logValue ℓ ((d.b : F) / -(d.c : F)), logValue ℓ ((d.a : F) / -(d.c : F)))

theorem offsets_power (t : ℕ) (ht : 0 < t) :
    (d.power t ht).offsets ℓ = t • d.offsets ℓ := by
  rw [offsets, d.left_ratio_power, d.right_ratio_power, log_pow, log_pow]
  rfl

theorem offsets_power_real [Module ℝ V] (t : ℕ) (ht : 0 < t) :
    (d.power t ht).offsets ℓ = (t : ℝ) • d.offsets ℓ := by
  rw [d.offsets_power, Nat.cast_smul_eq_nsmul]

/-- Archimedean positivity applies to the three unsigned coefficients. -/
def TotallyPositive : Prop :=
  ∀ σ : F →+* ℝ, 0 < σ d.a ∧ 0 < σ d.b ∧ 0 < σ (-(d.c : F))

theorem power_positive (hd : d.TotallyPositive) (t : ℕ) (ht : 0 < t) :
    (d.power t ht).TotallyPositive := by
  intro σ
  obtain ⟨ha,hb,hc⟩ := hd σ
  simpa using And.intro (pow_pos ha t) (And.intro (pow_pos hb t) (pow_pos hc t))

theorem even_power_positive (t : ℕ) (ht : 0 < t) (he : Even t) :
    (d.power t ht).TotallyPositive := by
  intro σ
  have hn : (d.a : F) * (d.b : F) * (d.c : F) ≠ 0 := by exact_mod_cast d.ne
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  simpa using And.intro (he.pow_pos ((map_ne_zero σ).mpr ha)) (And.intro
      (he.pow_pos ((map_ne_zero σ).mpr hb)) (he.pow_pos ((map_ne_zero σ).mpr (neg_ne_zero.mpr hc))))

end MainData.Coeff

#print axioms DirectSymbol.log_pow
#print axioms MainData.Coeff.power
#print axioms MainData.Coeff.offsets_power
#print axioms MainData.Coeff.offsets_power_real
#print axioms MainData.Coeff.power_positive
#print axioms MainData.Coeff.even_power_positive

