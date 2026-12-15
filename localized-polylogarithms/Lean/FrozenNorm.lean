import ProductFibers
import TileScales

/-!
# Size of a modulus supported by prescribed factors

The factors need not be coprime. The finite bound keeps the number of
prescribed labels and the norm of the auxiliary ideal explicit.
-/
noncomputable section
open NumberField Finset Real Filter TileScales

namespace FrozenNorm
variable {F : Type} [Field F] [NumberField F]

theorem finite {C : Type*} (T : Finset C) (z : C → 𝓞 F) (D f : Ideal (𝓞 F))
    {R : ℝ} (hD : D ≠ ⊥) (hz : ∀ j ∈ T, z j ≠ 0)
    (hbox : ∀ j ∈ T, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z j))‖ ≤ R)
    (hf : f ∣ D * ∏ j ∈ T, Ideal.span {z j}) :
    f ≠ ⊥ ∧ (Ideal.absNorm f : ℝ) ≤
      (Ideal.absNorm D : ℝ) * R^(Module.finrank ℚ F * T.card) := by
  have hn : D * ∏ j ∈ T, Ideal.span {z j} ≠ ⊥ :=
    mul_ne_zero hD (prod_ne_zero_iff.mpr fun j hj =>
      mt Ideal.span_singleton_eq_bot.mp (hz j hj))
  have hle := Ideal.dvd_iff_le.mp hf
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)
  refine ⟨ne_bot_of_le_ne_bot hn hle, ?_⟩
  refine le_trans (Nat.cast_le (α := ℝ) |>.mpr
    (Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le hle))) ?_
  rw [map_mul, map_prod, Nat.cast_mul, Nat.cast_prod, pow_mul, ← prod_const]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => by positivity) (fun j hj => ProductFibers.norm_le (hbox j hj)))
    (by positivity)

theorem bound (C : Type*) [Fintype C] (A B : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ t : ℕ in atTop, exp (B*t) ≤ exp ((t:ℝ)^2) ∧
      ∀ (T : Finset C) (z : C → 𝓞 F) (D f : Ideal (𝓞 F)), D ≠ ⊥ →
        (Ideal.absNorm D : ℝ) ≤ exp (B*t) → (∀ j ∈ T, z j ≠ 0) →
        (∀ j ∈ T, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z j))‖ ≤ A * height t) →
        f ∣ D * ∏ j ∈ T, Ideal.span {z j} → f ≠ ⊥ ∧
        (Ideal.absNorm f : ℝ) ≤ (height t)^(1+2*Module.finrank ℚ F * Fintype.card C) := by
  have hs (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [hs 1, hs A, hs B] with t ht ha hb
  have hx : B*t ≤ (t:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  refine ⟨exp_le_exp.mpr hx, ?_⟩
  intro T z D f hD hn hz hbox hf
  obtain ⟨h0,hl⟩ := finite T z D f hD hz hbox hf
  refine ⟨h0, hl.trans ?_⟩
  have hh : 1 ≤ height t := one_le_exp_iff.mpr (by positivity)
  have hp : 0 ≤ height t := zero_le_one.trans hh
  have h2 : (t:ℝ)^2 ≤ 10*(t:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (t:ℝ)) (sub_nonneg.mpr ht)]
  have hD' : (Ideal.absNorm D : ℝ) ≤ height t := hn.trans (exp_le_exp.mpr (hx.trans h2))
  have ha' : A ≤ height t := by
    refine le_trans ?_ (add_one_le_exp (10*(t:ℝ)^3))
    nlinarith
  rw [pow_add, pow_one, Nat.mul_assoc 2, pow_mul (height t) 2]
  refine mul_le_mul hD' ?_ (by positivity) hp
  have hx' : A * height t ≤ height t ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ha' hp
  exact (pow_le_pow_left₀ (mul_nonneg hA hp) hx' _).trans
    (pow_le_pow_right₀ (one_le_pow₀ hh) (Nat.mul_le_mul_left _ (card_le_univ T)))

end FrozenNorm
#print axioms FrozenNorm.finite
#print axioms FrozenNorm.bound
