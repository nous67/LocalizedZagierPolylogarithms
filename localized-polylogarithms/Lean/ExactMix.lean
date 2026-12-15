import MixingTransfer
import RoughPrime

/-!
# Exact additive energy at a large prime divisor

Only one quotient field of size greater than exp(t²) is needed.
The estimate holds for any subset of the exact additive characters.
-/
noncomputable section
open Filter Real NumberField MixingTransfer ResidueEnergy
open scoped Classical

namespace ExactMix

theorem decay {P b t : ℝ} (hP : 0 ≤ P) (hb : 0 ≤ b)
    (ht : 10 + P + 2*b ≤ t) :
    2 * exp (-(P+1)*t)^2 + 2 * ((2 * exp (b*t))^2 / exp (t^2)) ≤ exp (-P*t) := by
  have ht0 : 0 ≤ t := by linarith
  have h₁ : exp (-(P+1)*t)^2 ≤ exp (-(P+1)*t) := by
    rw [sq, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg hP ht0]
  have h₂ : (2 * exp (b*t))^2 / exp (t^2) ≤ 4 * exp (-(P+1)*t) := by
    rw [mul_pow, mul_div_assoc, sq (exp _), ← exp_add, ← exp_sub, show (2:ℝ)^2 = 4 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right ht ht0]
  have h₃ : 10 ≤ exp t := le_trans (by linarith : 10 ≤ t+1) (add_one_le_exp t)
  calc
    _ ≤ 10 * exp (-(P+1)*t) := by linarith
    _ ≤ exp t * exp (-(P+1)*t) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ = exp (-P*t) := by rw [← exp_add]; congr 1; ring

private def units (R : Type*) [CommRing R] [Fintype R] : Fintype Rˣ := inferInstance

theorem bound {F : Type} [Field F] [NumberField F] (P b : ℝ) (hP : 0 ≤ P) (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ f : Ideal (𝓞 F), f ≠ ⊥ →
      ∀ [Fintype (𝓞 F ⧸ f)] [Fintype (𝓞 F ⧸ f)ˣ],
      (∃ p : RoughPrime.Pr F, f ≤ p.asIdeal ∧ exp ((t:ℝ)^2) < (Ideal.absNorm p.asIdeal : ℝ)) →
      (Ideal.absNorm f : ℝ) / Fintype.card (𝓞 F ⧸ f)ˣ ≤ 2 * exp (b*t) →
      ∀ m : (𝓞 F ⧸ f)ˣ → ℂ, ‖∑ u, m u‖ ≤ 1 →
        scaled (Ideal.absNorm f) (center m) ≤ exp (-(P+1)*t) →
        ∀ T : Finset (AddChar (𝓞 F ⧸ f) ℂ), (∀ ψ ∈ T, ExactLevel.Exact ψ) →
          (∑ ψ ∈ T, ‖transform m ψ‖^2) ≤ exp (-P*t) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (10 + P + 2*b))] with t ht
  intro f _ i j
  have he : units (𝓞 F ⧸ f) = j := Subsingleton.elim _ _
  subst j
  rintro ⟨p,hp,hsize⟩ hratio m hm hmix T hT
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field _
  letI : Fintype (𝓞 F ⧸ p.asIdeal) := LocalEuler.enumeration F p
  have hf : Fintype.card (𝓞 F ⧸ f) = Ideal.absNorm f := Nat.card_eq_fintype_card.symm
  have hq : Fintype.card (𝓞 F ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal :=
    Nat.card_eq_fintype_card.symm
  rw [← hf] at hmix hratio
  have h := exact_bound (Ideal.Quotient.factor hp) (Ideal.Quotient.factor_surjective hp)
    T hT m hm hmix
  rw [hq] at h
  refine h.trans (le_trans ?_ (decay hP hb ht))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hratio 2)
    (exp_pos _) hsize.le

end ExactMix
#print axioms ExactMix.decay
#print axioms ExactMix.bound
