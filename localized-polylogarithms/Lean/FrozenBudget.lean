import FrozenNorm

/-!
# Conductor budget from a bounded number of prescribed labels

The coordinate bound contributes only a fixed power of the box radius.
One factor of exp(t) absorbs that power, uniformly over all finite sets
of prescribed labels of cardinality at most k.
-/

noncomputable section
open NumberField Finset Real Filter TileScales

namespace FrozenBudget

theorem bound {F : Type} [Field F] [NumberField F] (k : ℕ) (A b : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ t : ℕ in atTop, ∀ {C : Type*} (T : Finset C) (z : C → 𝓞 F) (D f : Ideal (𝓞 F)),
      T.card ≤ k → D ≠ ⊥ → (Ideal.absNorm D : ℝ) ≤ exp (b*t) → (∀ j ∈ T, z j ≠ 0) →
      (∀ j ∈ T, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z j))‖ ≤ A * height t) →
      f ∣ D * ∏ j ∈ T, Ideal.span {z j} →
      (Ideal.absNorm f : ℝ) ≤ exp ((b+1)*t) * (height t)^(Module.finrank ℚ F * k) := by
  let d := Module.finrank ℚ F
  have hlarge : ∀ᶠ t : ℕ in atTop, (max A 1)^(d*k) ≤ (t : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with t ht
  intro C T z D f hk hD hn hz hbox hf
  have hh : 1 ≤ height t := one_le_exp_iff.mpr (by positivity)
  have hp : 0 ≤ height t := zero_le_one.trans hh
  have hpow := Nat.mul_le_mul_left d hk
  have hconst : A^(d*T.card) ≤ exp (t : ℝ) := by
    calc
      _ ≤ (max A 1)^(d*T.card) := pow_le_pow_left₀ hA (le_max_left _ _) _
      _ ≤ (max A 1)^(d*k) := pow_le_pow_right₀ (le_max_right _ _) hpow
      _ ≤ (t : ℝ) := ht
      _ ≤ exp (t : ℝ) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (FrozenNorm.finite T z D f hD hz hbox hf).2.trans ?_
  rw [mul_pow, ← mul_assoc, add_mul, one_mul, exp_add]
  exact mul_le_mul (mul_le_mul hn hconst (by positivity) (exp_pos _).le)
    (pow_le_pow_right₀ hh hpow) (by positivity) (by positivity)

end FrozenBudget
#print axioms FrozenBudget.bound
