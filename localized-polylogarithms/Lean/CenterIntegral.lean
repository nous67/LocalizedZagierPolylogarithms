import Mathlib

/-!
# Integrating uniform approximation on expanding parameter boxes

In dimension d the box has volume 2^d exp(d b t). At t ≥ d one extra
power of exp(t) in the pointwise bound absorbs the factor 2^d.
-/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical
namespace CenterIntegral

def box (J : Type*) (b : ℝ) (t : ℕ) : Set (J → ℝ) :=
  Icc (fun _ => -exp (b*t)) (fun _ => exp (b*t))

variable (J : Type*) [Fintype J]

theorem volume_box (b : ℝ) (t : ℕ) :
    volume.real (box J b t) = (2:ℝ)^Fintype.card J * exp (Fintype.card J * b * t) := by
  have h : (fun _ : J => -exp (b*t)) ≤ (fun _ => exp (b*t)) :=
    fun _ => neg_le_self (exp_pos _).le
  rw [measureReal_def, box, Real.volume_Icc_pi_toReal h]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, mul_pow,
    ← exp_nat_mul, mul_assoc]

theorem cost (P b : ℝ) {t : ℕ} (ht : Fintype.card J ≤ t) :
    volume.real (box J b t) * exp (-((P + (Fintype.card J : ℝ)*b + 1)*t)) ≤
      exp (-P*t) := by
  have hd : (2:ℝ)^Fintype.card J ≤ exp t := by
    calc
      _ ≤ (exp 1)^Fintype.card J :=
        pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      _ ≤ _ := by rw [← exp_nat_mul, mul_one, exp_le_exp]; exact_mod_cast ht
  rw [volume_box, mul_assoc, ← exp_add]
  refine (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem norm_at (P b : ℝ) {t : ℕ} (ht : Fintype.card J ≤ t) (f g : (J → ℝ) → ℂ)
    (hf : IntegrableOn f (box J b t)) (hg : IntegrableOn g (box J b t))
    (hc : ∀ β ∈ box J b t, ‖f β - g β‖ ≤ exp (-((P + (Fintype.card J : ℝ)*b + 1)*t))) :
    (∫ β in box J b t, ‖f β - g β‖) ≤ exp (-P*t) := by
  have hfin : volume (box J b t) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  refine le_trans ?_ (cost J P b ht)
  simpa only [setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on (hf.sub hg).norm (integrableOn_const hfin) measurableSet_Icc hc

theorem norm_bound (P b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ f g : (J → ℝ) → ℂ,
      IntegrableOn f (box J b t) → IntegrableOn g (box J b t) →
      (∀ β ∈ box J b t, ‖f β - g β‖ ≤ exp (-((P + (Fintype.card J : ℝ)*b + 1)*t))) →
      (∫ β in box J b t, ‖f β - g β‖) ≤ exp (-P*t) := by
  filter_upwards [eventually_ge_atTop (Fintype.card J)] with t ht
  exact norm_at J P b ht

theorem bound (P b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ f g : (J → ℝ) → ℂ,
      IntegrableOn f (box J b t) → IntegrableOn g (box J b t) →
      (∀ β ∈ box J b t, ‖f β - g β‖ ≤ exp (-((P + (Fintype.card J : ℝ)*b + 1)*t))) →
      ‖(∫ β in box J b t, f β) - (∫ β in box J b t, g β)‖ ≤ exp (-P*t) := by
  filter_upwards [norm_bound J P b] with t ht
  intro f g hf hg hc
  rw [← integral_sub hf hg]
  exact (norm_integral_le_integral_norm _).trans (ht f g hf hg hc)

end CenterIntegral
#print axioms CenterIntegral.volume_box
#print axioms CenterIntegral.cost
#print axioms CenterIntegral.norm_at
#print axioms CenterIntegral.norm_bound
#print axioms CenterIntegral.bound
