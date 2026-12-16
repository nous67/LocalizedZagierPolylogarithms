import DivisorLabels
import LargeApproximation

/-! A uniform power of log X for all the groups in §6. We can spend
a larger fixed exponent on this count because B is chosen afterwards. -/
noncomputable section
open NumberField Finset Real UniqueFactorizationMonoid SingularProduct Filter
open scoped Classical
set_option maxHeartbeats 2400000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F}
    {d e : MainData.Coeff F} {Q : Ideal (𝓞 F)} {J n : ℕ} {X K : ℝ}

open ProductFibers

theorem power_norm (h : Q ≠ ⊥) : 2^omega Q ≤ Ideal.absNorm Q := by
  have h₁ (s : Multiset (Ideal (𝓞 F))) (hs : ∀ p ∈ s, _root_.Prime p) :
      2^s.card ≤ Ideal.absNorm s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons p s ih =>
      have hp := hs p (Multiset.mem_cons_self _ _)
      let P : Euler.Prime F := ⟨p, Ideal.isPrime_of_prime hp,hp.ne_zero⟩
      rw [Multiset.prod_cons, map_mul, Multiset.card_cons, pow_succ']
      exact Nat.mul_le_mul (primeNorm_ge_two F P)
        (ih fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
  have he := h₁ (normalizedFactors Q) (fun p hp => prime_of_normalized_factor p hp)
  rwa [prod_normalizedFactors_eq_self h] at he

theorem original (K : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ d : MainData.Coeff F, (Ideal.absNorm (principal d) : ℝ) ≤ X^K →
      (omega (principal d) : ℝ) + 1 ≤ (log X)^2 := by
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually
    (eventually_ge_atTop (K/log 2 + 1)), tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hx hk hl d hd
  have he : (2:ℝ)^omega (principal d) ≤ (Ideal.absNorm (principal d) : ℝ) := by
    exact_mod_cast power_norm (principal_ne d)
  have h := Real.log_le_log (by positivity) (he.trans hd)
  rw [Real.log_pow, Real.log_rpow hx] at h
  have ht : (omega (principal d) : ℝ) ≤ K/log 2 * log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hl)]

theorem extra (hl : 1 ≤ log X) (ho : (omega Q : ℝ) ≤ 40*n*log (log X)) :
    (2:ℝ)^omega Q ≤ (log X)^(40*(n:ℝ)) := by
  have h₀ := zero_lt_one.trans_le hl
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow h₀]
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith : log 2 ≤ 1)).trans ho

def exponent (J n : ℕ) := 2 * (2 * (J:ℝ) + 40*n)

theorem groups (K : ℝ) (J n : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ d e : MainData.Coeff F, ∀ Q : Ideal (𝓞 F), Q ≠ ⊥ →
      principal e = principal d * Q → (Euler.support F d).card ≤ J →
      (Ideal.absNorm (principal d) : ℝ) ≤ X^K → (omega Q : ℝ) ≤ 40*n*log (log X) →
      ((labels e.b).card : ℝ) * (labels e.c).card ≤ (log X)^exponent J n := by
  filter_upwards [original (F := F) K, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X ht hl d e Q hq he hj hn ho
  have h₀ := zero_lt_one.trans_le hl
  have each (a : 𝓞 F) (ha : Ideal.span {a} ∣ principal e) :
      ((labels a).card : ℝ) ≤ (log X)^(2 * (J:ℝ) + 40*n) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (count hq he ha hj)
    push_cast at hh
    rw [Real.rpow_add h₀, Real.rpow_mul_natCast h₀.le, Real.rpow_two]
    exact hh.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (ht _ hn) J)
      (extra hl ho) (by positivity) (by positivity))
  have hb : Ideal.span {e.b} ∣ principal e := by
    rw [principal, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : Ideal.span {e.c} ∣ principal e := by
    rw [principal, ← Ideal.span_singleton_mul_span_singleton]
    exact dvd_mul_left _ _
  unfold exponent
  rw [two_mul, Real.rpow_add h₀]
  exact mul_le_mul (each _ hb) (each _ hc) (by positivity) (by positivity)

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.groups
