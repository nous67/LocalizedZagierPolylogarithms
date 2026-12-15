import Mathlib

/-!
# A uniform error estimate for the truncated tile sieve

The prime weights need only have logarithmically bounded total mass.
The threshold is independent of the set, weights, ideal norm, and cube.
The finite estimates are useful even outside the asymptotic regime.
-/

noncomputable section

open Filter Finset Real

namespace SieveTail

variable {ι : Type*}

/-- Majorize a single degree by the full generating product. -/
theorem generating (S : Finset ι) (u : ι → ℝ) (t : ℕ) {a : ℝ}
    (hu : ∀ p ∈ S, 0 ≤ u p) (ha : 0 ≤ a) :
    a ^ t * (∑ s ∈ S.powersetCard t, ∏ p ∈ s, u p) ≤ exp (a * ∑ p ∈ S, u p) := by
  calc
    _ = ∑ s ∈ S.powersetCard t, ∏ p ∈ s, (a * u p) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
    _ ≤ ∑ s ∈ S.powerset, ∏ p ∈ s, (a * u p) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun s hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
      · exact fun s hs _ => prod_nonneg fun p hp =>
          mul_nonneg ha (hu p (mem_powerset.mp hs hp))
    _ = ∏ p ∈ S, (1 + a * u p) := (prod_one_add S).symm
    _ ≤ ∏ p ∈ S, exp (a * u p) := by
      refine prod_le_prod (fun p hp => add_nonneg zero_le_one (mul_nonneg ha (hu p hp))) ?_
      intro p _
      rw [add_comm]
      exact add_one_le_exp _
    _ = _ := by rw [mul_sum, Real.exp_sum]

/-- A fixed multiple of the logarithmic mass is eventually at most the truncation order. -/
theorem eventually_log_le (K : ℝ) :
    ∀ᶠ t : ℕ in atTop, K * Real.log ((t:ℝ)+1) ≤ (t:ℝ) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht).const_mul K
  have hl := h.eventually_lt_const (show K * (0:ℝ) < 1 by simp)
  filter_upwards [hl, eventually_gt_atTop (0 : ℕ)] with t hkt ht'
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht'
  simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right,
    ← mul_div_assoc, div_lt_iff₀ hp] at hkt
  exact hkt.le

/-- Given total weight at most K log(t+1), the order-t elementary symmetric
function is smaller than every fixed exponential, uniformly in the inputs. -/
theorem negligible (P K : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (S : Finset ι) (u : ι → ℝ),
      (∀ p ∈ S, 0 ≤ u p) → (∑ p ∈ S, u p) ≤ K * Real.log ((t:ℝ)+1) →
      (∑ s ∈ S.powersetCard t, ∏ p ∈ s, u p) ≤ Real.exp (-P * t) := by
  filter_upwards [eventually_log_le (exp (P + 1) * K)] with t ht
  intro S u hu hs
  apply le_of_mul_le_mul_left _ (show 0 < exp (P+1) ^ t by positivity)
  refine (generating S u t hu (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hs (exp_pos (P+1)).le).trans ?_
  rw [← mul_assoc]
  exact ht.trans_eq (by ring)

/-- The number of small primes is bounded by the reciprocal mass times
the norm cutoff. A fixed-order bound on that mass controls the discrepancy. -/
theorem growth (S : Finset ι) (u : ι → ℝ) {t : ℕ} (ht : 1 ≤ (t:ℝ))
    (W : ℝ) (hW : W = Real.exp ((t:ℝ)^2)) (hw : ∀ p ∈ S, 1 ≤ W * u p)
    (hs : (∑ p ∈ S, u p) ≤ (t:ℝ)) :
    (1 + (S.card:ℝ) * W)^t ≤ Real.exp (3 * (t:ℝ)^3) := by
  have wp : 0 < W := hW.symm ▸ exp_pos _
  have hcard : (S.card:ℝ) ≤ W * (t:ℝ) := by
    calc
      _ = ∑ _p ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ p ∈ S, W * u p := sum_le_sum hw
      _ = W * ∑ p ∈ S, u p := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs wp.le
  have h₁ : (t:ℝ)+1 ≤ W := by
    rw [hW]
    exact (show (t:ℝ)+1 ≤ (t:ℝ)^2+1 by nlinarith).trans (add_one_le_exp _)
  have h₂ : 1 ≤ W^2 := one_le_pow₀ (by linarith)
  calc
    _ ≤ (W^3)^t := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ W ^ 2 + W * t * W :=
          add_le_add h₂ (mul_le_mul_of_nonneg_right hcard wp.le)
        _ = W^2 * ((t:ℝ)+1) := by ring
        _ ≤ W^2 * W := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [hW, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- A direct finite comparison of the cubic scale with the exponential
target. The dimension, modulus exponent and requested precision are fixed. -/
theorem discrepancy (d : ℕ) (B P : ℝ) {t : ℕ} (ht : 1 ≤ (t:ℝ))
    (hbig : (d:ℝ) + B + P ≤ (t:ℝ)) {n M R : ℝ}
    (hn : 0 ≤ n) (hnb : n ≤ Real.exp (B * t)) (hm : Real.exp (9 * (t:ℝ)^3) ≤ M)
    (hr : R ≤ Real.exp (3 * (t:ℝ)^3)) :
    (d:ℝ) * n / M * R ≤ Real.exp (-P * t) := by
  have mp : 0 < M := (exp_pos _).trans_le hm
  have hd : (d:ℝ) ≤ exp (d:ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  calc
    _ ≤ (d:ℝ) * n / M * Real.exp (3 * (t:ℝ)^3) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ exp (d:ℝ) * exp (B * t) / exp (9 * (t:ℝ)^3) * exp (3 * (t:ℝ)^3) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact div_le_div₀ (by positivity) (mul_le_mul hd hnb hn (exp_pos _).le) (exp_pos _) hm
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
      have hd' := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ d by positivity)
      have ht' := mul_le_mul_of_nonneg_right hbig (show 0 ≤ (t:ℝ) by positivity)
      have hl : (t:ℝ)^2 ≤ (t:ℝ)^3 := pow_le_pow_right₀ ht (by decide)
      linarith only [hd', ht', hl, sq_nonneg (t:ℝ)]

/-- Full error in the tile sieve. The same threshold applies to every
subset of primes and every allowed residue class and tile. -/
theorem tile_error (d : ℕ) (B K P : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (S : Finset ι) (u : ι → ℝ) (W n M : ℝ),
      W = Real.exp ((t:ℝ)^2) → (∀ p ∈ S, 0 ≤ u p) → (∀ p ∈ S, 1 ≤ W * u p) →
      (∑ p ∈ S, u p) ≤ K * Real.log ((t:ℝ)+1) →
      0 ≤ n → n ≤ Real.exp (B * t) → Real.exp (9 * (t:ℝ)^3) ≤ M →
      (d:ℝ) * n / M * (1 + (S.card:ℝ) * W)^t +
        2 * (∑ s ∈ S.powersetCard t, ∏ p ∈ s, u p) ≤ Real.exp (-P * t) := by
  filter_upwards [eventually_log_le K, negligible (ι := ι) (P+2) K,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((d:ℝ) + B + (P+2)))] with t hlog he ht hbig
  intro S u W n M hw hu hcap hsum hn hb hm
  have hg := growth S u ht W hw hcap (hsum.trans hlog)
  have hd := discrepancy d B (P+2) ht hbig hn hb hm hg
  have h₃ : 3 ≤ Real.exp (2 * (t:ℝ)) :=
    (show 3 ≤ 2 * (t:ℝ) + 1 by linarith).trans (add_one_le_exp _)
  calc
    _ ≤ 3 * exp (-(P+2) * t) := by linarith only [hd, he S u hu hsum]
    _ ≤ exp (2 * (t:ℝ)) * exp (-(P+2) * t) :=
      mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SieveTail

#print axioms SieveTail.generating
#print axioms SieveTail.eventually_log_le
#print axioms SieveTail.negligible
#print axioms SieveTail.growth
#print axioms SieveTail.discrepancy
#print axioms SieveTail.tile_error
