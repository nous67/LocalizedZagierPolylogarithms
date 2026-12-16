import EulerCutoff

/-! A common error bound for all triples, prescribed values and finite
sets of admitted conductors at the same cutoff. The set of extra primes
can grow as in §8.3. -/
noncomputable section
open Filter Finset NumberField IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 1400000

namespace ArithmeticLocalization.Euler
variable (F : Type) [Field F] [NumberField F]

open Real

def rough (X : ℝ) := exp (√(log X))

theorem sqrt_grows : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (sqrt_le_sqrt hx))

theorem rough_grows : Tendsto rough atTop atTop :=
  tendsto_exp_atTop.comp (sqrt_grows.comp tendsto_log_atTop)

theorem log_budget (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, 2 * (40 * n * log (log X)) ≤ √(rough X) := by
  filter_upwards [(sqrt_grows.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (3840 * (n : ℝ))), tendsto_log_atTop.eventually
    (eventually_gt_atTop 0)] with X hX hL
  change 3840 * (n : ℝ) ≤ √(log X) at hX
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hL) (show 0 ≤ 80 * (n : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hX hL.le
  have h₃ := Real.pow_div_factorial_le_exp (√(log X) / 2) (by positivity) 3
  norm_num [Nat.factorial] at h₃
  have h₄ : √(log X) ^ 3 = √(log X) * log X := by
    rw [pow_succ, Real.sq_sqrt hL.le, mul_comm]
  have he : √(rough X) = exp (√(log X) / 2) := by
    rw [rough, show exp (√(log X)) = exp (√(log X) / 2) ^ 2 by
      rw [sq, ← exp_add, add_halves], Real.sqrt_sq (exp_pos _).le]
  rw [he]
  linarith

structure Allowed (J n : ℕ) (X : ℝ) (d e : MainData.Coeff F) : Prop where
  size : (support F d).card ≤ J
  incl : support F d ⊆ support F e
  large : ∀ p ∈ support F e \ support F d, rough X < primeNorm F p
  extra : ((support F e \ support F d).card : ℝ) ≤ 40 * n * log (log X)

def ceiling (J : ℕ) : ℝ := exp (base F + (2 * J + 1))

theorem small {S : Finset (Prime F)} {J : ℕ} (hs : S.card ≤ J) :
    load F S ≤ 2 * J := by
  have h (p : Prime F) (_ : p ∈ S) : 2 / √(primeNorm F p) ≤ 2 := by
    apply div_le_self (by norm_num)
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ primeNorm F p from le_trans (by decide) (primeNorm_ge_two F p))
  have b := sum_le_card_nsmul S _ _ h
  rw [nsmul_eq_mul, mul_comm] at b
  exact b.trans (by gcongr)

theorem budget {X : ℝ} {n J : ℕ} {d e : MainData.Coeff F}
    (h : Allowed F J n X d e) (hz : 2 * (40 * n * log (log X)) ≤ √(rough X)) :
    exp (base F + load F (support F e)) ≤ ceiling F J := by
  have hw : 0 < √(rough X) := sqrt_pos.mpr (exp_pos _)
  have hu : load F (support F e \ support F d) ≤ 1 := by
    refine (sum_le_card_nsmul _ _ (2 / √(rough X))
      (fun p hp => div_le_div_of_nonneg_left (by norm_num) hw
        (sqrt_le_sqrt (h.large p hp).le))).trans ?_
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hw]
    linarith [h.extra]
  apply Real.exp_le_exp.mpr
  have heq : load F (support F e \ support F d) + load F (support F d) =
      load F (support F e) := sum_sdiff h.incl
  linarith [small F h.size]

theorem bounded (J : ℕ) (d : MainData.Coeff F) (hd : (support F d).card ≤ J) :
    0 < value F (primesUpTo F 2) ∧ value F (primesUpTo F 2) ≤ value F (support F d) ∧
      value F (support F d) ≤ ceiling F J := by
  obtain ⟨hp, hl⟩ := lower F _ (covered F d)
  refine ⟨hp, hl, (upper F _ (covered F d)).trans (Real.exp_le_exp.mpr ?_)⟩
  linarith [small F hd]

theorem uniform (J n : ℕ) (B : ℝ → ℝ) (hB : Tendsto B atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ d e, Allowed F J n X d e → ∀ u : Finset (Ideal (𝓞 F)),
      (∀ I ≠ (⊥ : Ideal (𝓞 F)), (Ideal.absNorm I : ℝ) ≤ B X → I ∈ u) →
      ‖(∑ I ∈ u, idealTerm F I e.a e.b e.c) - MainData.series d‖ < ε := by
  have hc := ((sqrt_grows.comp hB).const_div_atTop (ceiling F J)).add
    ((sqrt_grows.comp rough_grows).const_div_atTop (ceiling F J + ceiling F J))
  rw [zero_add] at hc
  filter_upwards [log_budget n, hB.eventually (eventually_gt_atTop 0),
    hc.eventually (gt_mem_nhds hε)] with X hX hb herr d e h u hu
  have hs (p : Prime F) (hp : (primeNorm F p : ℝ) ≤ rough X) :
      p ∈ support F d ↔ p ∈ support F e := by
    refine ⟨@h.incl p, fun he => ?_⟩
    by_contra hne
    exact hp.not_gt (h.large p (mem_sdiff.mpr ⟨he,hne⟩))
  have hd : exp (base F + load F (support F d)) ≤ ceiling F J := by
    apply Real.exp_le_exp.mpr
    linarith [small F h.size]
  have he := budget F h hX
  refine (prescribed F d e u hb hu (W := rough X) (exp_pos _) hs).trans_lt ?_
  apply lt_of_le_of_lt _ herr
  dsimp only [Function.comp_apply]
  gcongr

end ArithmeticLocalization.Euler
#print axioms ArithmeticLocalization.Euler.uniform
#print axioms ArithmeticLocalization.Euler.bounded
