import LocalEuler

/-!
# Sieve density over the ring of integers of a number field

We compare each finite product of the factors 1 + N(p)^(-s) to the
Dedekind zeta series at a real s > 1. The simple pole then bounds the
reciprocal sum uniformly over arbitrary sets of primes of norm at most
exp(t²). In particular the sieve density is at least exp(-t) eventually.
-/

noncomputable section
namespace PrimeSieve
open Filter Ideal NumberField Topology IsDedekindDomain SingularProduct
open scoped Classical

variable (F : Type*) [Field F] [NumberField F]

/-- The sum over all ideals is the Dedekind zeta function at a real exponent.
The summand is taken to be zero for the zero ideal. -/
theorem zeta_ideal_sum {s : ℝ} (hs : 1 < s) :
    (↑(∑' J : Ideal (𝓞 F), 1 / (absNorm J : ℝ) ^ s) : ℂ) =
      dedekindZeta F s := by
  have h := ((ideal_series F s hs).hasSum.tsum_fiberwise absNorm).tsum_eq
  rw [← h, Complex.ofReal_tsum, dedekindZeta, LSeries]
  refine tsum_congr fun n => ?_
  let fiber := {J : Ideal (𝓞 F) | absNorm J = n}
  have heq : (fun J : fiber => 1 / (absNorm J.val : ℝ) ^ s) =
        (fun _ : fiber => 1 / (n : ℝ) ^ s) := by
    funext J
    rw [show absNorm J.val = n from J.property]
  change (↑(∑' J : fiber, 1 / (absNorm J.val : ℝ) ^ s) : ℂ) = _
  rw [heq, tsum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, LSeries.term]
  split_ifs with h0
  · subst n
    simp [Real.zero_rpow (by linarith : s ≠ 0)]
  · rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    rfl

/-- Truncate the ideal sum to the squarefree products of primes from S. -/
theorem euler_le_zeta {s : ℝ} (hs : 1 < s) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∏ p ∈ S, (1 + 1 / (primeNorm F p : ℝ)^s)) ≤ (dedekindZeta F s).re := by
  rw [← zeta_ideal_sum F hs, Complex.ofReal_re, Finset.prod_one_add]
  refine le_trans ?_ ((ideal_series F s hs).sum_le_tsum
    (S.powerset.image (LocalEuler.modulus F)) (fun J _ => by positivity))
  rw [Finset.sum_image (LocalEuler.modulus_injective F).injOn]
  refine le_of_eq (Finset.sum_congr rfl fun T _ => ?_)
  rw [Finset.prod_div_distrib, Finset.prod_const_one,
    Real.finset_prod_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _]
  simp only [LocalEuler.modulus, map_prod, Nat.cast_prod, primeNorm]

/-- Polynomial bound at the sieve scale deduced directly from the residue theorem. -/
theorem zeta_bound : ∀ᶠ t : ℕ in atTop,
    (dedekindZeta F (↑(1 + ((t:ℝ)^2)⁻¹ : ℝ))).re ≤ (t:ℝ)^3 := by
  have ht : Tendsto (fun t : ℕ => 1 + ((t:ℝ)^2)⁻¹) atTop (𝓝[>] (1:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ha := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
        (show 2 ≠ 0 by decide)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_add (1:ℝ)
      simpa [Function.comp_def] using ha
    · filter_upwards [eventually_gt_atTop 0] with t h
      change 1 < 1 + ((t:ℝ)^2)⁻¹
      exact lt_add_of_pos_right _ (by positivity)
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT F).comp ht)
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one (dedekindZeta_residue F))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dedekindZeta_residue F + 1)),
    eventually_gt_atTop 0] with t h₁ h₂ ht'
  have hp : (0:ℝ) < t := by exact_mod_cast ht'
  simp only [Function.comp_apply, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, add_sub_cancel_left, Complex.re_ofReal_mul] at h₁
  have hh := h₁.le.trans h₂
  rw [inv_mul_le_iff₀ (by positivity : 0 < (t:ℝ)^2)] at hh
  convert hh using 1


private theorem half_le_log {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ 2 * Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have he : 1 - (1+x)⁻¹ = x/(1+x) := by field_simp; ring
  have h := Real.one_sub_inv_le_log_of_pos hp
  rw [he, div_le_iff₀ hp] at h
  have hl := Real.log_nonneg (show 1 ≤ 1+x by linarith)
  nlinarith

private theorem pointwise {q t : ℝ} (hq : 1 ≤ q) (ht : 0 < t)
    (hw : q ≤ Real.exp (t^2)) :
    1 / q ≤ 2 * Real.exp 1 * Real.log (1+1/q^(1+(t^2)⁻¹)) := by
  have qp : 0 < q := zero_lt_one.trans_le hq
  have hu : q ^ (1+(t^2)⁻¹) ≤ q * Real.exp 1 := by
    rw [Real.rpow_add qp, Real.rpow_one, Real.rpow_def_of_pos qp]
    apply mul_le_mul_of_nonneg_left _ qp.le
    rw [Real.exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < t^2), one_mul]
    exact (Real.log_le_iff_le_exp qp).mpr hw
  have hl : 1 ≤ q ^ (1+(t^2)⁻¹) := Real.one_le_rpow hq (by positivity)
  calc
    1 / q ≤ Real.exp 1 * (1 / q ^ (1+(t^2)⁻¹)) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ qp (zero_lt_one.trans_le hl), one_mul,
        mul_comm (Real.exp 1)]
      exact hu
    _ ≤ _ := by
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (half_le_log (by positivity)
        ((div_le_one (zero_lt_one.trans_le hl)).mpr hl)) (Real.exp_pos 1).le

/-- The finite reciprocal bound, for any real cutoff parameter t > 0. -/
theorem sum_le_log_zeta {t : ℝ} (ht : 0 < t)
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S ⊆ primesUpTo F (Real.exp (t^2))) :
    ∑ p ∈ S, 1 / (primeNorm F p : ℝ) ≤
      2 * Real.exp 1 * Real.log (dedekindZeta F (↑(1+(t^2)⁻¹ : ℝ))).re := by
  let s : ℝ := 1 + (t^2)⁻¹
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  let f := fun p => 1 + 1 / (primeNorm F p : ℝ) ^ s
  have hpos (p : HeightOneSpectrum (𝓞 F)) : 0 < f p := by unfold f; positivity
  calc
    ∑ p ∈ S, 1 / (primeNorm F p : ℝ) ≤ ∑ p ∈ S, 2 * Real.exp 1 * Real.log (f p) := by
      refine Finset.sum_le_sum fun p hp => pointwise ?_ ht ?_
      · exact_mod_cast (show 1 ≤ primeNorm F p from Nat.le_trans (by decide) (primeNorm_ge_two F p))
      · exact (mem_primesUpTo F (Real.exp_pos _) p).mp (hS hp)
    _ = 2 * Real.exp 1 * Real.log (∏ p ∈ S, f p) := by
      rw [Real.log_prod S f (fun p _ => (hpos p).ne'), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log
      (Finset.prod_pos (fun p _ => hpos p)) (euler_le_zeta F hs S)) (by positivity)

/-- An explicit eventual bound for all subfamilies, with absolute constant 6e. -/
theorem log_bound_explicit : ∀ᶠ t : ℕ in atTop, ∀ S ⊆ primesUpTo F (Real.exp ((t:ℝ)^2)),
    ∑ p ∈ S, 1 / (primeNorm F p : ℝ) ≤ 6 * Real.exp 1 * Real.log (t:ℝ) := by
  filter_upwards [zeta_bound F, eventually_gt_atTop 0] with t h ht S hS
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hs : (1:ℝ) < 1 + ((t:ℝ)^2)⁻¹ := lt_add_of_pos_right _ (by positivity)
  have hp := euler_le_zeta F hs ∅
  rw [Finset.prod_empty] at hp
  refine (sum_le_log_zeta F ht' hS).trans ?_
  have hh := Real.log_le_log (zero_lt_one.trans_le hp) h
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le]

theorem log_bound : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ t : ℕ in atTop, ∀ S ⊆ primesUpTo F (Real.exp ((t:ℝ)^2)),
    ∑ p ∈ S, 1 / (primeNorm F p : ℝ) ≤ K * Real.log ((t:ℝ)+1) := by
  refine ⟨6 * Real.exp 1, by positivity, ?_⟩
  filter_upwards [log_bound_explicit F, eventually_gt_atTop 0] with t h ht S hS
  refine (h S hS).trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity))
  · exact_mod_cast ht
  · linarith


private theorem density_factor {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  conv_rhs => rw [← Real.exp_log hp]
  rw [Real.exp_le_exp]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, ← one_div, div_le_iff₀ hp]
  nlinarith

/-- Lower bound in terms of the reciprocal sum, without any cutoff. -/
theorem density (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Real.exp (-2 * (∑ p ∈ S, 1 / (primeNorm F p : ℝ))) ≤
       ∏ p ∈ S, (1 - 1 / (primeNorm F p : ℝ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
  intro p _
  exact density_factor (by positivity) (one_div_le_one_div_of_le (by norm_num)
    (show (2:ℝ) ≤ primeNorm F p by exact_mod_cast primeNorm_ge_two F p))

/-- A uniform lower bound by a power of the logarithm of the norm cutoff. -/
theorem density_log : ∀ᶠ t : ℕ in atTop, ∀ S ⊆ primesUpTo F (Real.exp ((t:ℝ)^2)),
    (t:ℝ) ^ (-12 * Real.exp 1) ≤ ∏ p ∈ S, (1 - 1 / (primeNorm F p : ℝ)) := by
  filter_upwards [log_bound_explicit F, eventually_gt_atTop 0] with t h ht S hS
  refine le_trans ?_ (density F S)
  rw [Real.rpow_def_of_pos (by exact_mod_cast ht : (0:ℝ) < t), Real.exp_le_exp]
  linarith [h S hS]

/-- The normalizing denominator V(S) exceeds L⁻¹ eventually, with L=exp(t).
This applies simultaneously to all moduli in the tile argument. -/
theorem density_exp : ∀ᶠ t : ℕ in atTop, ∀ S ⊆ primesUpTo F (Real.exp ((t:ℝ)^2)),
    Real.exp (-(t:ℝ)) ≤ ∏ p ∈ S, (1 - 1 / (primeNorm F p : ℝ)) := by
  have h := Real.isLittleO_log_id_atTop.def (show 0 < (12 * Real.exp 1)⁻¹ by positivity)
  filter_upwards [density_log F, tendsto_natCast_atTop_atTop.eventually h,
    eventually_gt_atTop 0] with t hV hlog ht S hS
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  refine le_trans ?_ (hV S hS)
  rw [Real.rpow_def_of_pos ht', Real.exp_le_exp]
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos ht'] at hlog
  have hle := (le_abs_self _).trans hlog
  rw [le_inv_mul_iff₀ (show 0 < 12 * Real.exp 1 by positivity)] at hle
  linarith

end PrimeSieve

#print axioms PrimeSieve.zeta_ideal_sum
#print axioms PrimeSieve.euler_le_zeta
#print axioms PrimeSieve.zeta_bound
#print axioms PrimeSieve.sum_le_log_zeta
#print axioms PrimeSieve.log_bound_explicit
#print axioms PrimeSieve.log_bound
#print axioms PrimeSieve.density
#print axioms PrimeSieve.density_log
#print axioms PrimeSieve.density_exp
