import GaussianCounts
import GaussianCover
import GaussianRamified
import GaussianSplit
import GaussianConvolution

/-!
# Factorization of the Gaussian Dedekind zeta series

The coefficient recurrence, including the contribution of the
intersection of the two split-prime divisibility conditions, determines
every coefficient at a positive index. The zero index is ignored in
the definition of the L-series.
-/
noncomputable section
open scoped Classical
open NumberField
namespace ZagierGaussian
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4000

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem count_rec (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    (count K n : ℂ) + (ZMod.χ₄ p : ℂ) *
      (if p^2 ∣ n then (count K (n / p^2) : ℂ) else 0) =
      (1 + (ZMod.χ₄ p : ℂ)) * (count K (n / p) : ℂ) := by
  rcases hp.eq_two_or_odd with rfl | ho
  · obtain ⟨P,hP,he⟩ := ramified K
    have hc := count_single K P n hn (fun I hi =>
      cover_two K P hP he I (hi.trans_ne hn) (by rwa [hi])) (by omega)
    rw [hP,if_pos hd] at hc
    rw [show ZMod.χ₄ ((2:ℕ) : ZMod 4) = 0 by decide,hc]
    simp
  by_cases hr : p % 4 = 1
  · obtain ⟨P,Q,hP,hQ,hne⟩ := split_exists K p hp hr
    have hc := count_double K P Q p n hn hp hd hP hQ hne (fun I hi =>
      cover_split K p hp P Q hP hQ hne I (hi.trans_ne hn) (by rwa [hi]))
    have he := congrArg (Nat.cast : ℕ → ℂ) hc
    rw [ZMod.χ₄_nat_one_mod_four hr,Int.cast_one,one_mul,one_add_one_eq_two]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite (Nat.cast : ℕ → ℂ),
      Nat.cast_zero] using he
  have hr' : p % 4 = 3 := by omega
  have hnone : ∀ P : Ideal (𝓞 K), Ideal.absNorm P ≠ p := by
    intro P hP
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,ha⟩ := norm_root K p hp P hP
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one ha hr'
  have hc := count_single K (Ideal.span {(p:𝓞 K)}) n hn (fun I hi =>
    cover_inert K p hp hnone I (hi.trans_ne hn) (by rwa [hi]))
    (by rw [norm_nat]; exact pow_ne_zero _ hp.ne_zero)
  rw [norm_nat] at hc
  rw [ZMod.χ₄_nat_three_mod_four hr',hc]
  split <;> simp

theorem count_coeff (n : ℕ) (hn : n ≠ 0) : (count K n : ℂ) = coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · rw [hn1,count_one,coeff_one,Nat.cast_one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn1
    have ha : 0 < n := Nat.pos_of_ne_zero hn
    have h₁ := ih (n / p) (Nat.div_lt_self ha hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos).ne'
    have h₂ : (if p^2 ∣ n then (count K (n / p^2) : ℂ) else 0) =
        (if p^2 ∣ n then coeff (n / p^2) else 0) := by
      split
      · rename_i he
        exact ih (n / p^2) (Nat.div_lt_self ha (one_lt_pow₀ hp.one_lt (by decide)))
          (Nat.div_pos (Nat.le_of_dvd ha he) (pow_pos hp.pos _)).ne'
      · rfl
    have hc := count_rec K p n hp hn hd
    rw [h₁,h₂,← coeff_rec p n hp hn hd] at hc
    exact add_right_cancel hc

theorem factorization {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) s := by
  have he : dedekindZeta K s = LSeries coeff s := by
    change LSeries (fun n => (count K n : ℂ)) s = _
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term,hn]
    simp [LSeries.term,hn,count_coeff K n hn]
  exact he.trans (conv_hasSum hs).tsum_eq

end ZagierGaussian
#print axioms ZagierGaussian.count_rec
#print axioms ZagierGaussian.count_coeff
#print axioms ZagierGaussian.factorization
