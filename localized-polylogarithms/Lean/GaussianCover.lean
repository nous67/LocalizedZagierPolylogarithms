import GaussianDivisor
import GaussianField

/-! # The possible prime divisors of Gaussian ideals above a rational prime -/
open NumberField Ideal
namespace ZagierGaussian
variable (K : Type) [Field K] [NumberField K]

private theorem factor_eq {A B : Ideal (𝓞 K)} (h : A ∣ B) (hn : absNorm A = absNorm B)
    (ha : absNorm A ≠ 0) : A = B := by
  obtain ⟨C,rfl⟩ := h
  rw [map_mul] at hn
  have hc : absNorm C = 1 := mul_left_cancel₀ ha (hn.symm.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff,← Ideal.one_eq_top] at hc
  rw [hc,mul_one]

theorem cover_two (P : Ideal (𝓞 K)) (hP : absNorm P = 2)
    (he : Ideal.span {((2:ℕ):𝓞 K)} = P^2) (I : Ideal (𝓞 K))
    (hi : absNorm I ≠ 0) (hd : 2 ∣ absNorm I) : P ∣ I := by
  obtain ⟨R,hR,h2,hI⟩ := prime_above K 2 Nat.prime_two I hi hd
  rw [he] at h2
  have hp := norm_prime K P (hP.symm ▸ Nat.prime_two)
  exact (hR.associated_of_dvd hp (hR.dvd_of_dvd_pow h2)).symm.dvd.trans hI

variable [IsCyclotomicExtension {4} ℚ K]

theorem split_factorization (p : ℕ) (hp : p.Prime) (P Q : Ideal (𝓞 K))
    (hP : absNorm P = p) (hQ : absNorm Q = p) (hne : P ≠ Q) :
    Ideal.span {(p : 𝓞 K)} = P * Q := by
  have hpP := norm_prime K P (hP.symm ▸ hp)
  have hpQ := norm_prime K Q (hQ.symm ▸ hp)
  have hnd : ¬ Q ∣ P :=
    fun h => hne (associated_iff_eq.mp (hpQ.associated_of_dvd hpP h)).symm
  have hd : P * Q ∣ Ideal.span {(p : 𝓞 K)} := by
    obtain ⟨C,hC⟩ := norm_div K p P hP
    have h := norm_div K p Q hQ
    rw [hC] at h ⊢
    exact mul_dvd_mul_left P ((hpQ.dvd_or_dvd h).resolve_left hnd)
  exact (factor_eq K hd (by rw [norm_nat,map_mul,hP,hQ,sq])
    (by rw [map_mul,hP,hQ]; exact mul_ne_zero hp.ne_zero hp.ne_zero)).symm

theorem cover_split (p : ℕ) (hp : p.Prime) (P Q : Ideal (𝓞 K))
    (hP : absNorm P = p) (hQ : absNorm Q = p) (hne : P ≠ Q)
    (I : Ideal (𝓞 K)) (hi : absNorm I ≠ 0) (hd : p ∣ absNorm I) :
    P ∣ I ∨ Q ∣ I := by
  obtain ⟨R,hR,hr,hI⟩ := prime_above K p hp I hi hd
  rw [split_factorization K p hp P Q hP hQ hne] at hr
  rcases hR.dvd_or_dvd hr with h|h
  · exact Or.inl ((hR.associated_of_dvd (norm_prime K P (hP.symm ▸ hp)) h).symm.dvd.trans hI)
  · exact Or.inr ((hR.associated_of_dvd (norm_prime K Q (hQ.symm ▸ hp)) h).symm.dvd.trans hI)

theorem cover_inert (p : ℕ) (hp : p.Prime)
    (h : ∀ P : Ideal (𝓞 K), absNorm P ≠ p)
    (I : Ideal (𝓞 K)) (hi : absNorm I ≠ 0) (hd : p ∣ absNorm I) :
    Ideal.span {(p : 𝓞 K)} ∣ I := by
  obtain ⟨R,hR,hr,hI⟩ := prime_above K p hp I hi hd
  have hn := map_dvd absNorm hr
  rw [norm_nat] at hn
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hn
  interval_cases k
  · rw [pow_zero,absNorm_eq_one_iff] at he
    exact (hR.not_unit (Ideal.isUnit_iff.mpr he)).elim
  · rw [pow_one] at he
    exact (h R he).elim
  · have heq := factor_eq K hr (he.trans (norm_nat K p).symm)
      (by rw [he]; exact pow_ne_zero _ hp.ne_zero)
    exact heq ▸ hI

end ZagierGaussian
#print axioms ZagierGaussian.cover_two
#print axioms ZagierGaussian.split_factorization
#print axioms ZagierGaussian.cover_split
#print axioms ZagierGaussian.cover_inert
