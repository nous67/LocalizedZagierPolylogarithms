import Mathlib

/-! # Prime divisors of absolute ideal norms in a number field -/
namespace ZagierGaussian
open NumberField Ideal
variable (K : Type) [Field K] [NumberField K]

theorem norm_prime (P : Ideal (𝓞 K)) (hp : (Ideal.absNorm P).Prime) : Prime P :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))

theorem norm_div (p : ℕ) (P : Ideal (𝓞 K)) (hp : Ideal.absNorm P = p) :
    P ∣ Ideal.span {(p : 𝓞 K)} := by
  rw [← hp]
  exact Ideal.dvd_iff_le.mpr P.span_singleton_absNorm_le

/-- A rational prime dividing the norm of a prime ideal is its residue characteristic. -/
theorem prime_div_norm (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : Prime P)
    (h : p ∣ Ideal.absNorm P) : P ∣ Ideal.span {(p : 𝓞 K)} := by
  letI : P.IsPrime := Ideal.isPrime_of_prime hP
  letI : NeZero P := ⟨hP.ne_zero⟩
  have hq := Nat.absNorm_under_prime P
  rw [Ideal.absNorm_eq_pow_inertiaDeg P (Nat.prime_iff_prime_int.mp hq),
    Int.natAbs_natCast] at h
  have he : p = Ideal.absNorm (Ideal.under ℤ P) :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  rw [he,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  exact Int.absNorm_under_mem P

theorem prime_above (p : ℕ) (hp : p.Prime) (I : Ideal (𝓞 K))
    (hi : Ideal.absNorm I ≠ 0) (h : p ∣ Ideal.absNorm I) :
    ∃ P : Ideal (𝓞 K), Prime P ∧ P ∣ Ideal.span {(p : 𝓞 K)} ∧ P ∣ I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hi (map_zero _)).elim
  | h₂ I hI =>
    rw [Ideal.isUnit_iff.mp hI,Ideal.absNorm_top] at h
    exact (hp.not_dvd_one h).elim
  | h₃ J P _ hP ih =>
    rw [map_mul] at hi h
    rcases hp.dvd_mul.mp h with hP'|hJ
    · exact ⟨P,hP,prime_div_norm K p hp P hP hP',dvd_mul_right _ _⟩
    obtain ⟨Q,hQ,hq,hq'⟩ := ih (right_ne_zero_of_mul hi) hJ
    exact ⟨Q,hQ,hq,hq'.trans (dvd_mul_left _ _)⟩

end ZagierGaussian
#print axioms ZagierGaussian.norm_prime
#print axioms ZagierGaussian.norm_div
#print axioms ZagierGaussian.prime_div_norm
#print axioms ZagierGaussian.prime_above
