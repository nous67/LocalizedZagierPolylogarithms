import SingularProduct

/-!
# The local condition at residue fields of order two

Any product representing a positive power of two up to a unit contains
at least one factor divisible by each prime of absolute norm two.
This works for indexed factorizations with arbitrary exponents.
-/

open NumberField IsDedekindDomain SingularProduct
namespace GoncharovTwo

theorem two_mem (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hv : primeNorm F v = 2) : (2:𝓞 F) ∈ v.asIdeal := by
  change Ideal.absNorm v.asIdeal = 2 at hv
  have h := Ideal.absNorm_mem v.asIdeal
  rwa [hv,Nat.cast_ofNat] at h

theorem cover (F : Type) [Field F] [NumberField F] {J : Type*} {S : Finset J}
    (θ : J → 𝓞 F) (n : J → ℕ) {m : ℕ} (hm : 0 < m)
    (h : Associated ((2:𝓞 F)^m) (∏ p ∈ S, θ p ^ n p)) :
    ∀ v : HeightOneSpectrum (𝓞 F), primeNorm F v = 2 → ∃ p ∈ S, θ p ^ 2 ∈ v.asIdeal := by
  intro v hv
  have hx : (∏ p ∈ S, θ p ^ n p) ∈ v.asIdeal :=
    v.asIdeal.mem_of_dvd h.dvd (v.asIdeal.pow_mem_of_mem (two_mem F v hv) m hm)
  obtain ⟨p,hp,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hx
  exact ⟨p,hp,v.asIdeal.pow_mem_of_mem (v.isPrime.mem_of_pow_mem (n p) he) 2 (by decide)⟩

end GoncharovTwo
#print axioms GoncharovTwo.two_mem
#print axioms GoncharovTwo.cover
