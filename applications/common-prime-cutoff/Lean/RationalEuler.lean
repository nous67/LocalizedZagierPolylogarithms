import UniformConditional

/-! Identification of the singular factor in Common Prime Cutoff (23)
with the number-field Euler product, including the prime 2. -/
noncomputable section
open NumberField IsDedekindDomain SingularProduct ArithmeticLocalization
open ArithmeticLocalization.Condition WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2000000
namespace CommonPrimeCutoff.Count

theorem dimension : Fintype.card (Axis ℚ) = 1 := by
  change Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) = 1
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Module.finrank_self]

def primeIdeal (p : Nat.Primes) : Euler.Prime ℚ := by
  have hp : Prime (p.val : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast, Int.prime_iff_natAbs_prime,
      Int.natAbs_natCast]
    exact p.property
  exact ⟨Ideal.span {(p.val : 𝓞 ℚ)}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
    mt Ideal.span_singleton_eq_bot.mp hp.ne_zero⟩

theorem norm_eq (p : Nat.Primes) : primeNorm ℚ (primeIdeal p) = p.val := by
  change Ideal.absNorm (Ideal.span {(p.val : 𝓞 ℚ)}) = _
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)) p.val,
    Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis ℚ),
    ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Module.finrank_self,
    pow_one, Int.natAbs_natCast]

theorem surjective : Function.Surjective primeIdeal := by
  letI : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  intro q
  let a := Submodule.IsPrincipal.generator q.asIdeal
  have ha : Ideal.span {a} = q.asIdeal := Submodule.IsPrincipal.span_singleton_generator _
  have hn : a ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (ha.symm ▸ q.ne_bot)
  have hp : Prime a := (Ideal.span_singleton_prime hn).mp (ha.symm ▸ q.isPrime)
  let b := Rat.ringOfIntegersEquiv a
  have hb : b.natAbs.Prime := Int.prime_iff_natAbs_prime.mp
    ((MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mpr hp)
  refine ⟨⟨b.natAbs,hb⟩, HeightOneSpectrum.ext ?_⟩
  change Ideal.span {(b.natAbs : 𝓞 ℚ)} = _
  rcases Int.natAbs_eq b with h|h
  · have he : a = (b.natAbs : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective
      (by rw [map_natCast]; exact h)
    exact he ▸ ha
  · have he : a = -(b.natAbs : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective
      (by rw [map_neg, map_natCast]; exact h)
    rw [he, Ideal.span_singleton_neg] at ha
    exact ha

def primes : Nat.Primes ≃ Euler.Prime ℚ := Equiv.ofBijective primeIdeal
  ⟨fun p q h => Subtype.ext ((norm_eq p).symm.trans
    ((congrArg (primeNorm ℚ) h).trans (norm_eq q))), surjective⟩

theorem divides (p : Nat.Primes) (a : 𝓞 ℚ) :
    a ∈ (primes p).asIdeal ↔ (p.val : ℤ) ∣ Rat.ringOfIntegersEquiv a := by
  change a ∈ Ideal.span {(p.val : 𝓞 ℚ)} ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨Rat.ringOfIntegersEquiv x, by rw [hx,map_mul,map_natCast]⟩
  · rintro ⟨b,hb⟩
    refine ⟨Rat.ringOfIntegersEquiv.symm b, Rat.ringOfIntegersEquiv.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hb]

def series (m : ℤ) : ℝ :=
  ∏' p : Nat.Primes, if (p.val : ℤ) ∣ m then
    1 + 1 / ((p.val : ℝ) - 1) else 1 - 1 / ((p.val : ℝ) - 1)^2

def abc (d : MainData.Coeff ℚ) := Rat.ringOfIntegersEquiv (d.a * d.b * d.c)

theorem rational_series {Z : Type*} (p : Data ℚ Z) : singular p = series (abc p.d) := by
  unfold singular Euler.value series
  rw [← primes.tprod_eq]
  refine tprod_congr fun r => ?_
  have hn : primeNorm ℚ (primes r) = r.val := norm_eq r
  simp only [correction, Euler.support, LocalEuler.mem_exceptional, divides, hn, abc, one_div]
  split_ifs <;> ring

end CommonPrimeCutoff.Count
#print axioms CommonPrimeCutoff.Count.dimension
#print axioms CommonPrimeCutoff.Count.rational_series
