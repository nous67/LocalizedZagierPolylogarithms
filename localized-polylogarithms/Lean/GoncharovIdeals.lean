import Mathlib

/-!
# Principal powers of prime ideals

Raising to the class number principalizes each nonzero prime ideal.
Factoring the principal ideal of a nonzero integer then expresses that
power of the integer as a product of the chosen generators up to a unit.
-/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace GoncharovIdeals
set_option maxHeartbeats 2500000

variable (F : Type) [Field F] [NumberField F]
abbrev Pr := HeightOneSpectrum (𝓞 F)

theorem principal (p : Pr F) : Submodule.IsPrincipal (p.asIdeal ^ classNumber F) := by
  let P : (Ideal (𝓞 F))⁰ := ⟨p.asIdeal,mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩
  have h : ClassGroup.mk0 (P ^ classNumber F) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  exact (ClassGroup.mk0_eq_one_iff (P ^ classNumber F).property).mp h

def θ (p : Pr F) : 𝓞 F := by
  letI := principal F p
  exact Submodule.IsPrincipal.generator (p.asIdeal ^ classNumber F)

theorem span_θ (p : Pr F) : Ideal.span {θ F p} = p.asIdeal ^ classNumber F := by
  letI := principal F p
  exact Ideal.span_singleton_generator _

theorem θ_ne_zero (p : Pr F) : θ F p ≠ 0 := by
  intro h
  have he := span_θ F p
  rw [h,Ideal.span_singleton_eq_bot.mpr rfl] at he
  exact pow_ne_zero _ p.ne_bot he.symm

theorem coprime {p q : Pr F} (h : p ≠ q) : IsCoprime (θ F p) (θ F q) := by
  rw [← Ideal.isCoprime_span_singleton_iff,span_θ,span_θ]
  have hpq : p.asIdeal ≠ q.asIdeal := fun he => h (HeightOneSpectrum.ext he)
  letI := p.isMaximal
  letI := q.isMaximal
  exact (Ideal.isCoprime_of_isMaximal hpq).pow

def ord (x : 𝓞 F) (p : Pr F) : ℕ :=
  (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x})).factors

theorem ord_ne_zero (x : 𝓞 F) (hx : x ≠ 0) (p : Pr F) :
    ord F x p ≠ 0 ↔ p.asIdeal ∣ Ideal.span {x} :=
  Associates.count_ne_zero_iff_dvd (fun he => hx (Ideal.span_singleton_eq_bot.mp he)) p.irreducible

theorem factor_support (x : 𝓞 F) (hx : x ≠ 0) :
    ∃ S : Finset (Pr F), (∀ p, p ∈ S ↔ ord F x p ≠ 0) ∧
      Associated (x ^ classNumber F) (∏ p ∈ S, θ F p ^ ord F x p) := by
  let I : Ideal (𝓞 F) := Ideal.span {x}
  have hI : I ≠ 0 := fun he => hx (Ideal.span_singleton_eq_bot.mp he)
  let S := (Ideal.finite_factors hI).toFinset
  have hS (p : Pr F) : p ∈ S ↔ ord F x p ≠ 0 := by
    rw [ord_ne_zero F x hx p]
    exact Set.Finite.mem_toFinset _
  have hfac : ∏ p ∈ S, p.asIdeal ^ ord F x p = I := by
    refine (finprod_eq_prod_of_mulSupport_subset (fun p : Pr F => p.maxPowDividing I)
      (s := S) ?_).symm.trans (Ideal.finprod_heightOneSpectrum_factorization hI)
    intro p hp
    apply (hS p).mpr
    intro hz
    apply hp
    change p.asIdeal ^ ord F x p = 1
    rw [hz,pow_zero]
  refine ⟨S,hS,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow,← Ideal.prod_span_singleton]
  change I ^ classNumber F = _
  rw [← hfac,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Ideal.span_singleton_pow,span_θ,pow_right_comm]

theorem factor (x : 𝓞 F) (hx : x ≠ 0) :
    ∃ S : Finset (Pr F), Associated (x ^ classNumber F) (∏ p ∈ S, θ F p ^ ord F x p) := by
  obtain ⟨S,_,h⟩ := factor_support F x hx
  exact ⟨S,h⟩

end GoncharovIdeals
#print axioms GoncharovIdeals.principal
#print axioms GoncharovIdeals.span_θ
#print axioms GoncharovIdeals.θ_ne_zero
#print axioms GoncharovIdeals.coprime
#print axioms GoncharovIdeals.ord_ne_zero
#print axioms GoncharovIdeals.factor_support
#print axioms GoncharovIdeals.factor
