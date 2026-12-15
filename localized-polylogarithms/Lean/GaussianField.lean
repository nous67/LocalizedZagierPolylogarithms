import Mathlib
import PeriodCriterion

/-! # Field invariants and the period scale for the fourth cyclotomic field -/

noncomputable section
open NumberField
open scoped Classical
namespace ZagierGaussian

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem degree : Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) K (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

theorem card_places : Fintype.card (PeriodCriterion.Place K 2) = 1 := by
  rw [PeriodCriterion.card_places,if_pos even_two,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
  decide

theorem field_discr : NumberField.discr K = -4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ K :=
    inferInstanceAs (IsCyclotomicExtension {4} ℚ K)
  simpa using IsCyclotomicExtension.Rat.absdiscr_prime_pow_succ 2 1 K

theorem scale : PeriodCriterion.scale K 2 = Real.pi ^ 2 / 2 := by
  rw [PeriodCriterion.scale,degree,card_places,field_discr]
  norm_num

theorem norm_nat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n^2 := by
  rw [Ideal.absNorm_span_singleton,← map_natCast (algebraMap ℤ (𝓞 K)) n,
    Algebra.norm_algebraMap_of_basis (Module.finBasis ℤ (𝓞 K)),Fintype.card_fin,RingOfIntegers.rank,degree]
  simp

example : NumberField (CyclotomicField 4 ℚ) := inferInstance
example : PeriodCriterion.scale (CyclotomicField 4 ℚ) 2 = Real.pi ^ 2 / 2 :=
  scale (CyclotomicField 4 ℚ)

end ZagierGaussian
#print axioms ZagierGaussian.degree
#print axioms ZagierGaussian.card_places
#print axioms ZagierGaussian.field_discr
#print axioms ZagierGaussian.scale
#print axioms ZagierGaussian.norm_nat
