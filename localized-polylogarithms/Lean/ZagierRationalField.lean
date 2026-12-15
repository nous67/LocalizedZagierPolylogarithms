import PeriodCriterion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The rational field and its even zeta values

The arithmetic coefficient of each positive integer in the Dedekind
series of the rational field is one. This gives the equality on the
whole half-plane of convergence and the even special values.
-/
noncomputable section
open NumberField Module
open scoped Classical
namespace ZagierRationalField
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800

theorem discr : NumberField.discr ℚ = 1 := Rat.numberField_discr

theorem degree : finrank ℚ ℚ = 1 := by simp

theorem card_places (m : ℕ) :
    Fintype.card (PeriodCriterion.Place ℚ m) = if Even m then 0 else 1 := by
  rw [PeriodCriterion.card_places,
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one degree,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one degree, add_zero]

theorem scale_even (m : ℕ) (he : Even m) : PeriodCriterion.scale ℚ m = Real.pi ^ m := by
  simp [PeriodCriterion.scale, card_places, he]

theorem scale_odd (m : ℕ) (ho : ¬Even m) : PeriodCriterion.scale ℚ m = 1 := by
  simp [PeriodCriterion.scale, card_places, ho]

theorem norm_span (n : ℤ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n.natAbs := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 ℚ)) n,
    Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis ℚ),
    ← finrank_eq_card_basis (RingOfIntegers.basis ℚ), RingOfIntegers.rank, degree, pow_one]

theorem ideal_eq (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {(Ideal.absNorm I : 𝓞 ℚ)} := by
  letI : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  let z := Submodule.IsPrincipal.generator I
  have hz : Ideal.span {z} = I := Ideal.span_singleton_generator I
  obtain ⟨n,hn⟩ := Rat.ringOfIntegersEquiv.symm.surjective z
  have he : (n : 𝓞 ℚ) = z := by simpa using hn
  rw [← hz, ← he, norm_span]
  rcases Int.natAbs_eq n with h|h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp [Ideal.span_singleton_neg]

theorem ideal_count (n : ℕ) : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩, ?_⟩
  · simpa using norm_span (n:ℤ)
  · intro I
    apply Subtype.ext
    exact (ideal_eq I.val).trans (by rw [I.property])

theorem dedekind_eq {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [ideal_count, Nat.cast_one, Pi.one_def]

theorem dedekind_nat (m : ℕ) (hm : 2 ≤ m) :
    NumberField.dedekindZeta ℚ m = riemannZeta m := by
  apply dedekind_eq
  rw [Complex.natCast_re]
  exact_mod_cast (show 1 < m by omega)

theorem even_complex_value (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta ℚ m =
      (((q:ℝ) * Real.pi ^ m : ℝ) : ℂ) := by
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  subst m
  let q : ℚ := (-1) ^ (k+1) * 2 ^ (2*k-1) * bernoulli (2*k) / (2*k).factorial
  have hq : riemannZeta (↑(2*k : ℕ)) = (((q:ℝ) * Real.pi ^ (2*k) : ℝ) : ℂ) := by
    rw [Nat.cast_mul,Nat.cast_two, riemannZeta_two_mul_nat (show k ≠ 0 by omega)]
    unfold q
    push_cast
    ring
  refine ⟨q,?_,(dedekind_nat _ hm).trans hq⟩
  intro h
  have hne := riemannZeta_ne_zero_of_one_lt_re
    (show 1 < (↑(2*k : ℕ) : ℂ).re by rw [Complex.natCast_re]; exact_mod_cast hm)
  apply hne
  rw [hq,h]
  simp

theorem even_value (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ∃ q : ℚ, q ≠ 0 ∧ (NumberField.dedekindZeta ℚ m).re = (q:ℝ) * Real.pi ^ m := by
  obtain ⟨q,hq,hz⟩ := even_complex_value m hm he
  exact ⟨q,hq,by rw [hz,Complex.ofReal_re]⟩

end ZagierRationalField
#print axioms ZagierRationalField.discr
#print axioms ZagierRationalField.degree
#print axioms ZagierRationalField.card_places
#print axioms ZagierRationalField.scale_even
#print axioms ZagierRationalField.scale_odd
#print axioms ZagierRationalField.ideal_count
#print axioms ZagierRationalField.dedekind_eq
#print axioms ZagierRationalField.dedekind_nat
#print axioms ZagierRationalField.even_complex_value
#print axioms ZagierRationalField.even_value

