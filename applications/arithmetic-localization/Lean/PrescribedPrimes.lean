import ConductorRange
import ProductFibers

/-! Passing from a per-position Ω bound to both the moving singular
series estimate and the range of the primitive conductors. -/
noncomputable section
open Filter Finset NumberField Real IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 2200000

namespace ArithmeticLocalization.Frequency
open Euler
variable {F : Type} [Field F] [NumberField F]
    {q : Ideal (𝓞 F)} {e : MainData.Coeff F}

open UniqueFactorizationMonoid

theorem card_le_omega (h : q ≠ ⊥) : (divisors q h).card ≤ ProductFibers.omega q := by
  refine le_trans ?_ (Multiset.toFinset_card_le (normalizedFactors q))
  apply card_le_card_of_injOn (fun p : Euler.Prime F => p.asIdeal)
  · intro p hp
    exact Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff h).mpr
      ⟨p.prime, (mem_divisors h p).mp hp⟩)
  · exact fun _ _ _ _ hh => HeightOneSpectrum.ext hh

theorem support_iff (d : MainData.Coeff F) (p : Euler.Prime F) :
    p ∈ support F d ↔ p.asIdeal ∣ Ideal.span {d.a*d.b*d.c} := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, support, mem_exceptional]

variable {ι : Type*} {W : Finset ι} {Q : ι → Ideal (𝓞 F)}
    {d : MainData.Coeff F} {X : ℝ} {J n : ℕ}

theorem prescribed_support (hn : ∀ i, Q i ≠ ⊥)
    (hp : Ideal.span {e.a*e.b*e.c} = Ideal.span {d.a*d.b*d.c} * ∏ i ∈ W, Q i) :
    support F e = support F d ∪ W.biUnion (fun i => divisors (Q i) (hn i)) := by
  ext p
  rw [mem_union, mem_biUnion, support_iff, support_iff, hp,
    p.prime.dvd_mul, p.prime.dvd_finset_prod_iff]
  simp only [mem_divisors]

/-- The selected ideals need not be pairwise coprime, and can have
prime power divisors. The condition on the product is an ideal equality,
so signs and units in the frozen triple are immaterial. -/
theorem prescribed (hx : 0 < X) (hl : 0 ≤ log (log X))
    (hj : (support F d).card ≤ J) (hs : support F d ⊆ primesUpTo F X)
    (hw : W.card ≤ 2*n) (hn : ∀ i, Q i ≠ ⊥)
    (hp : Ideal.span {e.a*e.b*e.c} = Ideal.span {d.a*d.b*d.c} * ∏ i ∈ W, Q i)
    (ho : ∀ i ∈ W, (ProductFibers.omega (Q i) : ℝ) ≤ 20 * log (log X))
    (hr : ∀ i ∈ W, ∀ p ∈ divisors (Q i) (hn i),
      rough X < primeNorm F p ∧ (primeNorm F p : ℝ) ≤ X) :
    Allowed F J n X d e ∧ support F e ⊆ primesUpTo F X := by
  have he := prescribed_support hn hp
  have he' : support F e \ support F d ⊆ W.biUnion (fun i => divisors (Q i) (hn i)) := by
    intro p h
    rw [he, mem_sdiff, mem_union] at h
    exact h.1.resolve_left h.2
  refine ⟨⟨hj, by rw [he]; exact subset_union_left, ?_, ?_⟩, ?_⟩
  · intro p h
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp (he' h)
    exact (hr i hi p hi').1
  · have hh := (Nat.cast_le (α := ℝ)).mpr ((card_le_card he').trans card_biUnion_le)
    rw [Nat.cast_sum] at hh
    refine hh.trans ((sum_le_card_nsmul W _ (20 * log (log X)) (fun i hi =>
      (Nat.cast_le.mpr (card_le_omega (hn i))).trans (ho i hi))).trans ?_)
    rw [nsmul_eq_mul]
    have hw' : (W.card : ℝ) ≤ 2*n := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ 20 * log (log X))).trans
      (by apply le_of_eq; ring)
  · intro p h
    rw [he, mem_union] at h
    rcases h with h|h
    · exact hs h
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp h
    exact (mem_primesUpTo F hx p).mpr (hr i hi p hi').2

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.card_le_omega
#print axioms ArithmeticLocalization.Frequency.prescribed
