import AdmittedPeriods

/-! Support and norms of all conductor divisors used in the
common-period argument. Prime powers count only once in the support. -/
noncomputable section
open Filter Finset NumberField Real IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 2200000

namespace ArithmeticLocalization.Frequency
open Euler
variable {F : Type} [Field F] [NumberField F]
    {q : Ideal (𝓞 F)} {e : MainData.Coeff F}

def divisors (q : Ideal (𝓞 F)) (h : q ≠ ⊥) : Finset (Euler.Prime F) :=
  (Ideal.finite_factors (I := q) h).toFinset

theorem mem_divisors (h : q ≠ ⊥) (p : Euler.Prime F) :
    p ∈ divisors q h ↔ p.asIdeal ∣ q := by
  simp [divisors]

theorem power (h : q ≠ ⊥) : (2 : ℝ)^(divisors q h).card ≤ Ideal.absNorm q := by
  have hs (p : Euler.Prime F) : p ∈ divisors q h ↔ q ≤ p.asIdeal :=
    (mem_divisors h p).trans Ideal.dvd_iff_le
  have hn : Ideal.absNorm (modulus F (divisors q h)) ≤ Ideal.absNorm q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h))
      (Ideal.absNorm_dvd_absNorm_of_le (reduction F hs))
  refine le_trans ?_ (Nat.cast_le.mpr hn)
  rw [RoughPrime.norm_product]
  calc
    _ = ∏ _ ∈ divisors q h, (2:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p _ => by
      exact_mod_cast primeNorm_ge_two F p)

theorem norm_of_mem (h : q ≠ ⊥) (p : Euler.Prime F) (hp : p ∈ divisors q h) :
    primeNorm F p ≤ Ideal.absNorm q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_divisors h p).mp hp)))

theorem contain {D : Ideal (𝓞 F)} (hd : D ≠ ⊥) (h : q ≠ ⊥)
    (hq : q ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c}) :
    divisors q h ⊆ divisors D hd ∪ support F e := by
  intro p hp
  have he := dvd_trans ((mem_divisors h p).mp hp) hq
  rw [mul_assoc D, mul_assoc D, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at he
  rcases p.prime.dvd_or_dvd he with h₁|h₂
  · exact mem_union_left _ ((mem_divisors hd p).mpr h₁)
  · exact mem_union_right _ ((mem_exceptional F e.ne p).mpr
      ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h₂)))

theorem bounded_norm {D : Ideal (𝓞 F)} (hd : D ≠ ⊥)
    (hq : q ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c}) :
    (Ideal.absNorm q : ℝ) ≤ (Ideal.absNorm D : ℝ) * Ideal.absNorm (Ideal.span {e.a*e.b*e.c}) := by
  rw [mul_assoc D, mul_assoc D, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at hq
  have hn : D * Ideal.span {e.a*e.b*e.c} ≠ ⊥ :=
    mul_ne_zero hd (mt Ideal.span_singleton_eq_bot.mp e.ne)
  have hv := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hq))
  rw [map_mul] at hv
  exact_mod_cast hv

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.power
#print axioms ArithmeticLocalization.Frequency.contain
#print axioms ArithmeticLocalization.Frequency.bounded_norm
