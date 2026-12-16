import CenterBlocks
import PeriodBound

/-! A single period for an arbitrary finite family of the main project's
candidate denominators. Finiteness here has no quantitative cost. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open Euler SingularProduct LocalEuler Real Filter
variable {d e : MainData.Coeff F} {L : ℝ}

def family (e : MainData.Coeff F) (L : ℝ) (f : Ideal (𝓞 F)) : Prop :=
  f ≠ ⊥ ∧ ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ L ∧
    f ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c}

def Avoids (x : Draw F) (S : Finset (Prime F)) := ∀ i, ∀ p ∈ S, x.m i ∉ p.asIdeal

def period (V : Finset (Ideal (𝓞 F))) : Ideal (𝓞 F) := ∏ q ∈ V, q

omit [NumberField F] in
theorem period_ne (hv : ∀ q ∈ V, q ≠ ⊥) : period V ≠ ⊥ := prod_ne_zero_iff.mpr hv

theorem period_le (q : Ideal (𝓞 F)) (h : q ∈ V) : period V ≤ q :=
  Ideal.dvd_iff_le.mp (dvd_prod_of_mem (fun r => r) h)

theorem inherited (hv : CenterFamily.Candidates L V e.a e.b e.c) :
    ∀ q ∈ V, ∀ f, q ≤ f → family e L f := by
  intro q hq f hf
  obtain ⟨hn,D,hD,hL,hdiv⟩ := hv q hq
  exact ⟨fun h => hn (le_bot_iff.mp (h ▸ hf)), D,hD,hL,
    dvd_trans (Ideal.dvd_iff_le.mpr hf) hdiv⟩

theorem primes (hv : CenterFamily.Candidates L V e.a e.b e.c) (hL : 0 < L)
    (p : Prime F) (hp : period V ≤ p.asIdeal) :
    p ∈ primesUpTo F L ∪ support F e := by
  obtain ⟨q,hq,hp⟩ := ((p.prime.dvd_finset_prod_iff (fun r => r)).mp (Ideal.dvd_iff_le.mpr hp))
  obtain ⟨_,D,hD,hN,hdiv⟩ := hv q hq
  have hw : p.asIdeal ∣ D * Ideal.span {e.a * e.b * e.c} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← mul_assoc, ← mul_assoc]
    exact dvd_trans hp hdiv
  rcases p.prime.dvd_or_dvd hw with h|h
  · have hpos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD)
    have hh : primeNorm F p ≤ Ideal.absNorm D := Nat.le_of_dvd hpos
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))
    exact mem_union_left _ ((mem_primesUpTo F hL p).mpr ((Nat.cast_le.mpr hh).trans hN))
  · exact mem_union_right _ ((mem_exceptional F e.ne p).mpr
      ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h)))

theorem free {x : Draw F} (hv : CenterFamily.Candidates L V e.a e.b e.c) (hL : 0 < L)
    (hx : Avoids x (primesUpTo F L ∪ support F e)) : x.free (period V) := by
  have hI := period_ne (fun q hq => (hv q hq).1)
  intro i
  apply ScreenPrune.quotient_unit
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨ham,him⟩ := sup_le_iff.mp hle
  let p : Prime F := ⟨m,hm.isPrime,fun h0 => hI (le_bot_iff.mp (h0 ▸ him))⟩
  exact hx i p (primes hv hL p him) ((Ideal.span_singleton_le_iff_mem _).mp ham)

def cost (J : ℕ) (X : ℝ) := √(exp (2 * J + 1) * log X)

theorem replacement (J n : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ d e, Allowed F J n X d e →
      let L := (log X)^B
      ∀ V, CenterFamily.Candidates L V e.a e.b e.c →
      ∀ M E : ℝ, 0 ≤ E → E ≤ M → ∀ x y z,
      (∀ u ∈ ({x,y,z} : Finset (Draw F)), Avoids u (primesUpTo F L ∪ support F e) ∧
        Moments (family e L) u M E) →
      ‖raw V e x y z - (∑ q ∈ V, idealTerm F q e.a e.b e.c) *
        (x.mass * y.mass * z.mass)‖ ≤ 7 * (cost J X * M)^2 * (cost J X * E) := by
  filter_upwards [Euler.period F J n B,
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 0)]
    with X hK hX d e ha
  dsimp only
  intro V hv M E hE hM x y z hu
  have hv' : ∀ q ∈ V, q ≠ ⊥ := fun q hq => (hv q hq).1
  have hi := period_ne hv'
  letI : Finite (𝓞 F ⧸ period V) := Ideal.finiteQuotientOfFreeOfNeBot (period V) hi
  letI : Fintype (𝓞 F ⧸ period V) := Fintype.ofFinite _
  let S : Finset (Prime F) := (Ideal.finite_factors (I := period V) hi).toFinset
  have hs (p : Prime F) : p ∈ S ↔ period V ≤ p.asIdeal := by
    simp [S, Ideal.dvd_iff_le]
  have hL := rpow_pos_of_pos hX B
  have hk : Units.ratio (𝓞 F ⧸ period V) ≤ (cost J X)^2 := by
    rw [cost, Real.sq_sqrt (by positivity)]
    exact hK d e ha _ hi S hs (fun p hp => primes hv hL p ((hs p).mp hp))
  have hx := hu x (by simp)
  have hy := hu y (by simp)
  have hz := hu z (by simp)
  exact finite period_le hv' (inherited hv) hk (sqrt_nonneg _) hE hM e
    (free hv hL hx.1) (free hv hL hy.1) (free hv hL hz.1) hx.2 hy.2 hz.2

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.replacement
