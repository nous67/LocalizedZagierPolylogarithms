import RoughPrime

/-!
# Truncation at moduli whose primes are all small

Every rough element gives a unit at a retained modulus. The finite
conductor sum can include any other small-prime moduli once it contains
all the nonzero ideals up to a fixed norm threshold.
-/
noncomputable section
open NumberField Finset SingularProduct LocalEuler
open scoped Classical
namespace ArcCutoff

variable (F : Type) [Field F] [NumberField F]

def small (W : ℝ) (q : Ideal (𝓞 F)) : Prop :=
  ¬ ∃ p : RoughPrime.Pr F, q ≤ p.asIdeal ∧ W < (Ideal.absNorm p.asIdeal : ℝ)

variable {W X : ℝ} {q : Ideal (𝓞 F)} {z : 𝓞 F}

theorem of_norm (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ W) : small F W q := by
  rintro ⟨p,hp,hlt⟩
  have hpos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  exact not_lt_of_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hpos
    (Ideal.absNorm_dvd_absNorm_of_le hp))).trans hn) hlt

theorem coprime (hq : q ≠ ⊥) (hs : small F W q) (hz : RoughPrime.rough F W z) :
    IsCoprime (Ideal.span {z}) q := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨hzm,hqm⟩ := sup_le_iff.mp hle
  let p : RoughPrime.Pr F := ⟨m,hm.isPrime,fun e => hq (le_bot_iff.mp (e ▸ hqm))⟩
  have hn : (primeNorm F p : ℝ) ≤ W := le_of_not_gt fun e => hs ⟨p,hqm,e⟩
  have hw : 0 < W := lt_of_lt_of_le
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (primeNorm_ge_two F p))) hn
  exact hz p ((mem_primesUpTo F hw p).mpr hn) ((Ideal.span_singleton_le_iff_mem _).mp hzm)

theorem unit (hq : q ≠ ⊥) (hs : small F W q) (hz : RoughPrime.rough F W z) :
    IsUnit (Ideal.Quotient.mk q z) :=
  ScreenPrune.quotient_unit z q (coprime F hq hs hz)

theorem tail (a b c : 𝓞 F) (h : a * b * c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h₂ : ∀ p, primeNorm F p = 2 → a * b * c ∈ p.asIdeal)
    (V : Finset (Ideal (𝓞 F))) (hX : 0 < X) (hxw : X ≤ W)
    (hinc : ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X → q ∈ V)
    (hv : ∀ q ∈ V, q ≠ ⊥) :
    ‖((∏' p, (1 + correction (primeNorm F) (exceptional F h) p) : ℝ) : ℂ) -
      ∑ q ∈ V with small F W q, idealTerm F q a b c‖ ≤
      (∑' I, ‖idealTerm F I a b c‖ * Real.sqrt (Ideal.absNorm I)) / Real.sqrt X := by
  let U := V.filter (small F W)
  have hn : ⊥ ∉ U := fun hu => hv _ (mem_filter.mp hu).1 rfl
  have hc (I : Ideal (𝓞 F)) (hi : I ∉ insert ⊥ U) : X ≤ (Ideal.absNorm I : ℝ) := by
    by_contra! ht
    have hi' : I ≠ ⊥ := fun he => hi (mem_insert.mpr (Or.inl he))
    exact hi (mem_insert_of_mem (mem_filter.mpr
      ⟨hinc I hi' ht.le, of_norm F hi' (ht.le.trans hxw)⟩))
  have he := ideal_error F h hab hac hbc h₂ (insert ⊥ U) hX hc
  have hz : idealTerm F ⊥ a b c = 0 := by simp [idealTerm]
  rw [sum_insert hn, hz, zero_add] at he
  exact he

end ArcCutoff
#print axioms ArcCutoff.of_norm
#print axioms ArcCutoff.coprime
#print axioms ArcCutoff.unit
#print axioms ArcCutoff.tail
