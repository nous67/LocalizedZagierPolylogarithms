import ConductorPrimes

/-! The family selected by the common period lies in the range of
Proposition 7.2. The constants match the paper's B₀ and C₂. -/
noncomputable section
open Filter Finset NumberField Real IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 2200000

namespace ArithmeticLocalization.Frequency
open Euler
variable {F : Type} [Field F] [NumberField F]
    {q : Ideal (𝓞 F)} {e : MainData.Coeff F}

def rangeBound (J n : ℕ) (B : ℝ) := (J:ℝ) + 40*n + B / log 2 + 2

def InRange (X K C : ℝ) (q : Ideal (𝓞 F)) : Prop :=
  ∃ h : q ≠ ⊥, (Ideal.absNorm q : ℝ) ≤ X^(4*K + 10) ∧
    (divisors q h ⊆ primesUpTo F X) ∧
    ((divisors q h).card : ℝ) ≤ C * log (log X)

theorem log_power (B : ℝ) : ∀ᶠ X : ℝ in atTop, (log X)^B ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop 0] with X hh hx
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hx] at hh
  exact (le_abs_self _).trans hh

theorem conductor_range {K : ℝ} (hk : 0 ≤ K) (J n : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ d e, Allowed F J n X d e →
      support F e ⊆ primesUpTo F X →
      (Ideal.absNorm (Ideal.span {e.a*e.b*e.c}) : ℝ) ≤ X^(3*K) →
      ∀ q, family e ((log X)^B) q → InRange X K (rangeBound J n B) q := by
  filter_upwards [log_power B, eventually_ge_atTop 1, tendsto_log_atTop.eventually
    (eventually_gt_atTop 0), (tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop 1)] with X hL hx hl hll d e ha hs hn q h
  change 1 ≤ log (log X) at hll
  have hx₀ : 0 < X := by linarith
  obtain ⟨hq,D,hD,hd,hdiv⟩ := h
  have hh := contain (e := e) hD hq hdiv
  refine ⟨hq, ?_, ?_, ?_⟩
  · refine (bounded_norm (e := e) hD hdiv).trans ?_
    calc
      _ ≤ X * X^(3*K) :=
        mul_le_mul (hd.trans hL) hn (Nat.cast_nonneg _) hx₀.le
      _ = X^(1 + 3*K) := by rw [Real.rpow_add hx₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · intro p hp
    rcases mem_union.mp (hh hp) with hp'|hp'
    · exact (mem_primesUpTo F hx₀ p).mpr
        ((Nat.cast_le.mpr (norm_of_mem hD p hp')).trans (hd.trans hL))
    exact hs hp'
  · have hc : ((divisors D hD).card : ℝ) ≤ (B / log 2) * log (log X) := by
      have ht := Real.log_le_log (by positivity : (0:ℝ) < 2^(divisors D hD).card)
        ((power hD).trans hd)
      rw [Real.log_pow, Real.log_rpow hl] at ht
      rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
      exact ht
    have ha' : ((support F e).card : ℝ) ≤ 40 * n * log (log X) + J := by
      have he := card_sdiff_add_card_eq_card ha.incl
      rw [← he, Nat.cast_add]
      exact add_le_add ha.extra (Nat.cast_le.mpr ha.size)
    have hb := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
    rw [Nat.cast_add] at hb
    unfold rangeBound
    nlinarith [mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg (α := ℝ) J)]

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.conductor_range
