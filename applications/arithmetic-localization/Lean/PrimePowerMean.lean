import CriticalResidues

/-! The averaging and root-count steps of §4 for residual exponent
at least two. The shift law and the implication from triviality to
a critical residue are kept separate from the estimate. -/
noncomputable section
open NumberField Polynomial IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 2200000
namespace ArithmeticLocalization.PrimePower

variable {H : Type*} [AddGroup H] [Fintype H]

theorem average {R : Type*} [AddGroup R] [Fintype R]
    (V : R → ℂ) (φ : R → AddChar H ℂ) (u : H → R)
    (shift : ∀ x h, V (x + u h) = V x * φ x h) :
    ∑ x, V x = ∑ x ∈ univ.filter (fun x => φ x = 1 ∧ V x ≠ 0), V x := by
  have hh : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hh
  calc
    _ = ∑ h : H, ∑ x, V (x + u h) := by
      have he (h) : ∑ x, V (x + u h) = ∑ x, V x := Equiv.sum_comp (Equiv.addRight (u h)) V
      simp only [he, sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm, sum_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [shift, ← mul_sum]
      by_cases hv : V x = 0
      · simp [hv]
      by_cases he : φ x = 1
      · simp [he, hv, mul_comm]
      simp [he, AddChar.sum_eq_zero_of_ne_one he]

theorem precision {m D : ℕ} (hm : 0 < m) (hd : 0 < D) :
    m ⌈/⌉ (2*D) = (m-1)/(2*D) + 1 ∧ (m-1)/(2*D) + 1 ≤ m ∧
      D * ((m-1)/(2*D)) + (m+1)/2 ≤ m := by
  have h := Nat.mul_div_le (m-1) (2*D)
  rw [mul_assoc] at h
  refine ⟨?_,?_,by omega⟩
  · rw [Nat.ceilDiv_eq_add_pred_div, show m + 2*D - 1 = m - 1 + 2*D by omega,
      Nat.add_div_right _ (by omega)]
  · have := Nat.div_le_self (m-1) (2*D)
    omega

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem mean {r m D : ℕ} (hm : 0 < m) (hr : m ≤ r) (hd : 0 < D)
    (P : (𝓞 F)[X]) (hp : P.natDegree ≤ D)
    (hn : P.eval 0 ∉ v.asIdeal^((m+1)/2))
    [Fintype (𝓞 F ⧸ (v.asIdeal^r))]
    (V : (𝓞 F ⧸ (v.asIdeal^r)) → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1)
    (φ : (𝓞 F ⧸ (v.asIdeal^r)) → AddChar H ℂ) (u : H → (𝓞 F ⧸ (v.asIdeal^r)))
    (shift : ∀ x h, V (x + u h) = V x * φ x h)
    (critical : ∀ x, φ x = 1 → V x ≠ 0 →
      ∃ y : 𝓞 F, Ideal.Quotient.mk _ y = x ∧ P.eval y ∈ v.asIdeal^m) :
    ‖∑ x, V x‖ / (Ideal.absNorm v.asIdeal : ℝ)^r ≤
      D / (Ideal.absNorm v.asIdeal : ℝ)^(m ⌈/⌉ (2*D)) := by
  let s := univ.filter (fun x => φ x = 1 ∧ V x ≠ 0)
  obtain ⟨he,hk,hm'⟩ := precision hm hd
  have hcount := fraction v P hp hm' hn (hk.trans hr) s (by
    intro x hx
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
    exact critical x h₁ h₂)
  have hsum : ‖∑ x, V x‖ ≤ (s.card : ℝ) := by
    rw [average V φ u shift]
    exact (norm_sum_le s V).trans ((sum_le_card_nsmul s (fun x => ‖V x‖)
      1 (fun x _ => hV x)).trans_eq (by simp))
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans (by exact_mod_cast hcount)

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.mean
