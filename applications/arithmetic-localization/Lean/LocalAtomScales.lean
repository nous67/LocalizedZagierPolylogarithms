import BlockScales

/-! Both the local and global Parseval inputs follow from the same
per-position atom bound and the lower box bound on the coefficient. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

variable {a : 𝓞 F} {b Y T L E Δ K X : ℝ} {r k : ℕ} {x : Draw F}

theorem raise_loss (hl : 1 ≤ L) (he : 0 ≤ E) (hk : k ≤ r) {c : ℝ} (hc : c ≤ L)
    (hΔ : (r:ℝ)*E+1 ≤ Δ) :
    c * gain L E k ≤ L^Δ := by
  have hl' := zero_lt_one.trans_le hl
  have hg : 0 ≤ gain L E k := by unfold gain; positivity
  calc
    _ ≤ L * L^((r:ℝ)*E) := mul_le_mul hc (gain_bound hl he hk) hg hl'.le
    _ = L^((r:ℝ)*E+1) := by rw [Real.rpow_add hl',Real.rpow_one,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl hΔ

omit [NumberField F] in
theorem mono {P Q : ℝ} (h : Trial.Atom x P) (hle : P ≤ Q) :
    Trial.Atom x Q := ⟨h.1,fun i => (h.2 i).trans hle⟩

theorem two_atoms (h : Balanced a Y b T k) (hy : 0 < Y) (ht : 0 < T)
    (hl : 1 ≤ L) (he : 0 ≤ E) (hk : k ≤ r)
    (hc : b^Module.finrank ℚ F ≤ L) (hΔ : (r:ℝ)*E+1 ≤ Δ) (hn : Lifts.norm a ≤ X^K)
    (ha : Trial.Atom x ((L^E/T^Module.finrank ℚ F)^k)) :
    Trial.Atom x (L^Δ * Lifts.norm a / Y^Fintype.card (Axis F)) ∧
    Trial.Atom x (L^Δ * X^K / Y^Fintype.card (Axis F)) := by
  have hl' := zero_lt_one.trans_le hl
  have hg : 0 ≤ gain L E k := by unfold gain; positivity
  have hn' : 0 ≤ Lifts.norm a := Nat.cast_nonneg _
  rw [atom_power] at ha
  rw [← Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank]
  let d := Module.finrank ℚ F
  have hp : Trial.Atom x (L^Δ * Lifts.norm a / Y^d) := by
    apply mono ha
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ gain L E k * (b^d * Lifts.norm a * (T^k)^d) :=
        mul_le_mul_of_nonneg_left (h.volume hy) hg
      _ = b^d * gain L E k * Lifts.norm a * (T^k)^d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (raise_loss hl he hk hc hΔ) hn') (by positivity)
  exact ⟨hp,mono hp (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity))⟩

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.two_atoms
