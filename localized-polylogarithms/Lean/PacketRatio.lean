import Mathlib

/-!
# Normalization of the local packet energy

The covering count costs L and the degree of the multiplier contributes
the denominator A. When the total height is H^(s+k), the lower bound
for A cancels the s prescribed factors and the unscaled energy cancels
the k free factors. The remaining volume term retains the square of
the gcd norm in its denominator.
-/
noncomputable section
open Real Filter
namespace PacketRatio

private theorem volume {d s k : ℕ} {H Y D J x C U : ℝ} (hH : 0 < H)
    (hy : Y = H^(s+k)) (hD : 0 < D) (hJ : 0 < J) :
    C * (U*H^s/Y)^d * (x/D)^2 / J =
      C*U^d * (x*(x/(D*J))/(D*(H^k)^d)) := by
  rw [hy,pow_add,div_pow,mul_pow,mul_pow]
  field_simp

private theorem cancel {d s k : ℕ} {H Y c N E : ℝ}
    (hH : 0 < H) (hy : Y = H^(s+k)) (hc : 0 < c) :
    Y^d * (N / (c*H^s)^d * (E / H^(d*k))) = N * E / c^d := by
  rw [hy,pow_add,mul_pow,mul_pow,Nat.mul_comm d k,pow_mul]
  field_simp

/-- Finite bound prior to absorbing the fixed factors and the bin count. -/
theorem finite (d s k : ℕ) {C U c : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) (hc : 0 < c)
    {H Y D J x A L E P Z : ℝ} (hH : 0 < H) (hy : Y = H^(s+k))
    (hD : 0 < D) (hJ : 0 < J) (ha : (c*H^s)^d ≤ A) (hl : 0 ≤ L) (hz : 0 ≤ Z)
    (he : E ≤ Z / H^(d*k))
    (hp : P ≤ (D*(L*(1 + C*(U*H^s/Y)^d*(x/D)^2/J)))/A * E) :
    Y^d * P ≤ (L * Z * ((1+C*U^d) / c^d)) * D * (1 + x*(x/(D*J))/(D*(H^k)^d)) := by
  let M := x*(x/(D*J))/(D*(H^k)^d)
  have hm : 0 ≤ M := by
    unfold M
    rw [← mul_div_assoc,← sq]
    positivity
  have hy' : 0 < Y := hy.symm ▸ pow_pos hH _
  have ha' : 0 < A := lt_of_lt_of_le (by positivity : 0 < (c*H^s)^d) ha
  rw [volume hH hy hD hJ] at hp
  let N := D * (L * (1 + C*U^d*M))
  have hn : 0 ≤ N := by unfold N; positivity
  have hp' : P ≤ N / (c*H^s)^d * (Z / H^(d*k)) :=
    hp.trans ((mul_le_mul_of_nonneg_left he (div_nonneg hn ha'.le)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hn (by positivity) ha) (by positivity)))
  have h₁ : 1 + C*U^d*M ≤ (1+C*U^d)*(1+M) := by
    linarith only [hm,show 0 ≤ C*U^d by positivity]
  calc
    _ ≤ Y^d * (N / (c*H^s)^d * (Z / H^(d*k))) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = N * Z / c^d := cancel hH hy hc
    _ ≤ D * (L * ((1+C*U^d)*(1+M))) * Z / c^d := by
      unfold N
      gcongr
    _ = _ := by change _ = _ * (1+M); ring

theorem uniform (d : ℕ) (Δ C U c : ℝ) (hC : 0 ≤ C) (hU : 0 ≤ U) (hc : 0 < c) :
    ∃ Δ' : ℝ, 0 ≤ Δ' ∧ ∀ᶠ t : ℕ in atTop, ∀ (s k : ℕ) {H Y D J x A L E P : ℝ},
      0 < H → Y = H^(s+k) → 0 < D → 0 < J → (c*H^s)^d ≤ A → 0 ≤ L → L ≤ exp t →
      E ≤ exp (Δ*t) / H^(d*k) →
      P ≤ (D*(L*(1+C*(U*H^s/Y)^d*(x/D)^2/J)))/A * E →
      Y^d * P ≤ exp (Δ'*t) * D * (1 + x*(x/(D*J))/(D*(H^k)^d)) := by
  refine ⟨max 0 (Δ+2),le_max_left _ _,?_⟩
  let B := (1+C*U^d) / c^d
  have hB : 0 ≤ B := by unfold B; positivity
  have late : ∀ᶠ t : ℕ in atTop, B ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [late] with t ht s k H Y D J x A L E P hH hy hD hJ ha hl hL he hp
  have ht' : B ≤ exp t := ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hcoef : L * exp (Δ*t) * B ≤ exp (max 0 (Δ+2)*t) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hL (exp_pos _).le) ht' hB
      (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    exact (show (t:ℝ) + Δ*t + t = (Δ+2)*t by ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hm : 0 ≤ x*(x/(D*J))/(D*(H^k)^d) := by
    rw [← mul_div_assoc,← sq]
    positivity
  exact (finite d s k hC hU hc hH hy hD hJ ha hl (exp_pos _).le he hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hD.le)
      (add_nonneg zero_le_one hm))

end PacketRatio
#print axioms PacketRatio.finite
#print axioms PacketRatio.uniform
