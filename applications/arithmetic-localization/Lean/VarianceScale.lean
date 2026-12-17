import ColorScale

/-! At most 20 log L primes per candidate and inverse roughness
in the maximum mass of multiples absorb the recoloring correction. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

open Filter

def correction (C : Type) [Fintype C] : ℝ := 20 * log (Fintype.card C)

theorem corr_bound {L : ℝ} (hl : 0 < L) {k : ℕ} (hk : (k:ℝ) ≤ 20*log L) :
    (Fintype.card C : ℝ)^k ≤ L^correction C := by
  have hn : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α:=C)
  have hp := zero_lt_one.trans_le hn
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hl,correction]
  exact (mul_le_mul_of_nonneg_right hk (log_nonneg hn)).trans_eq (by ring)

theorem variance_bound (A B : ℝ) (hb : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, m ≤ 2 →
      (L^A)^2 * (B*L / exp (√L)) * (20*log L) * m ≤ variance L := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (40*B),domination (A*2+3)]
    with L h₁ h₂ h₃ m hm
  have hl := zero_lt_one.trans_le h₁
  have ht := log_nonneg h₁
  have hh : log L ≤ L := (log_le_sub_one_of_pos hl).trans (by linarith)
  calc
    _ ≤ (L^A)^2 * (B*L / exp (√L)) * (20*L) * 2 := by
      refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤
        (L^A)^2 * (B*L / exp (√L)) * (20*log L))).trans ?_
      gcongr
    _ = 40*B * ((L^A)^2 * L^2) / exp (√L) := by ring
    _ ≤ L * ((L^A)^2 * L^2) / exp (√L) := by gcongr
    _ = L^(A*2+3) / exp (√L) := by
      rw [rpow_add hl,rpow_mul hl.le]
      norm_num
      ring
    _ ≤ exp (√L / 4) / exp (√L) := div_le_div_of_nonneg_right h₃ (exp_pos _).le
    _ = variance L := by rw [← exp_sub,variance];congr 1;ring

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.corr_bound
#print axioms ArithmeticLocalization.Assignment.variance_bound
