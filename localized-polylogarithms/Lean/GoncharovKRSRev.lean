import GoncharovPeriodSymbolsKRS

/-!
# The leading factor in the KRS normalization

Reversing the logarithmic degree gives the increasing lower-weight order
used by the recursive period map. Only even degrees contribute.
-/
noncomputable section
open Finset PeriodCriterion GoncharovTensor
namespace GoncharovPeriod.KRS
set_option maxHeartbeats 1300000

def unscaled (n : ℕ) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (n-1), if Even j then
    (Nat.choose (2*n-j-3) (n-1) : ℝ) * 2^(j+1) / ((j+1).factorial : ℝ) *
      PeriodCriterion.zagier (n-j) z * Real.log ‖z‖ ^ j else 0

theorem leading_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < 2 * (Nat.choose (2*n-3) (n-1) : ℝ) := by
  have h : 0 < (Nat.choose (2*n-3) (n-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n-1 ≤ 2*n-3 by omega)
  positivity

theorem factor_eq (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    (Nat.choose (2*n-j-3) (n-1) : ℝ) * 2^(j+1) / ((j+1).factorial : ℝ) =
      2 * (Nat.choose (2*n-3) (n-1) : ℝ) * krsFactor n j := by
  have h : (Nat.choose (2*n-3) (n-1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n-1 ≤ 2*n-3 by omega)).ne'
  rw [krsFactor, pow_succ]
  field_simp

theorem unscaled_eq (n : ℕ) (hn : 2 ≤ n) (z : ℂ) :
    unscaled n z = 2 * (Nat.choose (2*n-3) (n-1) : ℝ) * normalized n z := by
  let g : ℕ → ℝ := fun j => if Even j then
    (Nat.choose (2*n-j-3) (n-1) : ℝ) * 2^(j+1) / ((j+1).factorial : ℝ) *
      zagier (n-j) z * Real.log ‖z‖ ^ j else 0
  have hs : unscaled n z = g 0 + ∑ k ∈ range (n-2), g (n-2-1-k+1) := by
    change (∑ j ∈ range (n-1), g j) = _
    rw [show n-1 = (n-2)+1 by omega, sum_range_succ', add_comm,
      sum_range_reflect (fun j => g (j+1))]
  rw [hs, normalized, mul_add, mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun k hk => ?_)
  · simp [g, mul_comm]
  · have hk' := mem_range.mp hk
    rw [show n-2-1-k+1 = n-(k+2) by omega]
    dsimp only [g]
    by_cases he : Even (n-(k+2))
    · rw [if_pos he, if_pos he, show n-(n-(k+2)) = k+2 by omega, factor_eq n hn]
      ring
    · rw [if_neg he, if_neg he, mul_zero]

theorem c42 : krsFactor 4 2 = 1/15 := by
  norm_num [krsFactor, Nat.choose, Nat.factorial]

theorem c52 : krsFactor 5 2 = 2/21 := by
  norm_num [krsFactor, Nat.choose, Nat.factorial]

end GoncharovPeriod.KRS

#print axioms GoncharovPeriod.KRS.unscaled_eq
#print axioms GoncharovPeriod.KRS.c42
#print axioms GoncharovPeriod.KRS.c52
