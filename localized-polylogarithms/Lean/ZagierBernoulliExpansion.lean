import ZagierBernoulli

/-! The Bernoulli correction in the indexing convention of modified symbols. -/

noncomputable section
open Finset PeriodCriterion

namespace ZagierBernoulli

/-- The index j corresponds to weight j+1. Only projected values of a common
sequence of complex polylogarithm values are assumed. -/
theorem point_expansion (n : ℕ) (x : ℝ) (P : ℕ → ℝ) (Q : ℝ)
    (L : ℕ → ℂ)
    (hq : Q = component (n+2) (transform b x L (n+2)))
    (hp : ∀ j, j ≤ n+1 → P j =
        component (j+1) (transform e x L (j+1))) :
    Q = P (n+1) + ∑ k ∈ range (n+1), (c (k+1) : ℝ) *
      (x^(k+1) * P (n-k)) := by
  rw [hq, projected, Finset.sum_range_succ', hp (n+1) le_rfl]
  simp only [Nat.sub_zero, c_zero, Rat.cast_one, pow_zero, one_mul]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [show n + 2 - (k+1) = n-k+1 by omega, hp (n-k) (by omega)]

#print axioms point_expansion
end ZagierBernoulli
