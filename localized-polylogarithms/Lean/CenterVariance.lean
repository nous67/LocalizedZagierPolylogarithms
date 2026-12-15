import MixingTransfer

/-!
# Additive energy with the exact cost of the constant mode

Multiplicative Parseval separates the mean from the centered unit masses.
Additive Parseval on the full dual then bounds any subset of frequencies,
with no triangle inequality loss in the contribution of the mean.
-/

noncomputable section
open Finset UnitMixing MixingTransfer ResidueEnergy
open scoped Classical

namespace CenterVariance

/-- The trivial mode accounts for the entire difference between the
energies of a function and its centered version. -/
theorem variance {G : Type*} [CommGroup G] [Fintype G] (m : G → ℂ) :
    (∑ x, ‖m x‖ ^ 2) = (∑ x, ‖center m x‖ ^ 2) + ‖∑ x, m x‖ ^ 2 / Fintype.card G := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_add, mul_div_cancel₀ _ hn, ← UnitMixing.parseval, ← UnitMixing.parseval]
  have hs (χ : Mode G) : ‖coeff m χ‖ ^ 2 =
      ‖coeff (center m) χ‖ ^ 2 + if χ = 0 then ‖∑ x, m x‖ ^ 2 else 0 := by
    unfold center
    rw [coeff_center]
    by_cases h : χ = 0
    · subst χ
      simp [coeff]
    · simp [h]
  simp_rw [hs, sum_add_distrib]
  simp

variable {R : Type*} [CommRing R] [Fintype R]

/-- Exact additive energy before restriction to any set of characters. -/
theorem identity (m : Rˣ → ℂ) :
    (∑ ψ : AddChar R ℂ, ‖transform m ψ‖ ^ 2) =
      (Fintype.card R : ℝ) * (∑ x, ‖center m x‖ ^ 2) +
      (Fintype.card R : ℝ) * ‖∑ x, m x‖ ^ 2 / Fintype.card Rˣ := by
  rw [additive_parseval, variance m, mul_add, mul_div_assoc]

theorem total (T : Finset (AddChar R ℂ)) (m : Rˣ → ℂ) {ε : ℝ}
    (hnorm : ‖∑ x, m x‖ ≤ 1)
    (hen : (Fintype.card R : ℝ) * (∑ x, ‖center m x‖ ^ 2) ≤ ε) :
    (∑ ψ ∈ T, ‖transform m ψ‖ ^ 2) ≤ ε + (Fintype.card R : ℝ) / Fintype.card Rˣ := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => sq_nonneg _).trans ?_
  rw [identity]
  refine add_le_add hen (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hnorm)

theorem error (T : Finset (AddChar R ℂ)) (m : Rˣ → ℂ) {ε : ℝ}
    (hen : (Fintype.card R : ℝ) * (∑ x, ‖center m x‖ ^ 2) ≤ ε) :
    (∑ ψ ∈ T, ‖transform m ψ - (∑ x, m x) * unitAverage ψ‖ ^ 2) ≤ ε := by
  have hs (ψ : AddChar R ℂ) :
      transform m ψ - (∑ x, m x) * unitAverage ψ = transform (center m) ψ := by
    rw [split_transform m ψ, add_sub_cancel_right]
    rfl
  simp_rw [hs]
  rw [← additive_parseval] at hen
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => sq_nonneg _).trans hen

/-- Even on the full additive dual the contribution of the unit average
costs at most the reciprocal of the unit density. -/
theorem main (T : Finset (AddChar R ℂ)) (m : Rˣ → ℂ) (hnorm : ‖∑ x, m x‖ ≤ 1) :
    (∑ ψ ∈ T, ‖(∑ x, m x) * unitAverage ψ‖ ^ 2) ≤
      (Fintype.card R : ℝ) / Fintype.card Rˣ := by
  let a : Rˣ → ℂ := fun _ => avg m
  have hn : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha : (∑ x, a x) = ∑ x, m x := by
    simp [a, avg]
    exact mul_div_cancel₀ _ hn
  have hc (x : Rˣ) : center a x = 0 := by
    simp only [center, avg, ha]
    exact sub_self _
  have he (ψ : AddChar R ℂ) : transform a ψ = (∑ x, m x) * unitAverage ψ := by
    rw [split_transform a ψ, ha]
    have hz : transform (center a) ψ = 0 := by simp [transform, hc]
    exact (congrArg (· + (∑ x, m x) * unitAverage ψ) hz).trans (zero_add _)
  have ht := total T a (ε := 0) (by rw [ha]; exact hnorm) (by simp [hc])
  simpa only [he, zero_add] using ht

end CenterVariance
#print axioms CenterVariance.variance
#print axioms CenterVariance.identity
#print axioms CenterVariance.total
#print axioms CenterVariance.error
#print axioms CenterVariance.main
