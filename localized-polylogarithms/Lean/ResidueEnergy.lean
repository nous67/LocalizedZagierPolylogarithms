import Mathlib
import UnitMixing

/-!
# From multiplicative mixing to restricted additive energy

The additive transform of a function on units is taken by summing over the
units directly. This equals the transform of its extension by zero. All
Fourier sums use counting measure. Only the unit average is normalized.
-/

noncomputable section
open Finset UnitMixing
open scoped Classical ComplexConjugate

namespace ResidueEnergy

variable {R : Type*} [CommRing R] [Fintype R]

def transform (f : Rˣ → ℂ) (ψ : AddChar R ℂ) : ℂ :=
  ∑ u : Rˣ, f u * ψ (u : R)

def unitAverage (ψ : AddChar R ℂ) : ℂ :=
  (∑ u : Rˣ, ψ (u : R)) / Fintype.card Rˣ

/-- Parseval on the full additive dual for data supported on the units. -/
theorem additive_parseval (f : Rˣ → ℂ) :
    ∑ ψ : AddChar R ℂ, ‖transform f ψ‖ ^ 2 =
      (Fintype.card R : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, transform, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have h (y : Rˣ) :
      (∑ ψ : AddChar R ℂ, f x * ψ (x : R) * (conj (f y) * conj (ψ (y : R)))) =
        f x * conj (f y) * (if x = y then (Fintype.card R : ℂ) else 0) := by
    simp_rw [mul_mul_mul_comm (f x) _ (conj (f y)), ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    simp only [show ((x : R) = (y : R)) ↔ x = y from ⟨Units.ext, congrArg Units.val⟩]
  simp_rw [h]
  simp [mul_comm]

/-- The constant component is the total mass times the unit average. -/
lemma split_transform (f : Rˣ → ℂ) (ψ : AddChar R ℂ) :
    transform f ψ =
      transform (fun u => f u - avg f) ψ + (∑ u, f u) * unitAverage ψ := by
  simp only [transform, unitAverage, avg, sub_mul, sum_sub_distrib, ← mul_sum]
  ring

lemma norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- Restrict the additive frequencies to any subset and separate the
contribution of the unit average from that of the centered data. -/
theorem restricted_energy (S : Finset (AddChar R ℂ)) (f : Rˣ → ℂ) :
    (∑ ψ ∈ S, ‖transform f ψ‖ ^ 2) ≤
      2 * (Fintype.card R : ℝ) * (∑ u, ‖f u - avg f‖ ^ 2) +
      2 * ‖∑ u, f u‖ ^ 2 * ∑ ψ ∈ S, ‖unitAverage ψ‖ ^ 2 := by
  let g : Rˣ → ℂ := fun u => f u - avg f
  have h : (∑ ψ ∈ S, ‖transform g ψ‖ ^ 2) ≤
      (Fintype.card R : ℝ) * ∑ u, ‖g u‖ ^ 2 := by
    rw [← additive_parseval]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ ψ ∈ S, (2 * ‖transform g ψ‖ ^ 2 +
          2 * ‖∑ u, f u‖ ^ 2 * ‖unitAverage ψ‖ ^ 2) := by
      refine sum_le_sum fun ψ _ => ?_
      rw [split_transform f ψ]
      exact (norm_add_sq _ _).trans_eq (by rw [norm_mul, mul_pow, ← mul_assoc])
    _ = 2 * (∑ ψ ∈ S, ‖transform g ψ‖ ^ 2) +
        2 * ‖∑ u, f u‖ ^ 2 * ∑ ψ ∈ S, ‖unitAverage ψ‖ ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
      rw [mul_assoc 2 (Fintype.card R : ℝ)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) _

/-- Multiplicative cancellation controls the nonconstant part of
the additive energy, for every subset of additive frequencies. -/
theorem convolution_energy (S : Finset (AddChar R ℂ)) (a b : Rˣ → ℂ) {δ : ℝ}
    (h : ∀ χ : Mode Rˣ, χ ≠ 0 → ‖coeff a χ‖ ≤ δ) :
    (∑ ψ ∈ S, ‖∑ u : Rˣ, conv a b u * ψ (u : R)‖ ^ 2) ≤
      2 * (Fintype.card R : ℝ) * δ ^ 2 * (∑ u, ‖b u‖ ^ 2) +
      2 * ‖(∑ u, a u) * ∑ u, b u‖ ^ 2 * ∑ ψ ∈ S, ‖unitAverage ψ‖ ^ 2 := by
  refine (restricted_energy S (conv a b)).trans ?_
  rw [mass_conv, mul_assoc (2 * (Fintype.card R : ℝ))]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (convolution_variance a b h)
    (by positivity : 0 ≤ 2 * (Fintype.card R : ℝ))) _

end ResidueEnergy

#print axioms ResidueEnergy.convolution_energy
