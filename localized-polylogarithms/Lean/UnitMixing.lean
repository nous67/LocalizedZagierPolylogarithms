import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Multiplicative convolution on a finite abelian group, with counting measure.
The character group uses Mathlib's additive notation. Its zero is the trivial mode. -/

noncomputable section
open scoped ComplexConjugate BigOperators
open Finset

namespace UnitMixing

variable {G : Type*} [CommGroup G] [Fintype G]

/-- All complex characters of the multiplicative group. -/
abbrev Mode (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ

def coeff (a : G → ℂ) (χ : Mode G) : ℂ :=
  ∑ x, a x * χ (Additive.ofMul x)

def conv (a b : G → ℂ) (x : G) : ℂ :=
  ∑ y, a y * b (x / y)

def avg (a : G → ℂ) : ℂ := (∑ x, a x) / Fintype.card G

lemma coeff_conv (a b : G → ℂ) (χ : Mode G) :
    coeff (conv a b) χ = coeff a χ * coeff b χ := by
  unfold coeff conv
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft y)]
  refine sum_congr rfl fun x _ => ?_
  change a y * b (y * x / y) * χ (Additive.ofMul y + Additive.ofMul x) = _
  rw [mul_div_cancel_left, AddChar.map_add_eq_mul]
  ac_rfl

lemma orthogonality [DecidableEq G] (x y : G) :
    ∑ χ : Mode G, χ (Additive.ofMul x) * conj (χ (Additive.ofMul y)) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  rw [AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero, Fintype.card_congr (Additive.ofMul (α := G)).symm]

lemma dual_sum (a : G → ℂ) (x : G) :
    ∑ χ : Mode G, χ (Additive.ofMul x) * conj (coeff a χ) =
      (Fintype.card G : ℂ) * conj (a x) := by
  classical
  simp only [coeff, map_sum, map_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y : G, (∑ χ : Mode G, χ (Additive.ofMul x) * conj (χ (Additive.ofMul y))) *
          conj (a y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun χ _ => by ac_rfl
    _ = _ := by simp [orthogonality, ite_mul]

theorem parseval (a : G → ℂ) :
    ∑ χ : Mode G, ‖coeff a χ‖ ^ 2 = (Fintype.card G : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  change ∑ χ : Mode G, (∑ x, a x * χ (Additive.ofMul x)) * conj (coeff a χ) = _
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← mul_sum, dual_sum]
  ac_rfl

lemma mass_conv (a b : G → ℂ) :
    ∑ x, conv a b x = (∑ x, a x) * ∑ x, b x := by
  simpa [coeff] using coeff_conv a b 0

lemma coeff_center (a : G → ℂ) (χ : Mode G) [Decidable (χ = 0)] :
    coeff (fun x => a x - avg a) χ = if χ = 0 then 0 else coeff a χ := by
  have hsum : ∑ x : G, χ (Additive.ofMul x) =
      if χ = 0 then (Fintype.card G : ℂ) else 0 := by
    rw [Equiv.sum_comp Additive.ofMul (fun x => χ x), AddChar.sum_eq_ite]
    simp [Fintype.card_congr (Additive.ofMul (α := G)).symm]
  unfold coeff
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hsum]
  split_ifs with h
  · subst χ
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [avg, hn]
  · simp

/-- The squared distance of the convolution from its constant mean can
be bounded using only the nontrivial multiplicative Fourier modes of a. -/
theorem convolution_variance (a b : G → ℂ) {δ : ℝ}
    (h : ∀ χ : Mode G, χ ≠ 0 → ‖coeff a χ‖ ≤ δ) :
    ∑ x, ‖conv a b x - avg (conv a b)‖ ^ 2 ≤ δ ^ 2 * ∑ x, ‖b x‖ ^ 2 := by
  classical
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm (Fintype.card G : ℝ) (δ ^ 2),
      ← parseval b, ← parseval (fun x => conv a b x - avg (conv a b)), mul_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [coeff_center, coeff_conv]
  split_ifs with ht
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rw [norm_mul, mul_pow]
    have hχ := h χ ht
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hχ)).mpr hχ) (sq_nonneg _)

/-- Version with all masses, character sums, and counting sums explicit. -/
theorem mixing_bound (a b : G → ℂ) {δ : ℝ}
    (h : ∀ χ : Mode G, χ ≠ 0 → ‖∑ x, a x * χ (Additive.ofMul x)‖ ≤ δ) :
    (∑ x : G, ‖(∑ y, a y * b (x / y)) -
        ((∑ y, a y) * ∑ y, b y) / (Fintype.card G : ℂ)‖ ^ 2)
      ≤ δ ^ 2 * ∑ x, ‖b x‖ ^ 2 := by
  simpa only [avg, mass_conv] using convolution_variance a b h

end UnitMixing
#print axioms UnitMixing.mixing_bound
