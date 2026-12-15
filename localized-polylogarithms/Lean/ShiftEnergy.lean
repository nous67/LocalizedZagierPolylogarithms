import PrimitiveBlock
import ResidueEnergy

/-!
# Cancellation by shifts of the unit indicator

No subgroup condition on the shift set is needed. The only requirement
on the selected additive frequencies is zero sum on the shifts.
-/

namespace ShiftEnergy

noncomputable section
open Finset UnitMixing ResidueEnergy WeightFive.PrimitiveBlock
open scoped Classical ComplexConjugate

variable {R : Type*} [CommRing R] [Fintype R]

def unitWeight (x : R) : ℂ := if IsUnit x then 1 else 0

/-- The transform of the unit indicator is the unnormalized unit sum. -/
lemma unit_transform (ψ : AddChar R ℂ) :
    fourier unitWeight ψ = ∑ u : Rˣ, ψ (u : R) := by
  simp only [WeightFive.PrimitiveBlock.fourier, unitWeight, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun u _ => (u : R)) (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ he => Units.ext he) ?_ (fun _ _ => rfl)
  intro x hx
  have hu : IsUnit x := (mem_filter.mp hx).2
  exact ⟨hu.unit, mem_univ _, hu.unit_spec⟩

/-- Squared variation of the indicator counts the elements changing status. -/
lemma changed_count (a : R) :
    (∑ x : R, ‖unitWeight x - unitWeight (x + a)‖ ^ 2) =
      ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x <;> by_cases ha : IsUnit (x + a) <;> simp [unitWeight, hx, ha]

/-- Translation multiplies each Fourier coefficient by a unit phase. -/
lemma shift_difference (f : R → ℂ) (a : R) (ψ : AddChar R ℂ) :
    ‖fourier (fun x => f x - f (x + a)) ψ‖ ^ 2 =
      ‖ψ a - 1‖ ^ 2 * ‖fourier f ψ‖ ^ 2 := by
  have ht : (∑ x, f (x + a) * ψ x) * ψ a = fourier f ψ := by
    rw [sum_mul]
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
    exact Equiv.sum_comp (Equiv.addRight a) (fun x => f x * ψ x)
  have hd : fourier (fun x => f x - f (x + a)) ψ * ψ a =
      (ψ a - 1) * fourier f ψ := by
    simp only [WeightFive.PrimitiveBlock.fourier, sub_mul, sum_sub_distrib, one_mul] at ht ⊢
    rw [ht, mul_comm]
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2) hd
  simpa only [norm_mul, ψ.norm_apply, mul_one, mul_pow] using he

lemma phase_energy (J : Finset R) (ψ : AddChar R ℂ) (hψ : ∑ a ∈ J, ψ a = 0) :
    (∑ a ∈ J, ‖ψ a - 1‖ ^ 2) = 2 * (J.card : ℝ) := by
  have he (a : R) : ‖ψ a - 1‖ ^ 2 = 2 - 2 * (ψ a).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, map_one,
      mul_one, Complex.normSq_eq_norm_sq, ψ.norm_apply]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← Complex.re_sum, hψ]
  simp [mul_comm]

/-- One shift, summed over all additive characters, by Parseval. -/
theorem shift_parseval (a : R) :
    (∑ ψ : AddChar R ℂ, ‖ψ a - 1‖ ^ 2 * ‖fourier unitWeight ψ‖ ^ 2) =
      (Fintype.card R : ℝ) *
      ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) := by
  simp_rw [← shift_difference, ← changed_count]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  exact WeightFive.PrimitiveBlock.parseval _ _

/-- Average over the prescribed shifts, retaining the exact factor of two. -/
theorem unnormalized_energy (J : Finset R) (T : Finset (AddChar R ℂ)) {M : ℝ}
    (hJ : J.Nonempty) (hT : ∀ ψ ∈ T, ∑ a ∈ J, ψ a = 0)
    (hM : ∀ a ∈ J, ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) ≤ M) :
    2 * (∑ ψ ∈ T, ‖fourier unitWeight ψ‖ ^ 2) ≤ (Fintype.card R : ℝ) * M := by
  have hp : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hJ
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = ∑ ψ ∈ T, ∑ a ∈ J, ‖ψ a - 1‖ ^ 2 * ‖fourier unitWeight ψ‖ ^ 2 := by
      rw [← mul_assoc, mul_comm (J.card : ℝ), mul_sum]
      refine sum_congr rfl fun ψ hψ => ?_
      rw [← sum_mul, phase_energy J ψ (hT ψ hψ)]
    _ ≤ ∑ _a ∈ J, (Fintype.card R : ℝ) * M := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun ψ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [shift_parseval]
      exact mul_le_mul_of_nonneg_left (hM a ha) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Energy bound for the normalized unit averages. -/
theorem doubled_unit_average_energy (J : Finset R) (T : Finset (AddChar R ℂ)) {M : ℝ}
    (hJ : J.Nonempty) (hT : ∀ ψ ∈ T, ∑ a ∈ J, ψ a = 0)
    (hM : ∀ a ∈ J, ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) ≤ M) :
    2 * (∑ ψ ∈ T, ‖unitAverage ψ‖ ^ 2) ≤
      (Fintype.card R : ℝ) * M / (Fintype.card Rˣ : ℝ) ^ 2 := by
  simp only [unitAverage, ← unit_transform, norm_div, Complex.norm_natCast, div_pow,
    ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (unnormalized_energy J T hJ hT hM) (sq_nonneg _)

theorem unit_average_energy (J : Finset R) (T : Finset (AddChar R ℂ)) {M : ℝ}
    (hJ : J.Nonempty) (hT : ∀ ψ ∈ T, ∑ a ∈ J, ψ a = 0)
    (hM : ∀ a ∈ J, ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) ≤ M) :
    (∑ ψ ∈ T, ‖unitAverage ψ‖ ^ 2) ≤
      (Fintype.card R : ℝ) * M / (Fintype.card Rˣ : ℝ) ^ 2 := by
  refine le_trans ?_ (doubled_unit_average_energy J T hJ hT hM)
  rw [two_mul]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- The shift estimate replaces the constant term in multiplicative mixing. -/
theorem convolution_energy (J : Finset R) (T : Finset (AddChar R ℂ)) {M : ℝ}
    (hJ : J.Nonempty) (hT : ∀ ψ ∈ T, ∑ a ∈ J, ψ a = 0)
    (hM : ∀ a ∈ J, ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) ≤ M)
    (a b : Rˣ → ℂ) {δ : ℝ} (h : ∀ χ : Mode Rˣ, χ ≠ 0 → ‖coeff a χ‖ ≤ δ) :
    (∑ ψ ∈ T, ‖∑ u : Rˣ, conv a b u * ψ (u : R)‖ ^ 2) ≤
      2 * (Fintype.card R : ℝ) * δ ^ 2 * (∑ u, ‖b u‖ ^ 2) +
      ‖(∑ u, a u) * ∑ u, b u‖ ^ 2 *
        ((Fintype.card R : ℝ) * M / (Fintype.card Rˣ : ℝ) ^ 2) := by
  refine (ResidueEnergy.convolution_energy T a b h).trans ?_
  apply add_le_add_left
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (doubled_unit_average_energy J T hJ hT hM) (sq_nonneg _)

end
end ShiftEnergy

#print axioms ShiftEnergy.unit_average_energy
#print axioms ShiftEnergy.convolution_energy
