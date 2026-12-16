import GaussTransfer
import ResidueEnergy

/-! One orthogonality estimate across all denominators. Work modulo any
common multiple whose primes avoid the free draws. Keep only the
multiplicative characters detected by the selected additive frequencies. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1600000

namespace ArithmeticLocalization.Units
variable {R : Type*} [CommRing R] [Fintype R]

variable {ι : Type*} [Fintype ι] (x : ι → Rˣ) (w : ι → ℂ)

theorem units_sum (χ : MulChar R ℂ) (θ : AddChar R ℂ) :
    (∑ u : Rˣ, χ u * θ u) = gaussSum χ θ := by
  unfold gaussSum
  exact Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun _ hr => by rw [χ.map_nonunit (fun ⟨a,ha⟩ => hr ⟨a,ha⟩), zero_mul]) (fun _ => rfl)

theorem gauss_energy (χ : MulChar R ℂ) :
    (∑ θ : AddChar R ℂ, ‖gaussSum χ θ‖ ^ 2) =
      (Fintype.card R : ℝ) * Fintype.card Rˣ := by
  have h := ResidueEnergy.additive_parseval (fun u : Rˣ => χ u)
  have hu (u : Rˣ) : ‖χ u‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_one]
    change χ u * star (χ u) = _
    rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
  simpa only [ResidueEnergy.transform, units_sum, hu, sum_const, card_univ,
    nsmul_eq_mul, mul_one] using h

theorem inversion [Fintype (MulChar R ℂ)] (θ : AddChar R ℂ) :
    (∑ χ : MulChar R ℂ, moment x w χ * gaussSum χ θ) =
      (Fintype.card Rˣ : ℂ) * sample x w θ := by
  have hx (i : ι) (u : Rˣ) : (∑ χ : MulChar R ℂ,
      w i * conj (χ (x i)) * (χ u * θ u)) =
      w i * θ u * (if u = x i then (Fintype.card Rˣ : ℂ) else 0) := by
    rw [← orthogonal u (x i), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [moment, ← units_sum, Fintype.sum_mul_sum, sample]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [hx]
  simp [mul_comm]

/-- Only nonprincipal modes visible to some selected additive test. -/
def active [Fintype (MulChar R ℂ)] (T : Finset (AddChar R ℂ)) :=
  univ.filter fun χ : MulChar R ℂ => χ ≠ 1 ∧ ∃ θ ∈ T, gaussSum χ θ ≠ 0

theorem projected [Fintype (MulChar R ℂ)] {T : Finset (AddChar R ℂ)}
    (θ : AddChar R ℂ) (hθ : θ ∈ T) :
    (∑ χ ∈ active T, moment x w χ * gaussSum χ θ) =
      (Fintype.card Rˣ : ℂ) * (sample x w θ - main w θ) := by
  let f (χ : MulChar R ℂ) := moment x w χ * gaussSum χ θ
  have he : (∑ χ ∈ active T, f χ) = ∑ χ ∈ univ.erase 1, f χ := by
    refine sum_subset (fun χ h => mem_erase.mpr ⟨(mem_filter.mp h).2.1, mem_univ _⟩) ?_
    intro χ h hχ
    have hz : gaussSum χ θ = 0 := by
      by_contra hn
      exact hχ (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp h).1, θ, hθ, hn⟩)
    simp [f, hz]
  rw [he, sum_erase_eq_sub (mem_univ (1 : MulChar R ℂ))]
  unfold f
  rw [inversion, main, principal, mul_sub]
  congr 1
  simp only [moment, MulChar.one_apply_coe, map_one, mul_one]
  have hp : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem weighted {α β : Type*} [Fintype β] (A : Finset α) (T : Finset β)
    (m : α → ℂ) (g : α → β → ℂ) {K : ℝ} (h : ∀ i ∈ A, (∑ j, ‖g i j‖^2) ≤ K) :
    (∑ j ∈ T, ‖∑ i ∈ A, m i * g i j‖^2) ≤ (∑ i ∈ A, ‖m i‖)^2 * K := by
  have h₁ (j : β) : ‖∑ i ∈ A, m i * g i j‖ ^ 2 ≤
      (∑ i ∈ A, ‖m i‖) * ∑ i ∈ A, ‖m i‖ * ‖g i j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have cs := sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt ‖m i‖)
      (fun i => Real.sqrt ‖m i‖ * ‖g i j‖)
    simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (norm_nonneg _), norm_mul] using cs
  refine (sum_le_sum fun j _ => h₁ j).trans ?_
  rw [← mul_sum, sq, mul_assoc, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => norm_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)).trans
      (h i hi)) (norm_nonneg _)

def ratio (R : Type*) [CommRing R] [Fintype R] :=
  (Fintype.card R : ℝ) / Fintype.card Rˣ

theorem simultaneous [Fintype (MulChar R ℂ)] (T : Finset (AddChar R ℂ)) :
    (∑ θ ∈ T, ‖sample x w θ - main w θ‖ ^ 2) ≤
      ratio R * (∑ χ ∈ active T, ‖moment x w χ‖)^2 := by
  have hp : 0 < (Fintype.card Rˣ : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_sum]
  refine le_trans (b := ∑ θ ∈ T, ‖∑ χ ∈ active T,
      moment x w χ * gaussSum χ θ‖^2) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun θ hθ => by
      rw [projected x w θ hθ, norm_mul, mul_pow, Complex.norm_natCast])
  refine (weighted _ _ (moment x w) gaussSum (fun χ _ => (gauss_energy χ).le)).trans ?_
  unfold ratio
  exact le_of_eq (by field_simp)

theorem principal_energy (T : Finset (AddChar R ℂ)) :
    (∑ θ ∈ T, ‖main w θ‖ ^ 2) ≤ ratio R * ‖∑ i, w i‖^2 := by
  classical
  have hφ : 0 < (Fintype.card Rˣ : ℝ) := by positivity
  simp only [main, principal, norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow,
    ← sum_mul, ← sum_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (subset_univ T) (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)).trans ?_
  rw [gauss_energy, ratio]
  exact le_of_eq (by field_simp)

end ArithmeticLocalization.Units
#print axioms ArithmeticLocalization.Units.simultaneous
#print axioms ArithmeticLocalization.Units.principal_energy
