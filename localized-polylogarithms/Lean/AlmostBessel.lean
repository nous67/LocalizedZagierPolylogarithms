import Mathlib

/-!
# Counting large correlations with almost orthogonal vectors

The finite set of vectors can be chosen after testing the correlations.
The argument uses only the Gram matrix and Cauchy–Schwarz.
-/

open scoped BigOperators InnerProductSpace

namespace AlmostBessel

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A diagonal bound of one and an off-diagonal bound of ε control the
squared norm of a sum with arbitrary unit complex coefficients. -/
theorem gram (s : Finset ι) (v : ι → E) (c : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (hc : ∀ i ∈ s, ‖c i‖ = 1)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ ε) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ (s.card : ℝ) * (1 + s.card * ε) := by
  classical
  let w : ι → E := fun i => c i • v i
  have hrow (i : ι) (hi : i ∈ s) :
      ‖⟪w i, ∑ j ∈ s, w j⟫_ℂ‖ ≤ 1 + s.card * ε := by
    rw [inner_sum]
    calc
      _ ≤ ∑ j ∈ s, ‖⟪w i, w j⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ s, ((if i = j then (1 : ℝ) else 0) + ε) := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp only [w]
        rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
          hc i hi, hc j hj, one_mul, one_mul]
        by_cases hij : i = j
        · subst j
          rw [if_pos rfl]
          exact (norm_inner_le_norm _ _).trans
            ((mul_le_mul (hv i hi) (hv i hi) (norm_nonneg _) zero_le_one).trans
              (by simpa using hε))
        · rw [if_neg hij, zero_add]
          exact hoff i hi j hj hij
      _ = _ := by simp [Finset.sum_add_distrib, hi]
  let z := ∑ i ∈ s, w i
  calc
    ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = ‖∑ i ∈ s, ⟪w i, z⟫_ℂ‖ := by rw [← sum_inner]
    _ ≤ ∑ i ∈ s, ‖⟪w i, z⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (1 + (s.card : ℝ) * ε) := Finset.sum_le_sum hrow
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Few almost orthogonal unit-bounded vectors can have large correlation
with a vector of bounded squared norm. Completeness is not needed. -/
theorem card_bound (s : Finset ι) (v : ι → E) (h : E) {ε δ B : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hh : ‖h‖ ^ 2 ≤ B)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ ε)
    (hcorr : ∀ i ∈ s, δ ≤ ‖⟪h, v i⟫_ℂ‖)
    (hsmall : ε * B ≤ δ ^ 2 / 2) :
    (s.card : ℝ) ≤ 2 * B / δ ^ 2 := by
  let a := fun i => ⟪h, v i⟫_ℂ
  let c := fun i => (‖a i‖ : ℂ) / a i
  have ha (i : ι) (hi : i ∈ s) : 0 < ‖a i‖ := hδ.trans_le (hcorr i hi)
  have hc (i : ι) (hi : i ∈ s) : ‖c i‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (ha i hi).ne']
  let z := ∑ i ∈ s, c i • v i
  have hz : ⟪h, z⟫_ℂ = ((∑ i ∈ s, ‖a i‖ : ℝ) : ℂ) := by
    dsimp only [z]
    rw [inner_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp (ha i hi))
  have hsum : (s.card : ℝ) * δ ≤ ‖h‖ * ‖z‖ := by
    calc
      _ = ∑ _i ∈ s, δ := by simp
      _ ≤ ∑ i ∈ s, ‖a i‖ := Finset.sum_le_sum hcorr
      _ = ‖⟪h, z⟫_ℂ‖ := by
        rw [hz, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg
          (fun _ _ => norm_nonneg _))]
      _ ≤ _ := norm_inner_le_norm _ _
  have hB := (sq_nonneg ‖h‖).trans hh
  have hmain : ((s.card : ℝ) * δ) ^ 2 ≤ B * (s.card * (1 + s.card * ε)) := by
    calc
      _ ≤ (‖h‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
      _ = ‖h‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul hh (gram s v c hε hv hc hoff) (sq_nonneg _) hB
  by_cases hs : s.card = 0
  · rw [hs, Nat.cast_zero]
    positivity
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  apply le_of_mul_le_mul_left _ hs'
  have habs := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (s.card : ℝ))
  linarith only [hmain, habs]

end AlmostBessel
