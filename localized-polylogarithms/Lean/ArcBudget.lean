import Mathlib

/-!
# A bound for three Fourier factors on one set of arcs

All the inputs to the analytic bound below are inequalities on the same
measure space. One may restrict a scaled Haar measure to the arcs. The
lemmas do not assume any limiting statement about measures.
-/

open MeasureTheory
open scoped ENNReal

namespace ArcBudget

/-- The largest frozen group and the two free blocks.
For s ≤ 2N, r ≥ floor(10N/3)+2 suffices. -/
theorem blocks {N r g h k : ℕ} (hs : g + h + k ≤ 2 * N)
    (hh : h ≤ g) (hk : k ≤ g) (hr : 10 * N / 3 + 2 ≤ r) :
    ∃ a b : ℕ, a + b + g = r ∧ a ≥ b ∧ b = h + k + 1 ∧
      g + h + k + h + k + 2 ≤ r := by
  refine ⟨r - (g + h + k + 1), h + k + 1, ?_⟩
  omega

/-- For weight five the threshold is 18, attained for (4,3,3).
In this case both free blocks must have length at least seven
for this choice of splitting rule. -/
theorem five {g h k : ℕ} (hs : g + h + k ≤ 10) (hh : h ≤ g) (hk : k ≤ g) :
    ∃ a b : ℕ, a + b + g = 18 ∧ a ≥ b ∧ b = h + k + 1 ∧
      g + h + k + h + k + 2 ≤ 18 :=
  blocks (N := 5) hs hh hk (by decide)

theorem threshold : ¬ ∃ a b : ℕ, a + b + 4 = 17 ∧ a ≥ b ∧ b ≥ 7 := by
  omega

/-- Use a local and a global energy bound. This avoids multiplying
the two overlap errors. The variables u and v are normalized energies. -/
theorem mixed {u v Mh Mk B : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ Mh)
    (hh : u ≤ 1 + Mh) (hk : v ≤ 1 + Mk) (hg : v ≤ B) :
    u * v ≤ 1 + Mk + Mh * B := by
  calc
    _ ≤ (1 + Mh) * v := mul_le_mul_of_nonneg_right hh hv
    _ = v + Mh * v := by ring
    _ ≤ _ := add_le_add hk (mul_le_mul_of_nonneg_left hg hm)

/-- L² cancellation with a common positive scale Z.
D and E represent the two frozen gcd norms. -/
theorem arc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℂ}
    {D E Z K u v Mh Mk B : ℝ} (hD : 0 < D) (hE : 0 < E) (hZ : 0 < Z)
    (hK : 0 ≤ K) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ K / (D * E * Z))
    (he₁ : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ D * u)
    (he₂ : (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ E * v)
    (hl₁ : u ≤ 1 + Mh) (hl₂ : v ≤ 1 + Mk) (hw : v ≤ B) (hm : 0 ≤ Mh) :
    ‖∫ x, f x * (g x * h x) ∂μ‖ ^ 2 ≤ K * (1 + Mk + Mh * B) / Z := by
  let A := K / (D * E * Z)
  let J := ∫ x, ‖g x‖ ^ 2 ∂μ
  let T := ∫ x, ‖h x‖ ^ 2 ∂μ
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun x => sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg (fun x => sq_nonneg _)
  have hdu := hJ.trans he₁
  have hev := hT.trans he₂
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right hev hE
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have hh' : MemLp h (ENNReal.ofReal 2) μ := by simpa using hh
  have cs : (∫ x, ‖g x‖ * ‖h x‖ ∂μ) ≤ Real.sqrt J * Real.sqrt T := by
    simpa only [J,T, Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg' hh'
  have bound : ‖∫ x, f x * (g x * h x) ∂μ‖ ≤
      Real.sqrt A * (Real.sqrt J * Real.sqrt T) := by
    calc
      _ ≤ ∫ x, Real.sqrt A * (‖g x‖ * ‖h x‖) ∂μ := by
        apply norm_integral_le_of_norm_le ((hg.norm.integrable_mul hh.norm).const_mul _)
        filter_upwards [hf] with x hx
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hx) (by positivity)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left cs (by positivity)
  calc
    _ ≤ (Real.sqrt A * (Real.sqrt J * Real.sqrt T)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) bound _
    _ = A * (J * T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hJ, Real.sq_sqrt hT]
    _ ≤ A * (D * u * (E * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he₁ he₂ hT hdu) hA
    _ = K * (u * v) / Z := by unfold A; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mixed hv hm hl₁ hl₂ hw) hK) hZ.le

/-- Two independent sublabels per original label. The grouped
projection can fix only whole pairs. Both hypotheses of the
arithmetic estimate therefore hold already at floor(10N/3)+1. -/
theorem paired {N r g h k row col : ℕ} (hg : h ≤ g) (hk : k ≤ g)
    (hr : 10 * N / 3 + 1 ≤ r) (hj : g + h + k = row + col)
    (hp : row ≤ N) (hq : col ≤ N) :
    2 * (2 * (g+h+k)) - 2*g + 2 ≤ 2*r ∧
    2*(g+h+k) + max (2*row) (2*col) + 1 ≤ 2*r ∧
    ∃ a b : ℕ, a+b+2*g = 2*r ∧ a ≥ b ∧ b = 2*(h+k)+1 := by
  refine ⟨?_, ?_, 2*r - (2*(g+h+k)+1), 2*(h+k)+1, ?_⟩ <;> omega

theorem seventeen {g h k row col : ℕ} (hg : h ≤ g) (hk : k ≤ g)
    (hj : g + h + k = row + col) (hp : row ≤ 5) (hq : col ≤ 5) :
    2 * (2 * (g+h+k)) - 2*g + 2 ≤ 34 ∧
    2*(g+h+k) + max (2*row) (2*col) + 1 ≤ 34 ∧
    ∃ a b : ℕ, a+b+2*g = 34 ∧ a ≥ b ∧ b = 2*(h+k)+1 :=
  paired (N := 5) (r := 17) hg hk (by decide) hj hp hq

end ArcBudget
