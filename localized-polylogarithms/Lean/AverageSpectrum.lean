import Mathlib

/-!
# Averaging spectral estimates

A probability mixture preserves the squared integral bound and the
pointwise decay bound. The uniform energy estimate on the individual
slices justifies Fubini before applying Jensen to their average.
-/

open MeasureTheory Filter

namespace AverageSpectrum

variable {V H : Type*} [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V]
  [SFinite (volume : Measure V)] [MeasurableSpace H]

private theorem mean_square (μ : Measure H) [IsProbabilityMeasure μ] (f : H → ℂ)
    (h : Integrable f μ) (h2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  exact even_two.convexOn_pow.map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) h.norm h2

/-- Simultaneous energy and exterior decay estimates for a probability mixture. -/
theorem bound (μ : Measure H) [IsProbabilityMeasure μ] (f : V → H → ℂ) {E K D : ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry f) (volume.prod μ))
    (hi : ∀ w, Integrable (f w) μ)
    (hu : ∀ᵐ u ∂μ, Integrable (fun w => ‖f w u‖ ^ 2) ∧
      (∫ w, ‖f w u‖ ^ 2) ≤ E ∧ ∀ w, K ≤ ‖w‖ → ‖f w u‖ ≤ D / ‖w‖)
    (g : V → ℂ) (hc : Continuous g) (hg : ∀ w, g w = ∫ u, f w u ∂μ) :
    Integrable (fun w => ‖g w‖ ^ 2) ∧
      (∫ w, ‖g w‖ ^ 2) ≤ E ∧ ∀ w, K ≤ ‖w‖ → ‖g w‖ ≤ D / ‖w‖ := by
  let P : V × H → ℝ := fun z => ‖f z.1 z.2‖ ^ 2
  have hp : AEStronglyMeasurable P (volume.prod μ) := by
    simp only [P, sq]
    exact hm.norm.mul hm.norm
  have hI : Integrable P (volume.prod μ) := by
    rw [integrable_prod_iff' hp]
    refine ⟨hu.mono (fun u h => h.1), ?_⟩
    refine (integrable_const E).mono' hp.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hu] with u h
    have hn : ∀ w, 0 ≤ P (w, u) := fun w => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs, fun w => abs_of_nonneg (hn w)]
    exact h.2.1
  let B := fun w => ∫ u, P (w, u) ∂μ
  have hB : Integrable B := hI.integral_prod_left
  have hen : ∀ᵐ w, ‖g w‖ ^ 2 ≤ B w := by
    filter_upwards [hI.prod_right_ae] with w hw
    rw [hg w]
    exact mean_square μ (f w) (hi w) hw
  have hg₂ : Integrable (fun w => ‖g w‖ ^ 2) := by
    refine hB.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hen] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw
  refine ⟨hg₂, (integral_mono_ae hg₂ hB hen).trans ?_, ?_⟩
  · unfold B
    rw [← integral_prod _ hI, integral_prod_symm _ hI]
    refine (integral_mono_ae hI.integral_prod_right (integrable_const E)
      (hu.mono fun u h => h.2.1)).trans_eq ?_
    simp
  · intro w hw
    rw [hg]
    simpa using norm_integral_le_of_norm_le_const
      (μ := μ) (f := f w) (C := D / ‖w‖) (hu.mono fun u h => h.2.2 w hw)

end AverageSpectrum

#print axioms AverageSpectrum.bound
