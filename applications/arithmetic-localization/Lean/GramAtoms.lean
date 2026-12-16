import GramSchur

/-! The weighted finite lattice form of Lemma 7.1. The envelope u may
vanish off the finite alphabet, so we work on its positive support.
The row estimate is where the arithmetic Poisson bound enters. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000

namespace ArithmeticLocalization.Gram
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable {ι : Type*} [Fintype ι]
open Real

def kernel (u : ι → ℝ) (φ : ι → X → ℂ) (x y : X) : ℂ :=
  ∑ i, u i * φ i x * conj (φ i y)

theorem atoms {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (u : ι → ℝ) (hu : ∀ i, 0 < u i)
    (φ : ι → X → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hrow : ∀ x, (∫ y, ‖kernel u φ x y‖ ∂μ) ≤ C)
    (a : ι → ℂ) (hatom : ∀ i, ‖a i‖ ≤ D * u i) (hm : ∑ i, ‖a i‖ ≤ 1) :
    (∫ x, ‖∑ i, a i * φ i x‖^2 ∂μ) ≤ C * D := by
  let v (x : X) : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun i => (√(u i) : ℂ) * conj (φ i x))
  let b : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => a i / (√(u i) : ℂ))
  have hv : Continuous v := (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp
    (continuous_pi fun i => continuous_const.mul (continuous_star.comp (hφ i)))
  have hK (x y : X) : ⟪v x, v y⟫_ℂ = kernel u φ x y := by
    rw [PiLp.inner_apply, kernel]
    refine sum_congr rfl fun i _ => ?_
    simp only [v, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      starRingEnd_self_apply]
    have he : (√(u i) : ℂ) ^ 2 = (u i : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hu i).le]
    rw [← he]
    ring
  have hA (x : X) : ⟪v x,b⟫_ℂ = ∑ i, a i * φ i x := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [v,b, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      starRingEnd_self_apply]
    have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hu i))
    field_simp
  have hB : ‖b‖^2 ≤ D := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine le_trans (b := ∑ i, D * ‖a i‖) (sum_le_sum ?_) ?_
    · intro i _
      simp only [b, PiLp.toLp_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hu i).le]
      rw [div_le_iff₀ (hu i), sq, mul_right_comm D]
      exact mul_le_mul_of_nonneg_right (hatom i) (norm_nonneg _)
    · rw [← mul_sum]
      exact mul_le_of_le_one_right hd hm
  have he := mean_square (μ := μ) hv (C := C) (fun x => by simp_rw [hK]; exact hrow x) b hc
  simp_rw [hA] at he
  exact he.trans (mul_le_mul_of_nonneg_left hB hc)

end ArithmeticLocalization.Gram
#print axioms ArithmeticLocalization.Gram.atoms
