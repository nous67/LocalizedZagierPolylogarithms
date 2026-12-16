import Mathlib

/-! The two reserved groups in (37) and their summation in (36).
The domain can include discrete angular frequencies. The window at
index zero can be large and the other windows arbitrarily far away. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.Reserved
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset I}

def squares (s : Finset I) (f : I → X → ℂ) (x : X) := ∑ i ∈ s, ‖f i x‖^2

omit [MeasurableSpace X] in
theorem paired (a b : I → X → ℂ) (x : X) :
    (∑ i ∈ s, ‖a i x * b i x‖) ≤ (squares s a x + squares s b x) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul, squares, squares, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [norm_mul]; nlinarith [sq_nonneg (‖a i x‖ - ‖b i x‖)]

structure Windows (μ : Measure X) (s : Finset I) (a b : I → X → ℂ) (D : ℝ) where
  U : ℕ → Set X
  measurable : ∀ k, MeasurableSet (U k)
  disjoint : Pairwise (Function.onFun Disjoint U)
  cover : (⋃ k, U k) = Set.univ
  left : ∀ k, IntegrableOn (squares s a) (U k) μ ∧
    (∫ x in U k, squares s a x ∂μ) ≤ D
  right : ∀ k, IntegrableOn (squares s b) (U k) μ ∧
    (∫ x in U k, squares s b x ∂μ) ≤ D

variable {a b : I → X → ℂ} {D : ℝ}

theorem window (W : Windows μ s a b D) (k : ℕ) (f : I → X → ℂ) (G : X → ℝ)
    (hg : Integrable G μ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ W.U k, (∑ i ∈ s, ‖f i x‖) ≤ G x + d * ∑ i ∈ s, ‖a i x * b i x‖) :
    (∫ x in W.U k, ∑ i ∈ s, ‖f i x‖ ∂μ) ≤ (∫ x in W.U k, G x ∂μ) + d * D := by
  obtain ⟨ha,ha'⟩ := W.left k
  obtain ⟨hb,hb'⟩ := W.right k
  have ht : IntegrableOn (fun x => d * ((squares s a x + squares s b x) / 2)) (W.U k) μ :=
    ((ha.add hb).div_const 2).const_mul _
  refine le_trans (b := ∫ x in W.U k, G x + d * ((squares s a x + squares s b x) / 2) ∂μ)
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _)
      (hg.integrableOn.add ht) ?_) ?_
  · filter_upwards [ae_restrict_mem (W.measurable k)] with x hx
    exact (h x hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (paired a b x) hd))
  rw [integral_add hg.integrableOn ht, integral_const_mul, integral_div, integral_add ha hb]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hd)

theorem sum_moments (W : Windows μ s a b D) (m : I → ℂ) (f : I → X → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) (he : ∀ i ∈ s, m i = ∫ x, f i x ∂μ)
    (G : X → ℝ) (hg : Integrable G μ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hs : Summable d) (h : ∀ k, ∀ x ∈ W.U k,
      (∑ i ∈ s, ‖f i x‖) ≤ G x + d k * ∑ i ∈ s, ‖a i x * b i x‖) :
    (∑ i ∈ s, ‖m i‖) ≤ (∫ x, G x ∂μ) + (∑' k, d k) * D := by
  have hi (i : I) (h : i ∈ s) := (hf i h).norm
  have ha := hasSum_integral_iUnion W.measurable W.disjoint
    (integrable_finset_sum s hi).integrableOn
  have hb := hasSum_integral_iUnion W.measurable W.disjoint hg.integrableOn
  rw [W.cover, setIntegral_univ] at ha hb
  refine le_trans (b := ∑ i ∈ s, ∫ x, ‖f i x‖ ∂μ) (sum_le_sum fun i hij => ?_) ?_
  · rw [he i hij]; exact norm_integral_le_integral_norm _
  rw [← integral_finset_sum s hi]
  exact hasSum_le (fun k => window W k f G hg (hd k) (h k)) ha
    (hb.add (hs.hasSum.mul_right D))

end ArithmeticLocalization.Reserved
#print axioms ArithmeticLocalization.Reserved.sum_moments
