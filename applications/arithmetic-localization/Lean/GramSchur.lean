import Mathlib

/-! Schur's test for a continuous Gram family on a compact frequency
window with a finite measure, as used in Lemma 7.1. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000

namespace ArithmeticLocalization.Gram
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem schur {f : X → ℝ} {K : X → X → ℝ} {C : ℝ}
    (hf : Continuous f) (hk : Continuous (Function.uncurry K))
    (hs : ∀ x y, K x y = K y x) (hn : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, (∫ y, K x y ∂μ) ≤ C) :
    (∫ x, ∫ y, f x * f y * K x y ∂μ ∂μ) ≤ C * ∫ x, f x ^ 2 ∂μ := by
  let A (p : X × X) := f p.1 ^ 2 * K p.1 p.2
  let B (p : X × X) := f p.2 ^ 2 * K p.1 p.2
  let D (p : X × X) := f p.1 * f p.2 * K p.1 p.2
  have ha : Integrable A (μ.prod μ) :=
    (((hf.comp continuous_fst).pow 2).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : Integrable B (μ.prod μ) :=
    (((hf.comp continuous_snd).pow 2).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : Integrable D (μ.prod μ) :=
    (((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hab : (∫ p, B p ∂μ.prod μ) = ∫ p, A p ∂μ.prod μ := by
    rw [integral_prod_symm _ hb, integral_prod _ ha]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      integral_congr_ae (Eventually.of_forall fun y => by simp only [A,B,hs y x]))
  have ha' : (∫ p, A p ∂μ.prod μ) ≤ C * ∫ x, f x ^ 2 ∂μ := by
    rw [integral_prod _ ha, ← integral_const_mul]
    apply integral_mono ha.integral_prod_left
      (((hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul C)
    intro x
    change (∫ y, f x ^ 2 * K x y ∂μ) ≤ C * f x ^ 2
    rw [integral_const_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have h : (∫ p, 2 * D p ∂μ.prod μ) ≤ ∫ p, A p + B p ∂μ.prod μ := by
    apply integral_mono (hd.const_mul _) (ha.add hb)
    intro p
    dsimp only [A,B,D,Pi.add_apply]
    nlinarith [mul_nonneg (sq_nonneg (f p.1 - f p.2)) (hn p.1 p.2)]
  rw [integral_const_mul, integral_add ha hb, hab] at h
  rw [← integral_prod D hd]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem synthesis {v : X → H} {f : X → ℂ} {C : ℝ} (hv : Continuous v) (hf : Continuous f)
    (hrow : ∀ x, (∫ y, ‖⟪v x, v y⟫_ℂ‖ ∂μ) ≤ C) :
    ‖∫ x, f x • v x ∂μ‖ ^ 2 ≤ C * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let w (x : X) := f x • v x
  have hw : Continuous w := hf.smul hv
  have hi : Integrable w μ := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a := ∫ x, w x ∂μ
  have hc : Continuous (fun p : X × X => ‖⟪w p.1, w p.2⟫_ℂ‖) :=
    ((hw.comp continuous_fst).inner (𝕜 := ℂ) (hw.comp continuous_snd)).norm
  have hbi := (hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)).integral_prod_left
  calc
    _ = ‖⟪a,a⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = ‖∫ x, ⟪a,w x⟫_ℂ ∂μ‖ := by rw [integral_inner hi]
    _ ≤ ∫ x, ‖⟪a,w x⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ∫ y, ‖⟪w x,w y⟫_ℂ‖ ∂μ ∂μ := by
      refine integral_mono
        ((continuous_const.inner (𝕜 := ℂ) hw).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hbi ?_
      intro x
      dsimp only
      rw [norm_inner_symm]
      change ‖⟪w x, ∫ y, w y ∂μ⟫_ℂ‖ ≤ _
      rw [← integral_inner hi]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp only [w, inner_smul_left]
      simp only [inner_smul_right, norm_mul, Complex.norm_conj, ← mul_assoc]
      exact schur (K := fun x y => ‖⟪v x,v y⟫_ℂ‖) hf.norm ((hv.comp continuous_fst).inner (𝕜 := ℂ)
        (hv.comp continuous_snd)).norm (fun x y => norm_inner_symm _ _)
        (fun _ _ => norm_nonneg _) hrow

theorem mean_square {v : X → H} {C : ℝ} (hv : Continuous v)
    (hrow : ∀ x, (∫ y, ‖⟪v x, v y⟫_ℂ‖ ∂μ) ≤ C) (c : H) (hC : 0 ≤ C) :
    (∫ x, ‖⟪v x,c⟫_ℂ‖^2 ∂μ) ≤ C * ‖c‖^2 := by
  let f (x : X) := ⟪v x, c⟫_ℂ
  let A := ∫ x, ‖f x‖^2 ∂μ
  let a := ∫ x, f x • v x ∂μ
  have hf : Continuous f := hv.inner continuous_const
  have hi := (hf.smul hv).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have he : ⟪c,a⟫_ℂ = (A : ℂ) := by
    unfold a A
    rw [← integral_inner hi, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_smul_right, ← inner_conj_symm c (v x)]
    exact (Complex.mul_conj (f x)).trans (by rw [Complex.normSq_eq_norm_sq])
  have h₀ : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hh : A ≤ ‖c‖ * ‖a‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) c a
    rwa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀] at h
  have hs : A ^ 2 ≤ ‖c‖ ^ 2 * (C * A) := by
    refine (pow_le_pow_left₀ h₀ hh 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (synthesis hv hf hrow) (sq_nonneg _)
  change A ≤ _
  rcases h₀.eq_or_lt with h|h
  · rw [← h]; positivity
  exact le_of_mul_le_mul_right (by linarith) h

end ArithmeticLocalization.Gram
#print axioms ArithmeticLocalization.Gram.mean_square
