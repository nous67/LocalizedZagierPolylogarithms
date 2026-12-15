import Mathlib

/-!
# Exchange the product of three spectral averages with integration

Two uniform energy bounds and a third factor bounded by one give an
integrable joint majorant. The probability variables may therefore be
separated after integration over the frequency variable.
-/

open MeasureTheory Filter Function

namespace SpectrumExchange

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]

private theorem squares (μ : Measure Ω) [SFinite μ] (ν : Measure X)
    [IsProbabilityMeasure ν] (f : Ω → X → ℂ) {E : ℝ}
    (hm : AEStronglyMeasurable (uncurry f) (μ.prod ν))
    (he : ∀ᵐ x ∂ν, Integrable (fun w => ‖f w x‖ ^ 2) μ ∧
      (∫ w, ‖f w x‖ ^ 2 ∂μ) ≤ E) :
    Integrable (fun p : Ω × X => ‖f p.1 p.2‖ ^ 2) (μ.prod ν) := by
  let P : Ω × X → ℝ := fun p => ‖f p.1 p.2‖ ^ 2
  have hp : AEStronglyMeasurable P (μ.prod ν) := by
    simp only [P, sq]
    exact hm.norm.mul hm.norm
  refine (integrable_prod_iff' hp).mpr ⟨he.mono (fun x h => h.1), ?_⟩
  refine (integrable_const E).mono' hp.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [he] with x hx
  have hn : ∀ w, 0 ≤ P (w, x) := fun w => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
  simp_rw [Real.norm_eq_abs, fun w => abs_of_nonneg (hn w)]
  exact hx.2

private theorem triple (μ : Measure Ω) [SFinite μ] (ν : Measure X)
    [IsProbabilityMeasure ν] (f g h : Ω → X → ℂ) {E F : ℝ}
    (hfm : AEStronglyMeasurable (uncurry f) (μ.prod ν))
    (hgm : AEStronglyMeasurable (uncurry g) (μ.prod ν))
    (hhm : AEStronglyMeasurable (uncurry h) (μ.prod ν))
    (hf : ∀ᵐ x ∂ν, Integrable (fun w => ‖f w x‖ ^ 2) μ ∧
      (∫ w, ‖f w x‖ ^ 2 ∂μ) ≤ E)
    (hg : ∀ᵐ x ∂ν, Integrable (fun w => ‖g w x‖ ^ 2) μ ∧
      (∫ w, ‖g w x‖ ^ 2 ∂μ) ≤ F)
    (hh : ∀ᵐ x ∂ν, ∀ w, ‖h w x‖ ≤ 1) :
    Integrable (fun p : Ω × X => f p.1 p.2 * g p.1 p.2 * h p.1 p.2) (μ.prod ν) := by
  have hI := (squares μ ν f hfm hf).add (squares μ ν g hgm hg)
  refine hI.mono' ((hfm.mul hgm).mul hhm) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hh] with p hp
  simp only [Pi.add_apply, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (hp p.1)).trans ?_
  nlinarith only [sq_nonneg (‖f p.1 p.2‖ - ‖g p.1 p.2‖),
    sq_nonneg ‖f p.1 p.2‖, sq_nonneg ‖g p.1 p.2‖]

/-- Exchange frequency integration with all three independent probability averages. -/
theorem exchange (μ : Measure Ω) [SFinite μ] (ν : Measure X) (ρ : Measure Y) (τ : Measure Z)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    (f : Ω → X → ℂ) (g : Ω → Y → ℂ) (h : Ω → Z → ℂ) {E F G : ℝ}
    (hfm : AEStronglyMeasurable (uncurry f) (μ.prod ν))
    (hgm : AEStronglyMeasurable (uncurry g) (μ.prod ρ))
    (hhm : AEStronglyMeasurable (uncurry h) (μ.prod τ))
    (hf : ∀ᵐ x ∂ν, (∀ w, ‖f w x‖ ≤ 1) ∧ Integrable (fun w => ‖f w x‖ ^ 2) μ ∧
      (∫ w, ‖f w x‖ ^ 2 ∂μ) ≤ E)
    (hg : ∀ᵐ y ∂ρ, (∀ w, ‖g w y‖ ≤ 1) ∧ Integrable (fun w => ‖g w y‖ ^ 2) μ ∧
      (∫ w, ‖g w y‖ ^ 2 ∂μ) ≤ F)
    (hh : ∀ᵐ z ∂τ, (∀ w, ‖h w z‖ ≤ 1) ∧ Integrable (fun w => ‖h w z‖ ^ 2) μ ∧
      (∫ w, ‖h w z‖ ^ 2 ∂μ) ≤ G) :
    (∫ w, (∫ x, f w x ∂ν) * (∫ y, g w y ∂ρ) * (∫ z, h w z ∂τ) ∂μ) =
      ∫ x, ∫ y, ∫ z, (∫ w, f w x * g w y * h w z ∂μ) ∂τ ∂ρ ∂ν := by
  let P : Ω × X × Y × Z → ℂ := fun p =>
    f p.1 p.2.1 * g p.1 p.2.2.1 * h p.1 p.2.2.2
  have qx := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ρ.prod τ)
  have qyz := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ρ.prod τ)
  have qy := QuasiMeasurePreserving.fst qyz
  have qz := QuasiMeasurePreserving.snd qyz
  have qi := Measure.QuasiMeasurePreserving.id μ
  have hI : Integrable P (μ.prod (ν.prod (ρ.prod τ))) :=
    triple μ (ν.prod (ρ.prod τ)) (fun w p => f w p.1) (fun w p => g w p.2.1)
      (fun w p => h w p.2.2) (E := E) (F := F)
      (hfm.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap qi qx))
      (hgm.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap qi qy))
      (hhm.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap qi qz))
      (qx.ae (hf.mono fun _ hx => hx.2)) (qy.ae (hg.mono fun _ hy => hy.2))
      (qz.ae (hh.mono fun _ hz => hz.1))
  calc
    _ = ∫ w, ∫ p, P (w, p) ∂ν.prod (ρ.prod τ) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      simp only [P, mul_assoc]
      rw [integral_prod_mul (f w) (fun p : Y × Z => g w p.1 * h w p.2),
        integral_prod_mul (g w) (h w)]
    _ = ∫ p, ∫ w, P (w, p) ∂μ ∂ν.prod (ρ.prod τ) := by
      rw [← integral_prod P hI, integral_prod_symm P hI]
    _ = _ := by
      rw [integral_prod _ hI.integral_prod_right]
      apply integral_congr_ae
      filter_upwards [hI.integral_prod_right.prod_right_ae] with x hx
      exact integral_prod _ hx

end SpectrumExchange

#print axioms SpectrumExchange.exchange
