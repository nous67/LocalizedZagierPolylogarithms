import Mathlib

/-! The majorant in (34) cubed is integrable, in any real-linear
coordinates. Complex places contribute two powers to H. -/
noncomputable section
open MeasureTheory Finset Real
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace ArithmeticLocalization.Archimedean

theorem at_place {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : (Module.finrank ℝ E : ℝ) < r) :
    Integrable (fun x : E => (max 1 ‖x‖)^(-r)) μ := by
  have h₀ : 0 < r := (Nat.cast_nonneg _).trans_lt hr
  refine ((integrable_one_add_norm (μ := μ) hr).const_mul ((2:ℝ)^r)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  have hh : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
    linarith [le_max_left (1:ℝ) ‖x‖, le_max_right (1:ℝ) ‖x‖]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh _)]
  have ht := Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr h₀.le)
  rw [Real.mul_rpow (by norm_num) hh.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^r)] at ht
  exact ht

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
abbrev Places (ι κ : Type*) := (ι → ℝ) × (κ → ℂ)

def height (z : Places ι κ) :=
  (∏ i, max 1 ‖z.1 i‖) * ∏ j, (max 1 ‖z.2 j‖)^2

theorem height_pos (z : Places ι κ) : 0 < height z := by
  exact mul_pos (prod_pos fun _ _ => by positivity) (prod_pos fun _ _ => by positivity)

theorem height_integrable :
    Integrable (fun z : Places ι κ => height z ^ (-(3:ℝ) / 2)) := by
  have ha : Integrable (fun x : ι → ℝ => ∏ i, (max 1 ‖x i‖)^(-(3/2:ℝ))) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ x => (max 1 ‖x‖)^(-(3/2:ℝ)))
      (fun _ => at_place (by norm_num))
  have hb : Integrable (fun x : κ → ℂ => ∏ i, (max 1 ‖x i‖)^(-(3:ℝ))) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ x => (max 1 ‖x‖)^(-(3:ℝ)))
      (fun _ => at_place (by norm_num [Complex.finrank_real_complex]))
  refine (ha.mul_prod hb).congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [height]
  rw [Real.mul_rpow (prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun _ _ => by positivity),
    ← Real.finset_prod_rpow _ _ (fun _ _ => by positivity),
    ← Real.finset_prod_rpow _ _ (fun _ _ => by positivity), neg_div]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  congr 1
  norm_num

theorem cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] Places ι κ) (C : ℝ) :
    Integrable (fun b => (C * height (e b) ^ (-(1:ℝ) / 2))^3) μ := by
  haveI := e.isAddHaarMeasure_map μ
  have h : Integrable (fun z : Places ι κ => height z ^ (-(3:ℝ) / 2)) (μ.map e) := by
    haveI : (volume : Measure (ι → ℝ)).IsAddHaarMeasure := inferInstance
    haveI : (volume : Measure (κ → ℂ)).IsAddHaarMeasure := inferInstance
    haveI : (volume : Measure (Places ι κ)).IsAddHaarMeasure := by
      change ((volume : Measure (ι → ℝ)).prod (volume : Measure (κ → ℂ))).IsAddHaarMeasure
      infer_instance
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) volume]
    exact height_integrable.smul_measure (by simp)
  refine ((h.comp_measurable e.continuous.measurable).const_mul (C^3)).congr
    (Filter.Eventually.of_forall fun b => ?_)
  simp only [Function.comp_apply, mul_pow, ← Real.rpow_mul_natCast (height_pos (e b)).le]
  norm_num

end ArithmeticLocalization.Archimedean
#print axioms ArithmeticLocalization.Archimedean.cube
