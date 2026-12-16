import CenterScale

/-! The moving principal term. Uniformity is expressed by allowing
any index filter along which the cutoff tends to infinity. Thus both
coefficients and prescriptions can vary along with the cutoff. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open Euler SingularProduct LocalEuler Real Filter Topology


open MeasureTheory
variable {ι : Type*} {l : Filter ι} {X : ι → ℝ} {J n : ℕ} {B : ℝ}
    {d e : ι → MainData.Coeff F}

theorem principal_limit (hX : Tendsto X l atTop)
    (ha : ∀ᶠ i in l, Allowed F J n (X i) (d i) (e i))
    {V : ι → Finset (Ideal (𝓞 F))} {T : ℝ → ℝ} (hT : Tendsto T atTop atTop)
    (hc : ∀ᶠ i in l, ∀ q ≠ (⊥ : Ideal (𝓞 F)),
      (Ideal.absNorm q : ℝ) ≤ T (X i) → q ∈ V i) :
    Tendsto (fun i => blockSum (V i) (e i) - MainData.series (d i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hX.eventually (Euler.uniform F J n T hT hε), ha, hc] with i h ho hi
  rw [dist_zero_right]
  exact h _ _ ho _ hi

theorem local_limit (hX : Tendsto X l atTop)
    (ha : ∀ᶠ i in l, Allowed F J n (X i) (d i) (e i))
    {s : ι → Section F} {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ᶠ i in l, (s i).Valid (e i) B (X i) M)
    {T : ℝ → ℝ} (hT : Tendsto T atTop atTop)
    (hc : ∀ᶠ i in l, ∀ q ≠ (⊥ : Ideal (𝓞 F)),
      (Ideal.absNorm q : ℝ) ≤ T (X i) → q ∈ (s i).V)
    {g : ι → ℂ} (hg : ∀ᶠ i in l, ‖g i‖ ≤ M^3)
    (hw : Tendsto (fun i => (s i).product - g i) l (𝓝 0)) :
    Tendsto (fun i => (s i).sum (e i) - MainData.series (d i) * g i) l (𝓝 0) := by
  let c (i : ι) := blockSum (s i).V (e i)
  have he := principal_limit (V := fun i => (s i).V) hX ha hT hc
  have h₁ : Tendsto (fun i => (s i).sum (e i) - c i * (s i).product) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => rate J (X i) * M^3) ?_
      (by simpa using ((rate_zero J).comp hX).mul_const (M^3))
    filter_upwards [ha, hv, hX.eventually (pointwise (F := F) J n B)] with i h h' hi
    exact (hi _ _ h M hm _ h').1
  have h₂ : Tendsto (fun i => c i * ((s i).product - g i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => ceiling F J * ‖(s i).product - g i‖) ?_
      (by simpa using hw.norm.const_mul (ceiling F J))
    filter_upwards [ha, hX.eventually (log_budget n)] with i h hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_bound _ _).trans (budget F h hi)) (norm_nonneg _)
  have h₃ : Tendsto (fun i => (c i - MainData.series (d i)) * g i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => ‖c i - MainData.series (d i)‖ * M^3) ?_
      (by simpa [c] using he.norm.mul_const (M^3))
    filter_upwards [hg] with i h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have h := (h₁.add h₂).add h₃
  rw [zero_add, zero_add] at h
  exact h.congr' (Eventually.of_forall fun i => by dsimp only; ring)

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- The integrated center sum, including varying test weights, arbitrarily
many conductors and a varying continuous main term. -/
theorem integrated [l.IsCountablyGenerated] (hX : Tendsto X l atTop)
    (ha : ∀ᶠ i in l, Allowed F J n (X i) (d i) (e i))
    {s : ι → E → Section F} {M : E → ℝ} (hm : ∀ b, 0 ≤ M b)
    (hi : Integrable (fun b => M b ^ 3) μ)
    (hv : ∀ᶠ i in l, ∀ b, (s i b).Valid (e i) B (X i) (M b))
    {T : E → ℝ → ℝ} (hT : ∀ b, Tendsto (T b) atTop atTop)
    (hc : ∀ b, ∀ᶠ i in l, ∀ q ≠ (⊥ : Ideal (𝓞 F)),
      (Ideal.absNorm q : ℝ) ≤ T b (X i) → q ∈ (s i b).V)
    {g : ι → E → ℂ} (hg : ∀ᶠ i in l, ∀ b, ‖g i b‖ ≤ M b ^ 3)
    (hw : ∀ b, Tendsto (fun i => (s i b).product - g i b) l (𝓝 0))
    (hs : ∀ᶠ i in l, AEStronglyMeasurable (fun b => (s i b).sum (e i)) μ)
    (hgm : ∀ᶠ i in l, AEStronglyMeasurable (g i) μ) :
    Tendsto (fun i => (∫ b, (s i b).sum (e i) ∂μ) -
      MainData.series (d i) * ∫ b, g i b ∂μ) l (𝓝 0) := by
  let f (i : ι) (b : E) := (s i b).sum (e i)
  let r (i : ι) (b : E) := f i b - MainData.series (d i) * g i b
  let C := ceiling F J
  have h₁ : ∀ᶠ i in l, ∀ b, ‖f i b‖ ≤ (1 + C) * M b^3 := by
    filter_upwards [ha,hv,hX.eventually (pointwise (F := F) J n B)] with i h h' h'' b
    exact (h'' _ _ h _ (hm b) _ (h' b)).2
  have h₂ : ∀ᶠ i in l, ∀ b, ‖MainData.series (d i) * g i b‖ ≤ C * M b^3 := by
    filter_upwards [ha,hg] with i h h' b
    rw [norm_mul]
    exact mul_le_mul (series_bound h.size) (h' b) (norm_nonneg _) (exp_pos _).le
  have ht : Tendsto (fun i => ∫ b, r i b ∂μ) l (𝓝 (∫ _ : E, (0 : ℂ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun b => (1+C)*M b^3 + C*M b^3)
    · filter_upwards [hs,hgm] with i h h'
      exact h.sub (h'.const_mul _)
    · filter_upwards [h₁,h₂] with i h h'
      exact Eventually.of_forall fun b => (norm_sub_le _ _).trans (add_le_add (h b) (h' b))
    · exact (hi.const_mul _).add (hi.const_mul _)
    · exact Eventually.of_forall fun b => local_limit (s := fun i => s i b)
        (g := fun i => g i b) hX ha (hm b) (hv.mono fun _ h => h b) (hT b)
        (hc b) (hg.mono fun _ h => h b) (hw b)
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [h₁, hs, hg, hgm] with i h h' hn hm'
  have hf := (hi.const_mul (1+C)).mono' h' (Eventually.of_forall h)
  have hgi := hi.mono' hm' (Eventually.of_forall hn)
  exact (integral_sub hf (hgi.const_mul (MainData.series (d i)))).trans
    (by rw [integral_const_mul])

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.integrated
