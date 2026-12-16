import OutsideDecay

/-! Product-test form of Arithmetic Localization (27), conditional on the
large-frequency cover, primitive moments and archimedean inputs. Neither
the singular series nor convergence of any integral of the discrete
Fourier sums is an input. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology


open Real Euler

variable {ι : Type*} {l : Filter ι} {X : ι → ℝ} {d : ι → MainData.Coeff F}
    {p : ι → Trial F} {g : ι → Space F → ℂ}

/-- The parameters, cover, moments and domination may depend on the
fixed test. The index i includes all moving parameters, including the
prime set, coefficient triple and prescribed atoms. -/
structure Estimates (l : Filter ι) (X : ι → ℝ) (d : ι → MainData.Coeff F)
    (p : ι → Trial F) (g : ι → Space F → ℂ) where
  J : ℕ
  n : ℕ
  Δ : ℝ
  groups : ℝ
  B : ℝ
  height : Space F → ℝ
  M : Space F → ℝ
  scale : Tendsto X l atTop
  positive : 0 < B
  budget : 3*Δ + 2*groups + 4 ≤ B
  height_pos : ∀ b, 0 < height b
  allowed : ∀ᶠ i in l, Allowed F J n (X i) (d i) (p i).e
  regular : ∀ᶠ i in l, (p i).a.Regular
  grouped : ∀ᶠ i in l, (p i).Grouped (X i) Δ groups B
  moments : ∀ᶠ i in l, ∀ b, ((p i).sectionAt b).Valid (p i).e B (X i) (M b)
  includes : ∀ b, ∀ᶠ i in l, ∀ q ≠ (⊥ : Ideal (𝓞 F)),
    (Ideal.absNorm q : ℝ) * height b ≤ (log (X i))^B → q ∈ (p i).a.selected b
  nonneg : ∀ b, 0 ≤ M b
  integrable : Integrable (fun b => M b ^ 3)
  measurable : ∀ᶠ i in l, AEStronglyMeasurable (g i) volume
  decay : ∀ᶠ i in l, ∀ b, ‖g i b‖ ≤ M b ^ 3
  compact_limit : ∀ b, Tendsto (fun i => ((p i).sectionAt b).product - g i b) l (𝓝 0)

theorem count_limit [l.IsCountablyGenerated] (h : Estimates l X d p g) :
    Tendsto (fun i => (p i).count - MainData.series (d i) * ∫ b, g i b) l (𝓝 0) := by
  let T (b : Space F) (x : ℝ) := (log x)^h.B / h.height b
  have ht (b : Space F) : Tendsto (T b) atTop atTop := by
    unfold T
    simp only [div_eq_mul_inv]
    exact ((tendsto_rpow_atTop h.positive).comp tendsto_log_atTop).atTop_mul_const
      (inv_pos.mpr (h.height_pos b))
  have hc (b : Space F) : ∀ᶠ i in l, ∀ q ≠ (⊥ : Ideal (𝓞 F)),
      (Ideal.absNorm q : ℝ) ≤ T b (X i) → q ∈ ((p i).sectionAt b).V := by
    filter_upwards [h.includes b] with i hi q hq hq'
    exact hi q hq ((le_div_iff₀ (h.height_pos b)).mp hq')
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (fun b =>
      ((p i).sectionAt b).sum (p i).e) volume :=
    h.regular.mono fun i hi => ((p i).decompose hi).1.aestronglyMeasurable
  have h₁ := integrated (s := fun i => (p i).sectionAt) h.scale h.allowed h.nonneg
    h.integrable h.moments ht hc h.decay h.compact_limit hm h.measurable
  have h₂ := Trial.outside_zero h.scale h.budget h.regular h.grouped
  have he := h₁.add h₂
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [h.regular] with i hi
  rw [((p i).decompose hi).2]
  ring

/-- The filter formulation gives one threshold simultaneously for all
indices with the given value of X. No finiteness of a fiber is required. -/
theorem uniform_count (h : Estimates (comap X atTop) X d p g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ i, X i = x →
      ‖(p i).count - MainData.series (d i) * ∫ b, g i b‖ < ε := by
  apply eventually_comap.mp
  simpa only [Metric.mem_ball, dist_zero_right] using
    (count_limit h).eventually (Metric.ball_mem_nhds 0 he)

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.uniform_count
