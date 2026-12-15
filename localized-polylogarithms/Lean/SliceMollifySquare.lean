import SliceMollifyBox

/-!
# L² convergence for the common zero-total smoothing

Translation invariance gives mass preservation, and integrating a
nonnegative square gives the L² contraction. For convergence, apply
dominated convergence to min ((A g + g)²) (4g²), then use the
parallelogram identity. There is no pointwise bound assumed on g.
-/
noncomputable section
open MeasureTheory Filter Metric Function
open scoped Classical Topology Convolution ContDiff
namespace SliceMollify
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (p : V →L[ℝ] W) (L : W →L[ℝ] V) (h : RightInverse L p)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖)
    (μ : Measure V) (ν : Measure W) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

theorem mass (φ : ContDiffBump (0 : V)) {g : W → ℝ} (hm : Measurable g)
    (hg : Integrable g ν) :
    Integrable (average p μ φ g) ν ∧ (∫ y, average p μ φ g y ∂ν) = ∫ y, g y ∂ν := by
  let H := fun u y => φ.normed μ u * g (y - p u)
  have hH : Integrable (uncurry H) (μ.prod ν) := by
    have hmH : Measurable (uncurry H) := (φ.continuous_normed.measurable.comp
      measurable_fst).mul (hm.comp (measurable_snd.sub (p.continuous.measurable.comp measurable_fst)))
    refine (integrable_prod_iff hmH.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun u => (hg.comp_sub_right (p u)).const_mul (φ.normed μ u)
    · simp only [uncurry,H,norm_mul,integral_const_mul,integral_sub_right_eq_self (fun y => ‖g y‖)]
      exact φ.integrable_normed.norm.mul_const _
  refine ⟨hH.integral_prod_right,?_⟩
  unfold average
  rw [← integral_integral_swap (f := H) hH]
  simp only [H,integral_const_mul,integral_sub_right_eq_self,integral_mul_const,
    φ.integral_normed, one_mul]

include L h in
theorem square_le (φ : ContDiffBump (0 : V)) {g : W → ℝ}
    (hg : LocallyIntegrable g ν) (hq : Integrable (fun x => g x ^ 2) ν) (y : W) :
    average p μ φ g y ^ 2 ≤ average p μ φ (fun x => g x ^ 2) y := by
  let m := average p μ φ g y
  have ha := average_integrable p L h μ ν φ hg y
  have hb := average_integrable p L h μ ν φ hq.locallyIntegrable y
  have hc : (∫ u, (2*m) * (φ.normed μ u * g (y - p u)) - (m^2) * φ.normed μ u ∂μ) ≤
      ∫ u, φ.normed μ u * g (y - p u) ^ 2 ∂μ := by
    apply integral_mono ((ha.const_mul _).sub (φ.integrable_normed.const_mul _)) hb
    intro u
    simp only [Pi.sub_apply]
    nlinarith [mul_nonneg (φ.nonneg_normed (μ := μ) u) (sq_nonneg (g (y - p u) - m))]
  rw [integral_sub (ha.const_mul _) (φ.integrable_normed.const_mul _),
    integral_const_mul, integral_const_mul, φ.integral_normed] at hc
  change 2*m*m - m^2 * 1 ≤ average p μ φ (fun x => g x ^ 2) y at hc
  exact le_trans (show m ^ 2 ≤ 2*m*m - m^2 * 1 by linarith) hc

include L h in
theorem contraction (φ : ContDiffBump (0 : V)) {g : W → ℝ}
    (hm : Measurable g) (hg : LocallyIntegrable g ν) (hq : Integrable (fun x => g x ^ 2) ν) :
    Integrable (fun x => average p μ φ g x ^ 2) ν ∧
      (∫ y, average p μ φ g y ^ 2 ∂ν) ≤ ∫ y, g y ^ 2 ∂ν := by
  obtain ⟨ha,he⟩ := mass p μ ν φ (hm.pow_const 2) hq
  have hi : Integrable (fun x => average p μ φ g x ^ 2) ν := by
    apply ha.mono' (((smooth p L h μ ν φ hg).continuous.pow 2).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact square_le p L h μ ν φ hg hq _
  exact ⟨hi,(integral_mono hi ha (square_le p L h μ ν φ hg hq)).trans_eq he⟩


section Limit
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W]
    [ν.IsAddHaarMeasure] in
theorem square_limit {g : W → ℝ} {A : ι → W → ℝ}
    (hm : Measurable g) (hq : Integrable (fun x => g x ^ 2) ν)
    (hAm : ∀ i, Measurable (A i))
    (hl : ∀ᵐ x ∂ν, Tendsto (fun i => A i x) l (𝓝 (g x)))
    (hA : ∀ i, Integrable (fun x => A i x ^ 2) ν ∧
      (∫ x, A i x ^ 2 ∂ν) ≤ ∫ x, g x ^ 2 ∂ν) :
    Tendsto (fun i => ∫ x, (A i x - g x) ^ 2 ∂ν) l (𝓝 0) := by
  let R := fun x => 4 * g x ^ 2
  let B := fun i x => min ((A i x + g x) ^ 2) (R x)
  have hi : Integrable R ν := hq.const_mul _
  have hb (i : ι) : Measurable (B i) :=
    (((hAm i).add hm).pow_const 2).min (measurable_const.mul (hm.pow_const 2))
  have hn (i : ι) (x : W) : ‖B i x‖ ≤ R x := by
    have hp : 0 ≤ B i x := le_min (sq_nonneg _) (by unfold R; positivity)
    exact (Real.norm_of_nonneg hp).trans_le (min_le_right _ _)
  have ht : Tendsto (fun i => ∫ x, B i x ∂ν) l (𝓝 (∫ x, R x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence R
      (Eventually.of_forall fun i => (hb i).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ (hn i)) hi
    filter_upwards [hl] with x hx
    have hh := ((hx.add_const (g x)).pow 2).min (tendsto_const_nhds (x := R x))
    rw [show (g x + g x)^2 = R x by unfold R; ring,min_self] at hh
    exact hh
  have hd := (tendsto_const_nhds (x := ∫ x, R x ∂ν)).sub ht
  rw [sub_self] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards with i
  have hBi : Integrable (B i) ν := hi.mono' (hb i).aestronglyMeasurable (ae_of_all _ (hn i))
  have hC : Integrable (fun x => 2 * (A i x ^ 2 + g x ^ 2)) ν := ((hA i).1.add hq).const_mul 2
  calc
    _ ≤ ∫ x, 2 * (A i x ^ 2 + g x ^ 2) - B i x ∂ν := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hC.sub hBi)
      filter_upwards with x
      change (A i x - g x)^2 ≤ 2 * (A i x ^ 2 + g x ^ 2) - B i x
      linarith [show B i x ≤ (A i x + g x) ^ 2 from min_le_left _ _]
    _ ≤ _ := by
      simp only [integral_sub hC hBi,integral_const_mul,integral_add (hA i).1 hq,R]
      linarith [(hA i).2]


include L h hp in
theorem local_square_limit {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hl : Tendsto ε l (𝓝 0)) {g : W → ℝ} (hm : Measurable g) (hg : LocalSquare ν g)
    {r : ℝ} (hr : r < 1) :
    Tendsto (fun i => ∫ y in closedBall (0 : W) r,
      (average p μ (kernel (ε i) (hε i)) g y - g y)^2 ∂ν) l (𝓝 0) := by
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  let φ := fun i => kernel (V := V) (ε i) (hε i)
  have ho : Tendsto (fun i => (φ i).rOut) l (𝓝 0) := by
    simpa only [zero_div] using hl.div_const 2
  have hi : ∀ᶠ i in l, (φ i).rOut ≤ 2 * (φ i).rIn :=
    Eventually.of_forall fun i => by change ε i / 2 ≤ 2 * (ε i / 4); linarith
  have hc : MemLp (cut s g) 2 ν := (memLp_indicator_iff_restrict measurableSet_closedBall).mpr
    (hg _ (closedBall_subset_ball hs) (isCompact_closedBall _ _))
  have hm' : Measurable (cut s g) := hm.indicator measurableSet_closedBall
  have hg' := (cut_integrable ν hg hs).locallyIntegrable
  let A := fun i => average p μ (φ i) (cut s g)
  have hAm : ∀ i, Measurable (A i) := fun i =>
    (smooth p L h μ ν (φ i) hg').continuous.measurable
  have hA := fun i => contraction p L h μ ν (φ i) hm' hg' hc.integrable_sq
  have ht := square_limit ν hm' hc.integrable_sq hAm (converge p L h μ ν ho hi hg') hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [ho.eventually (ge_mem_nhds (sub_pos.mpr hrs))] with i hi'
  have ha : MemLp (A i) 2 ν :=
    (memLp_two_iff_integrable_sq (hAm i).aestronglyMeasurable).mpr (hA i).1
  apply le_trans _ (setIntegral_le_integral (s := closedBall (0 : W) r)
    (ha.sub hc).integrable_sq (ae_of_all _ fun _ => sq_nonneg _))
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y hy
  have hn := mem_closedBall_zero_iff.mp hy
  have he := average_cut p hp μ (φ i) g (show ‖y‖ + (φ i).rOut ≤ s by linarith)
  have hf : cut s g y = g y := Set.indicator_of_mem
    (mem_closedBall_zero_iff.mpr (hn.trans hrs.le)) _
  change (average p μ (φ i) g y - g y)^2 = (average p μ (φ i) (cut s g) y - cut s g y)^2
  rw [he,hf]

end Limit
end SliceMollify
#print axioms SliceMollify.contraction
#print axioms SliceMollify.square_limit
#print axioms SliceMollify.local_square_limit
