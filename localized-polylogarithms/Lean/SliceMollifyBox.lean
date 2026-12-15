import SliceMollify

/-!
# Projected smoothing for locally L² functions on open cubes

The outer support radius of the common bump is ε/2. Truncate a summand
on a compact subcube before applying global convolution. This changes
neither the integrand nor the integral on the prescribed smaller cube.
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

def kernel (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : V) :=
  ⟨ε/4,ε/2,by positivity,by linarith⟩

def LocalSquare (ν : Measure W) (g : W → ℝ) :=
  ∀ K ⊆ ball (0 : W) 1, IsCompact K → MemLp g 2 (ν.restrict K)

def cut (r : ℝ) (g : W → ℝ) := (closedBall (0 : W) r).indicator g

theorem cut_integrable {g : W → ℝ} (hg : LocalSquare ν g) {r : ℝ} (hr : r < 1) :
    Integrable (cut r g) ν := by
  have hk := isCompact_closedBall (0 : W) r
  haveI : IsFiniteMeasure (ν.restrict (closedBall 0 r)) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hf : IntegrableOn g (closedBall 0 r) ν :=
    (hg _ (closedBall_subset_ball hr) hk).integrable (by norm_num)
  exact hf.integrable_indicator hk.measurableSet

include hp in
omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem kernel_cut (φ : ContDiffBump (0 : V)) (g : W → ℝ) {r : ℝ}
    {y : W} (hy : ‖y‖ + φ.rOut ≤ r) :
    (fun u => φ.normed μ u * g (y - p u)) =
      (fun u => φ.normed μ u * cut r g (y - p u)) := by
  funext u
  by_cases hu : u ∈ ball (0 : V) φ.rOut
  · have he : y - p u ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr
      ((norm_sub_le _ _).trans ((add_le_add le_rfl
        ((hp u).trans (mem_ball_zero_iff.mp hu).le)).trans hy))
    rw [cut, Set.indicator_of_mem he]
  · rw [← φ.support_normed_eq (μ := μ), notMem_support] at hu
    rw [hu,zero_mul,zero_mul]

include hp in
omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem average_cut (φ : ContDiffBump (0 : V)) (g : W → ℝ) {r : ℝ}
    {y : W} (hy : ‖y‖ + φ.rOut ≤ r) :
    average p μ φ g y = average p μ φ (cut r g) y :=
  congrArg (fun f : V → ℝ => ∫ u, f u ∂μ) (kernel_cut p hp μ φ g hy)

include L h hp in
theorem local_smooth {ε : ℝ} (hε : 0 < ε) {g : W → ℝ} (hg : LocalSquare ν g) :
    ContDiffOn ℝ ∞ (average p μ (kernel ε hε) g) (ball 0 (1 - ε)) ∧
    ∀ y ∈ ball (0 : W) (1 - ε),
      Integrable (fun u => (kernel ε hε).normed μ u * g (y - p u)) μ := by
  let φ : ContDiffBump (0 : V) := kernel ε hε
  let r := 1 - ε / 2
  have hi := (cut_integrable ν hg (show r < 1 from by unfold r; linarith)).locallyIntegrable
  have hb : ∀ y ∈ ball (0 : W) (1 - ε), ‖y‖ + φ.rOut ≤ r := by
    intro y hy
    change ‖y‖ + ε / 2 ≤ 1 - ε / 2
    linarith [mem_ball_zero_iff.mp hy]
  refine ⟨(smooth p L h μ ν φ hi).contDiffOn.congr
    (fun y hy => average_cut p hp μ φ g (hb y hy)),?_⟩
  intro y hy
  rw [kernel_cut p hp μ φ g (hb y hy)]
  exact average_integrable p L h μ ν φ hi y

include L h hp in
theorem local_converge {ι : Type} {l : Filter ι} {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hl : Tendsto ε l (𝓝 0)) {g : W → ℝ} (hg : LocalSquare ν g) :
    ∀ᵐ y ∂ν.restrict (ball (0 : W) 1),
      Tendsto (fun i => average p μ (kernel (ε i) (hε i)) g y) l (𝓝 (g y)) := by
  let φ := fun i => kernel (V := V) (ε i) (hε i)
  have ho : Tendsto (fun i => (φ i).rOut) l (𝓝 0) := by
    simpa only [zero_div] using hl.div_const 2
  have hi : ∀ᶠ i in l, (φ i).rOut ≤ 2 * (φ i).rIn :=
    Eventually.of_forall fun i => by change ε i / 2 ≤ 2 * (ε i / 4); linarith
  have hc : ∀ᵐ y ∂ν, ∀ q : {r : ℚ // (r : ℝ) < 1},
      Tendsto (fun i => average p μ (φ i) (cut q.val g) y) l (𝓝 (cut q.val g y)) :=
    ae_all_iff.mpr fun q => converge p L h μ ν ho hi
      (cut_integrable ν hg q.property).locallyIntegrable
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem measurableSet_ball] with y hy hyb
  obtain ⟨q,hyq,hq⟩ := exists_rat_btwn (mem_ball_zero_iff.mp hyb)
  have ht := hy ⟨q,hq⟩
  change Tendsto (fun i => average p μ (φ i) (cut q g) y) l (𝓝 (cut q g y)) at ht
  rw [show cut q g y = g y from Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hyq.le) _] at ht
  apply ht.congr'
  filter_upwards [ho.eventually (ge_mem_nhds (sub_pos.mpr hyq))] with i hi'
  exact (average_cut p hp μ (φ i) g (show ‖y‖ + (φ i).rOut ≤ (q : ℝ) by linarith)).symm

end SliceMollify
#print axioms SliceMollify.local_smooth
#print axioms SliceMollify.local_converge
