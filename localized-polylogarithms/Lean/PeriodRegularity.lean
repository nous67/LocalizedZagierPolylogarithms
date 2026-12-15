import PeriodCriterion

/-!
# Regularity of the corrected local period

The original series gives a holomorphic function on the open unit disk.
On its punctured disk the real Bernoulli correction and the selected
component are smooth. Multiplication by a compact bump around 1/2 gives
a globally bounded Lipschitz test that still agrees with the period
on a smaller disk.
-/

noncomputable section
open Metric Filter
open scoped Topology ContDiff NNReal
namespace PeriodCriterion
set_option maxHeartbeats 1100000

theorem polylog_analytic (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ (polylog k) z := by
  obtain ⟨r,hr,h₁⟩ := exists_between hz
  have hp : 0 ≤ r := (norm_nonneg _).trans hr.le
  have hs := (summable_geometric_of_lt_one hp h₁).mul_right r
  have hd : DifferentiableOn ℂ (polylog k) (ball (0 : ℂ) r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n w => term k w n) hs _ isOpen_ball
    · intro n w hw
      rw [mem_ball, dist_zero_right] at hw
      simp only [term, norm_div, norm_pow, Complex.norm_natCast, ← pow_succ]
      exact (div_le_self (by positivity) (one_le_pow₀ (by simp))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
    · intro n
      unfold term
      fun_prop
  exact hd.analyticAt (isOpen_ball.mem_nhds (by simpa [mem_ball] using hr))

theorem correction_smooth (j : ℕ) {z : ℂ} (hne : z ≠ 0) :
    ContDiffAt ℝ ∞ (correction j) z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z :=
    ContDiffAt.norm ℝ contDiffAt_id hne
  unfold correction
  exact contDiffAt_const.mul ((h.log (norm_ne_zero_iff.mpr hne)).pow j)

theorem zagier_smooth (m : ℕ) {z : ℂ} (hne : z ≠ 0) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (zagier m) z := by
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ =>
      ∑ j ∈ Finset.range m, (correction j w : ℂ) * polylog (m-j) w) z := by
    apply ContDiffAt.sum
    intro j _
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (correction_smooth j hne)).mul
      ((polylog_analytic (m-j) hz).contDiffAt.restrict_scalars ℝ)
  unfold zagier component
  by_cases he : Even m
  · simp only [if_pos he]
    exact Complex.imCLM.contDiff.contDiffAt.comp z hs
  · simp only [if_neg he]
    exact Complex.reCLM.contDiff.contDiffAt.comp z hs

theorem localized_smooth (m : ℕ) (χ : ContDiffBump (1/2 : ℂ)) (ho : χ.rOut < 1/2) :
    ContDiff ℝ ∞ (fun z => χ z * zagier m z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : dist z (1/2 : ℂ) ≤ χ.rOut
  · rw [dist_eq_norm] at h
    have hh := abs_le.mp ((abs_norm_sub_norm_le z (1/2 : ℂ)).trans h)
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hh
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact χ.contDiff.contDiffAt.mul (zagier_smooth m hn (by linarith))
  · have hv : ∀ᶠ w in 𝓝 z, χ.rOut < dist w (1/2 : ℂ) :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (lt_of_not_ge h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hv] with w hw
    rw [χ.zero_of_le_dist hw.le,zero_mul]

theorem localized_regular (m : ℕ) (χ : ContDiffBump (1/2 : ℂ)) (ho : χ.rOut < 1/2) :
    (∃ K, LipschitzWith K (fun z => χ z * zagier m z)) ∧
      ∃ B : ℝ, ∀ z, |χ z * zagier m z| ≤ B := by
  have hs := localized_smooth m χ ho
  have hc : HasCompactSupport (fun z => χ z * zagier m z) := χ.hasCompactSupport.mul_right
  refine ⟨ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp), ?_⟩
  simpa only [Real.norm_eq_abs] using hc.exists_bound_of_continuous hs.continuous

theorem zagier_regular (m : ℕ) :
    (∃ K, LipschitzOnWith K (zagier m) (closedBall (1/2 : ℂ) (1/4))) ∧
      ∃ B : ℝ, ∀ z ∈ closedBall (1/2 : ℂ) (1/4), |zagier m z| ≤ B := by
  let χ : ContDiffBump (1/2 : ℂ) := ⟨1/4,3/8,by norm_num,by norm_num⟩
  obtain ⟨⟨K,hK⟩,B,hB⟩ := localized_regular m χ (by norm_num [χ])
  refine ⟨⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩,B,?_⟩
  · intro z hz w hw
    simpa only [χ.one_of_mem_closedBall hz,χ.one_of_mem_closedBall hw,one_mul]
      using hK.dist_le_mul z w
  · intro z hz
    simpa only [χ.one_of_mem_closedBall hz,one_mul] using hB z

/-- Use the same radii for all weights and all places. -/
def periodBump {η : ℝ} (hη : 0 < η) : ContDiffBump (1/2 : ℂ) :=
  ⟨min η (1/8) / 4, min η (1/8) / 2, by positivity,
    by have : 0 < min η (1/8) := by positivity
       linarith⟩

theorem periodBump_radius {η : ℝ} (hη : 0 < η) :
    (periodBump hη).rOut < min η (1/8) := by
  have : 0 < min η (1/8) := by positivity
  change min η (1/8) / 2 < _
  linarith

theorem periodBump_regular {η : ℝ} (hη : 0 < η) (m : ℕ) :
    (∃ K, LipschitzWith K (fun z => periodBump hη z * zagier m z)) ∧
      ∃ B : ℝ, ∀ z, |periodBump hη z * zagier m z| ≤ B :=
  localized_regular _ _ ((periodBump_radius hη).trans_le
    ((min_le_right _ _).trans (by norm_num)))

end PeriodCriterion

#print axioms PeriodCriterion.polylog_analytic
#print axioms PeriodCriterion.correction_smooth
#print axioms PeriodCriterion.zagier_smooth
#print axioms PeriodCriterion.localized_smooth
#print axioms PeriodCriterion.localized_regular
#print axioms PeriodCriterion.zagier_regular
#print axioms PeriodCriterion.periodBump_radius
#print axioms PeriodCriterion.periodBump_regular
