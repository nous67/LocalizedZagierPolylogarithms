import ZagierGlobalValues
import PeriodRegularityDeriv

/-!
# Continuity and uniqueness of the global corrected period

For weights at least two the top series converges uniformly on the closed
disk. The term of order one is multiplied by a positive power of log |z|,
so its value on the unit circle can be computed using the logarithm of
1 - z off the point 1. This gives continuity across the circle by inversion.
The radial limit then determines the values of any continuous extension
satisfying the same inversion identity. No continuation of the separate
polylogarithms is assumed.
-/

noncomputable section
open Filter PeriodCriterion
open scoped Topology
namespace ZagierIntegral

/-- The absolute majorant at 1 works on the whole closed disk. -/
theorem polylog_continuous_closed {k : ℕ} (hk : 1 < k) :
    ContinuousOn (polylog k) {z : ℂ | ‖z‖ ≤ 1} := by
  refine continuousOn_tsum (f := fun n z => term k z n) ?_
    (unit_summable hk (norm_one (α := ℂ))) ?_
  · intro n
    unfold term
    fun_prop
  intro n z hz
  change ‖z‖ ≤ 1 at hz
  simp only [term,norm_div,norm_pow,norm_one,one_pow]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

private theorem slit_of_closed {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.one_re,
    Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero]
  by_cases hi : z.im = 0
  · left
    exact sub_pos.mpr (lt_of_le_of_ne ((Complex.re_le_norm z).trans hz)
      (fun h => h1 (Complex.ext h hi)))
  · exact Or.inr hi

/-- At order one, the Bernoulli multiplier vanishes on the circle. -/
theorem corrected_continuous_closed {m : ℕ} (hm : 1 < m) :
    ContinuousOn (zagier m) ({z : ℂ | z ≠ 0 ∧ z ≠ 1} ∩ {z | ‖z‖ ≤ 1}) := by
  let D := {z : ℂ | z ≠ 0 ∧ z ≠ 1} ∩ {z | ‖z‖ ≤ 1}
  have hs : ContinuousOn (fun z : ℂ =>
      ∑ j ∈ Finset.range m, (correction j z : ℂ) * polylog (m-j) z) D := by
    apply continuousOn_finset_sum
    intro j hj
    have hcorr : ContinuousOn (fun z : ℂ => (correction j z : ℂ)) D :=
      Complex.continuous_ofReal.comp_continuousOn' (fun _ hz =>
        (correction_smooth j hz.1.1).continuousAt.continuousWithinAt)
    have hjm := Finset.mem_range.mp hj
    by_cases he : m-j = 1
    · have hlog : ContinuousOn (fun z : ℂ => -Complex.log (1-z)) D :=
        ((continuousOn_const.sub continuousOn_id).clog
          (fun _ hz => slit_of_closed hz.2 hz.1.2)).neg
      apply (hcorr.mul hlog).congr
      intro z hz
      change (correction j z : ℂ) * polylog (m-j) z = _
      rcases (show ‖z‖ ≤ 1 from hz.2).eq_or_lt with h|h
      · have hne : j ≠ 0 := by omega
        simp [correction_eq,h,zero_pow hne]
      · rw [he,polylog_one h]
    · exact hcorr.mul ((polylog_continuous_closed (show 1 < m-j by omega)).mono
        Set.inter_subset_right)
  unfold zagier component
  by_cases he : Even m
  · simp only [if_pos he]
    exact Complex.continuous_im.comp_continuousOn' hs
  · simp only [if_neg he]
    exact Complex.continuous_re.comp_continuousOn' hs

/-- The two definitions coincide along their shared boundary. -/
theorem globalPeriod_continuous {m : ℕ} (hm : 1 < m) :
    ContinuousOn (globalPeriod m) {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  unfold globalPeriod
  refine ContinuousOn.if (f := zagier m) (g := fun z => (-1 : ℝ)^(m+1) * zagier m z⁻¹)
    (p := fun z : ℂ => ‖z‖ ≤ 1) ?_ ?_ ?_
  · intro z hz
    have hn : ‖z‖ = 1 := frontier_le_subset_eq continuous_norm continuous_const hz.2
    have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv,hn,inv_one]
    simpa only [globalPeriod_closed m hn.le,globalPeriod_closed m hi] using
      globalPeriod_inversion m z
  · rw [(isClosed_le continuous_norm continuous_const).closure_eq]
    exact corrected_continuous_closed hm
  · refine continuousOn_const.mul ((corrected_continuous_closed hm).comp'
      (continuousOn_id.inv₀ fun _ hx => hx.1.1) ?_)
    intro z hz
    have hn : 1 ≤ ‖z‖ := by
      apply closure_lt_subset_le continuous_const continuous_norm
      simpa only [not_le] using hz.2
    refine ⟨⟨inv_ne_zero hz.1.1,mt inv_eq_one.mp hz.1.2⟩,?_⟩
    change ‖z⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hn

private theorem radial_small {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * z ≠ 0 ∧ ‖(r : ℂ) * z‖ < 1 := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr,self_mem_nhdsWithin] with r hr hr'
  have hn : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hz,mul_one]
  exact ⟨norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖(r : ℂ) * z‖),hn.trans_lt hr'⟩

private theorem tendsto_radial {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1)
    {f : ℂ → ℝ} (hc : ContinuousOn f {z | z ≠ 0 ∧ z ≠ 1}) :
    Tendsto (fun r : ℝ => f ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (f z)) := by
  have h0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  refine (hc z ⟨h0,h1⟩).tendsto.comp
    (f := fun r : ℝ => (r : ℂ) * z) (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have hcont : Continuous (fun r : ℝ => (r : ℂ) * z) := by fun_prop
    simpa only [Complex.ofReal_one,one_mul] using
      ((hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
  · filter_upwards [radial_small hz] with r hr
    refine ⟨hr.1,fun he => ?_⟩
    exact hr.2.ne ((congrArg norm he).trans norm_one)

/-- Approaching any point of the circle other than 1 from within the
disk recovers exactly the value of the absolutely convergent top series. -/
theorem globalPeriod_radial {m : ℕ} (hm : 1 < m) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Tendsto (fun r : ℝ => zagier m ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (globalPeriod m z)) := by
  apply (tendsto_radial hz h1 (globalPeriod_continuous hm)).congr'
  filter_upwards [radial_small hz] with r hr
  exact globalPeriod_closed m hr.2.le

/-- The corrected series and inversion characterize the continuous
single-valued period on the twice-punctured plane. -/
theorem globalPeriod_unique {m : ℕ} (hm : 1 < m) {f : ℂ → ℝ}
    (hc : ContinuousOn f {z | z ≠ 0 ∧ z ≠ 1})
    (hd : ∀ z, z ≠ 0 → ‖z‖ < 1 → f z = zagier m z)
    (hi : ∀ z, z ≠ 0 → z ≠ 1 → f z = (-1 : ℝ)^(m+1) * f z⁻¹)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : globalPeriod m z = f z := by
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · exact (globalPeriod_closed m h.le).trans (hd z h0 h).symm
  · refine tendsto_nhds_unique (globalPeriod_radial hm h h1)
      ((tendsto_radial h h1 hc).congr' ?_)
    filter_upwards [radial_small h] with r hr
    exact hd _ hr.1 hr.2
  · have hinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    rw [globalPeriod_outside m h,hi z h0 h1,hd z⁻¹ (inv_ne_zero h0) hinv]

/-- The comparison applies simultaneously to every embedding used by a
nondegenerate symbol, including embeddings whose values lie on the circle. -/
theorem globalValues_unique (F : Type) [Field F] (j : ℕ) {f : ℂ → ℝ}
    (hc : ContinuousOn f {z | z ≠ 0 ∧ z ≠ 1})
    (hd : ∀ z, z ≠ 0 → ‖z‖ < 1 → f z = zagier (j+2) z)
    (hi : ∀ z, z ≠ 0 → z ≠ 1 → f z = (-1 : ℝ)^(j+2+1) * f z⁻¹)
    {a : F} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    globalValues F j a = fun σ => f (σ.val.embedding a) := by
  funext σ
  apply globalPeriod_unique (show 1 < j+2 by omega) hc hd hi
  · exact (map_ne_zero σ.val.embedding).mpr h0
  · exact fun h => h1 (σ.val.embedding.injective (h.trans (map_one σ.val.embedding).symm))

end ZagierIntegral
#print axioms ZagierIntegral.polylog_continuous_closed
#print axioms ZagierIntegral.corrected_continuous_closed
#print axioms ZagierIntegral.globalPeriod_continuous
#print axioms ZagierIntegral.globalPeriod_radial
#print axioms ZagierIntegral.globalPeriod_unique
#print axioms ZagierIntegral.globalValues_unique
