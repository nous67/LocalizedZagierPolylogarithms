import SliceTopSplit

/-!
# Analytic uniqueness on the real form

For a complex vector z near a real vector x, restrict the function to
Re z + s Im z on the complex disc |s| < 2. Its values vanish on the
real interval by hypothesis. Apply the identity theorem at s = i.
The same argument applies in the paired coordinates by a linear change.
-/
noncomputable section
open Filter Metric
open scoped Classical Topology
namespace SliceTop
set_option maxHeartbeats 2100000

variable {J R B : Type*} [Fintype R] [Fintype B]

def line (z : J → ℂ) (s : ℂ) : J → ℂ :=
  (fun i => ((z i).re : ℂ)) + s • (fun i => ((z i).im : ℂ))

theorem line_at_I (z : J → ℂ) : line z Complex.I = z := by
  funext i
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm,Complex.re_add_im]

theorem line_real (z : J → ℂ) (s : ℝ) :
    line z s = fun i => (((z i).re + s * (z i).im : ℝ) : ℂ) := by
  funext i
  simp [line]

variable [Fintype J]

theorem analytic_line (z : J → ℂ) (s : ℂ) : AnalyticAt ℂ (line z) s :=
  (analyticAt_const (v := fun i => ((z i).re : ℂ))).add
    (analyticAt_id.smul (analyticAt_const (v := fun i => ((z i).im : ℂ))))

theorem line_near {x : J → ℝ} {z : J → ℂ} {r : ℝ} (hr : 0 < r)
    (hz : dist z (fun i => (x i : ℂ)) < r/3) {s : ℂ} (hs : s ∈ ball (0:ℂ) 2) :
    dist (line z s) (fun i => (x i : ℂ)) < r := by
  rw [mem_ball,dist_zero_right] at hs
  rw [dist_pi_lt_iff hr]
  intro i
  have hi := (dist_pi_lt_iff (by positivity : 0 < r/3)).mp hz i
  rw [dist_eq_norm] at hi ⊢
  have h1 := (Complex.abs_re_le_norm _).trans_lt hi
  have h2 := (Complex.abs_im_le_norm _).trans_lt hi
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at h1 h2
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_sub_right_comm]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  have hmul := mul_le_mul_of_nonneg_right hs.le (abs_nonneg (z i).im)
  linarith

theorem unique_disc {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 2))
    (h : ∀ s : ℝ, |s| < 2 → f s = 0) : f Complex.I = 0 := by
  have hz : (0:ℂ) ∈ closure ({s | f s = 0} \ {(0:ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t := min (ε/2) 1
    have ht : 0 < t := by unfold t; positivity
    have hlt : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht2 : |t| < 2 := by
      rw [abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨t,⟨h t ht2,?_⟩,?_⟩
    · exact fun e => ht.ne' (Complex.ofReal_eq_zero.mp e)
    · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      exact hlt
  exact hf.eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) hz
    (show Complex.I ∈ ball (0:ℂ) 2 by simp)

theorem unique_real {f : (J → ℂ) → ℂ} {x : J → ℝ}
    (hf : AnalyticAt ℂ f (fun i => (x i : ℂ)))
    (h : ∀ᶠ y in 𝓝 x, f (fun i => (y i : ℂ)) = 0) :
    ∀ᶠ z in 𝓝 (fun i => (x i : ℂ)), f z = 0 := by
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r/3,by positivity,?_⟩
  intro z hz
  have hf' : AnalyticOnNhd ℂ (f ∘ line z) (ball (0:ℂ) 2) := by
    intro s hs
    exact (ha' ((line_near hr hz hs).trans_le (min_le_left _ _))).comp (analytic_line z s)
  have h' (s : ℝ) (hs : |s| < 2) : (f ∘ line z) s = 0 := by
    have hsc : (s:ℂ) ∈ ball (0:ℂ) 2 := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact hs
    have ht := (line_near hr hz hsc).trans_le (min_le_right _ _)
    rw [line_real,dist_pi_lt_iff hb] at ht
    rw [Function.comp_apply,line_real]
    apply hb'
    rw [dist_pi_lt_iff hb]
    intro i
    simpa only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] using ht i
  simpa [line_at_I] using unique_disc hf' h'

theorem unique_split {f : (Axis R B → ℂ) → ℂ} {x : Axis R B → ℝ}
    (hf : AnalyticAt ℂ f (splitTotal x))
    (h : ∀ᶠ y in 𝓝 x, f (splitTotal y) = 0) :
    ∀ᶠ z in 𝓝 (splitTotal x), f z = 0 := by
  rw [← splitComplex_ofReal] at hf ⊢
  rw [← splitComplex.map_nhds_eq,Filter.eventually_map]
  exact unique_real (hf.comp ((splitComplex (R := R) (B := B)).analyticAt (fun i => (x i : ℂ)))) h

theorem unique_split_on {f : (Axis R B → ℂ) → ℂ} {x : Axis R B → ℝ}
    {U : Set (Axis R B → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    (hc : IsPreconnected U) (hx : splitTotal x ∈ U)
    (h : ∀ᶠ y in 𝓝 x, f (splitTotal y) = 0) : ∀ z ∈ U, f z = 0 := by
  intro z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx
    (unique_split (hf _ hx) h) hz

end SliceTop
#print axioms SliceTop.unique_disc
#print axioms SliceTop.unique_real
#print axioms SliceTop.unique_split
#print axioms SliceTop.unique_split_on
