import KroneckerBounds

/-! Local continuity and rapid decay of the lattice theta function. -/
noncomputable section
open Filter Real Asymptotics Topology MeasureTheory Set
namespace HigherKronecker.Analytic.Binary
set_option maxHeartbeats 1600000

variable {b c t δ : ℝ} {u : ℝ}

theorem majorize (hc : 0 < c) (h : ∀ l, c * normSq l ≤ π * form b u l)
    (hδ : 0 < δ) (ht : δ ≤ t) (l : Lattice) :
    ‖term b u t l‖ ≤ exp (-(δ*c)*normSq l) := by
  rw [norm_term,exp_le_exp]
  have e := mul_le_mul_of_nonneg_left (h l) (hδ.le.trans ht)
  have e' := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ c * normSq l by unfold normSq; positivity)
  linarith

theorem summable_term (hb : 0 < b) (u : ℝ) (ht : 0 < t) :
    Summable (term b u t) := by
  obtain ⟨c,hc,h⟩ := coercive hb u
  exact Summable.of_norm_bounded (summable_majorant (mul_pos ht hc)) (majorize hc h ht le_rfl)

theorem continuous_theta (hb : 0 < b) (u : ℝ) : ContinuousOn (theta b u) (Ioi 0) := by
  obtain ⟨c,hc,h⟩ := coercive hb u
  intro t ht
  have ht' : 0 < t := ht
  have hh : ContinuousOn (theta b u) (Ici (t/2)) := by
    apply continuousOn_tsum (f := fun l t => term b u t l) _
      (summable_majorant (mul_pos (half_pos ht') hc)) (fun l _ hx => majorize hc h (half_pos ht') hx l)
    intro l
    unfold term
    fun_prop
  exact (hh.continuousAt (Ici_mem_nhds (half_lt_self ht'))).continuousWithinAt

theorem exp_decay (hc : 0 < c) (h : ∀ l, c * normSq l ≤ π * form b u l)
    (ht : 1 ≤ t) (l : Lattice) (hl : l ≠ 0) :
    ‖term b u t l‖ ≤ exp (-(c/2)*normSq l) * exp (-(c/2)*t) := by
  rw [norm_term,← exp_add,exp_le_exp]
  have e := mul_le_mul_of_nonneg_left (h l) (zero_le_one.trans ht)
  have f := mul_le_mul_of_nonneg_left (gap l hl) (show 0 ≤ c*t by positivity)
  have g := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ c * normSq l by unfold normSq; positivity)
  linarith

theorem rapid_theta (hb : 0 < b) (u r : ℝ) :
    (fun t => theta b u t - 1) =O[atTop] (fun t : ℝ => t ^ r) := by
  obtain ⟨c,hc,h⟩ := coercive hb u
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) r).isBigO
  let g := fun l : Lattice => exp (-(c/2) * normSq l)
  refine IsBigO.of_bound (∑' l, g l) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  let f := fun l : Lattice => if l = 0 then (0:ℂ) else term b u t l
  have e : theta b u t - 1 = ∑' l, f l := by
    rw [theta,(summable_term hb u (zero_lt_one.trans_le ht)).tsum_eq_add_tsum_ite 0]
    have h₀ : term b u t 0 = 1 := by simp [term,form]
    rw [h₀,add_sub_cancel_left]
  have hle (l : Lattice) : ‖f l‖ ≤ g l * exp (-(c/2)*t) := by
    by_cases hz : l = 0
    · rw [show f l = 0 by simp [f,hz],norm_zero]; unfold g; positivity
    · rw [show f l = term b u t l by simp [f,hz]]
      exact exp_decay hc h ht l hz
  have hs := (summable_majorant (half_pos hc)).mul_right (exp (-(c/2)*t))
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  rw [e,Real.norm_eq_abs,abs_of_pos (exp_pos _),← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hle hs)

end HigherKronecker.Analytic.Binary
#print axioms HigherKronecker.Analytic.Binary.continuous_theta
#print axioms HigherKronecker.Analytic.Binary.rapid_theta
