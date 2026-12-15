import DirectBox

/-!
# A logarithmic chart with independent radial and angular widths

Multiplication by two keeps the angular cube inside the principal strip.
The radial width can then absorb any finite set of target log moduli.
-/
noncomputable section
open NumberField DirectBox Metric
open scoped Classical
namespace GoncharovBox
set_option maxHeartbeats 2500000
variable (F : Type) [Field F] [NumberField F]

def scale (R : ℝ) (hr : 0 < R) : Coord F ≃L[ℝ] Coord F :=
  let a := (LinearEquiv.smulOfNeZero ℝ ℝ R hr.ne').toContinuousLinearEquiv
  let b := (LinearEquiv.smulOfNeZero ℝ ℝ 2 (by norm_num)).toContinuousLinearEquiv
  (ContinuousLinearEquiv.piCongrRight (M := fun _ : RPlace F => ℝ)
    (N := fun _ => ℝ) (fun _ => a)).prodCongr
  (ContinuousLinearEquiv.piCongrRight (M := fun _ : CPlace F => ℝ × ℝ)
    (N := fun _ => ℝ × ℝ) (fun _ => a.prodCongr b))

omit [NumberField F] in
theorem scale_apply (R : ℝ) (hr : 0 < R) (x : Coord F) :
    scale F R hr x =
      (fun i => R * x.1 i, fun v => (R * (x.2 v).1, 2 * (x.2 v).2)) := rfl

omit [NumberField F] in
theorem scale_symm_apply (R : ℝ) (hr : 0 < R) (x : Coord F) :
    (scale F R hr).symm x =
      (fun i => R⁻¹ * x.1 i, fun v => (R⁻¹ * (x.2 v).1, 2⁻¹ * (x.2 v).2)) := rfl

theorem scale_source (R : ℝ) (hr : 0 < R) :
    Set.MapsTo (scale F R hr) (cube F) (localChart F).source := by
  intro x hx
  have hm : ‖x‖ ≤ 1 := by simpa only [cube,mem_closedBall,dist_zero_right] using hx
  rw [localChart,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source]
  refine ⟨⟨Set.mem_univ _,?_⟩,Set.mem_univ _⟩
  change combine F (scale F R hr x) ∈ (exponential F).source
  rw [exponential,OpenPartialHomeomorph.prod_source,OpenPartialHomeomorph.pi_source,
    OpenPartialHomeomorph.pi_source]
  refine ⟨Set.mem_univ_pi.mpr (fun _ => Set.mem_univ _),Set.mem_univ_pi.mpr ?_⟩
  intro v
  have hv : |(x.2 v).2| ≤ 1 := (norm_snd_le (x.2 v)).trans
    ((norm_le_pi_norm _ _).trans ((norm_snd_le x).trans hm))
  change 2 * (x.2 v).2 ∈ Set.Ioo (-Real.pi) Real.pi
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [Real.pi_gt_three]

theorem inverse_lt (R : ℝ) (hr : 0 < R) (x : Coord F) (hx : ‖x‖ ≤ R)
    (ha : ∀ v, |(x.2 v).2| ≤ Real.pi) : ‖(scale F R hr).symm x‖ < 2 := by
  have h (t : ℝ) (ht : ‖t‖ ≤ ‖x‖) : ‖R⁻¹ * t‖ < 2 := by
    rw [norm_mul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_lt_iff₀ hr]
    linarith
  rw [scale_symm_apply,Prod.norm_def,max_lt_iff]
  refine ⟨(pi_norm_lt_iff (by norm_num)).mpr fun i => ?_,
    (pi_norm_lt_iff (by norm_num)).mpr fun v => ?_⟩
  · exact h _ ((norm_le_pi_norm x.1 i).trans (norm_fst_le x))
  · rw [Prod.norm_def,max_lt_iff]
    refine ⟨h _ ((norm_fst_le (x.2 v)).trans
      ((norm_le_pi_norm x.2 v).trans (norm_snd_le x))),?_⟩
    change ‖(2:ℝ)⁻¹ * (x.2 v).2‖ < 2
    rw [norm_mul,norm_inv,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    linarith [Real.pi_lt_four,ha v]

theorem exists_scale {I : Type*} [Finite I] (z : I → Coord F)
    (hz : ∀ i v, |((z i).2 v).2| ≤ Real.pi) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ i, ‖(scale F R hr).symm (z i)‖ < 2 := by
  letI := Fintype.ofFinite I
  refine ⟨‖z‖ + 1,by positivity,fun i => inverse_lt F _ _ (z i) ?_ (hz i)⟩
  exact (norm_le_pi_norm z i).trans (le_add_of_nonneg_right zero_le_one)

end GoncharovBox
#print axioms GoncharovBox.scale
#print axioms GoncharovBox.scale_source
#print axioms GoncharovBox.inverse_lt
#print axioms GoncharovBox.exists_scale
