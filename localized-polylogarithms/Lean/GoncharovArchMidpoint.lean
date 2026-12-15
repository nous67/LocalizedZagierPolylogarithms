import GoncharovArchBasic
import GoncharovArchOps
import GoncharovSymmetry
import PeriodCriterion

/-!
# The dilogarithm defect at the midpoint

The five-term relation evaluates the defect at a transformed difference.
For x = 1/2 the transformation is inverted by y = (1+v)/(2+v).
At each place this tends to the midpoint as v tends to zero.
-/
open Filter NumberField GoncharovDilogr
open scoped Topology
namespace GoncharovArch
set_option maxHeartbeats 1800000

variable (F : Type) [Field F] {V : Type} [AddCommGroup V] (f : F → V)

theorem defect_diff (h : FiveRelation f) (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hxy : x ≠ y) :
    defect F f ((y-x)/(x*(1-y))) x = f y - f x := by
  have hX : 1-x ≠ 0 := sub_ne_zero.mpr hx'.symm
  have hY : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  have e₁ : 1 + (y-x)/(x*(1-y))*x = (1-x)/(1-y) := by
    field_simp
    ring
  have e₂ : 1 + (y-x)/(x*(1-y)) = (y/x) * ((1-x)/(1-y)) := by
    field_simp
    ring
  rw [defect,e₁,e₂,mul_div_cancel_right₀ _ (div_ne_zero hX hY)]
  apply sub_eq_zero.mp
  calc
    _ = f x - f y + f (y/x) - f (y/x * ((1-x)/(1-y))) + f ((1-x)/(1-y)) := by abel
    _ = 0 := h x y hx hx' hy hy' hxy

variable [NumberField F] (η : ℝ) (hη : 0 < η)
    (h : FiveRelation f) (h₁ : f 1 = 0) (hz : ∀ x, PeriodCriterion.region F η x → f x = 0)

include hη in
private theorem eventual_mid {J : Type} (l : Filter J) (v : J → F)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0)) :
    ∀ᶠ i in l, PeriodCriterion.region F η ((1+v i)/(2+v i)) := by
  apply eventually_all.mpr
  intro σ
  have ht : Tendsto (fun i => σ.embedding (v i)) l (𝓝 0) := tendsto_pi_nhds.mp hv σ
  have ht' : Tendsto (fun i => ((1:ℂ)+σ.embedding (v i))/(2+σ.embedding (v i)))
      l (𝓝 (1/2)) := by
    simpa only [add_zero] using
      (ht.const_add 1).div (ht.const_add 2) (by norm_num : (2:ℂ)+0 ≠ 0)
  filter_upwards [ht'.eventually (Metric.ball_mem_nhds _ (lt_min hη (by norm_num : (0:ℝ) < 1/4)))]
    with i hi
  simpa only [Metric.mem_ball,dist_eq_norm,map_div₀,map_add,map_one,map_ofNat] using hi

include hη h h₁ hz in
theorem midpoint_defect {J : Type} (l : Filter J) (v : J → F)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0)) :
    ∀ᶠ i in l, defect F f (v i) (1/2) = 0 := by
  have hx : f (1/2) = 0 := hz _ (fun σ => by
    simp only [map_div₀,map_one,map_ofNat,sub_self,norm_zero]
    exact lt_min hη (by norm_num))
  filter_upwards [eventual_mid F η hη l v hv] with i hi
  by_cases hv0 : v i = 0
  · simp [hv0,defect,h₁]
  let y := (1+v i)/(2+v i)
  have fy : f y = 0 := hz y hi
  obtain ⟨σ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hs : ‖σ.embedding y - 1/2‖ < 1/4 := (hi σ).trans_le (min_le_right _ _)
  have hy : y ≠ 0 := by
    intro he
    rw [he,map_zero] at hs
    norm_num at hs
  have hy' : y ≠ 1 := by
    intro he
    rw [he,map_one,show (1:ℂ)-1/2 = 1/2 by norm_num] at hs
    norm_num at hs
  have hd : 2+v i ≠ 0 := by
    intro he
    exact hy (by simp [y,he])
  have he : y * (2+v i) = 1+v i := div_mul_cancel₀ _ hd
  have hw : (y-1/2)/(1/2*(1-y)) = v i := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (1:F)/2 ≠ 0) (sub_ne_zero.mpr hy'.symm))).mpr
    linear_combination he / 2
  have hxy : (1:F)/2 ≠ y := by
    intro hxy
    rw [← hxy,sub_self,zero_div] at hw
    exact hv0 hw.symm
  rw [← hw,defect_diff F f h _ _ (by norm_num) (by norm_num) hy hy' hxy,fy,hx,sub_zero]

end GoncharovArch
#print axioms GoncharovArch.defect_diff
#print axioms GoncharovArch.midpoint_defect
