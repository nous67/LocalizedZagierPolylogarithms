import ZagierMain
import SliceAnalyticChainFixed
import SliceAnalyticChainTests

/-!
# A common set of at most N active and frozen labels

Fix those labels and vary the ratio on an open neighborhood. The local
period theorem forces all coefficients to vanish pointwise. In this
case we do not need any smoothness of the functions on the labels.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric PeriodCriterion
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceMollify FiniteANOVA
open scoped Classical Topology ContDiff
namespace ZagierComparison
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem constant_rows (c : PeriodCriterion.Index F i → ℝ)
    (h : ∀ᶠ y in 𝓝 SliceTop.midpoint, (∑ j, archTest hη F i j (SlicePeriods.args F y) * c j) = 0) :
    ∀ j, c j = 0 := by
  have hh := SlicePeriods.independent_real F i hη 0 0 (fun j => MvPolynomial.C (c j)) (by
    filter_upwards with t
    simpa only [MvPolynomial.eval_C] using h)
  intro j
  simpa only [MvPolynomial.eval_C,map_zero] using congrArg (MvPolynomial.eval (fun _ => (0:ℝ))) (hh j)

variable {k : ℕ} {e : Fin k ↪ Labels i}
    {u : FreeBox (boxes F i) e → ∀ j, ↥((boxes F i).Z j)}
    (hu : ∀ z l, u z (e l) = z l) (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l)
    (T : Finset (Labels i)) (hs : fixedSet e ⊆ T) (hT : T.card ≤ i+2)
    {ε : ℝ} (hε : ε < 1/6)

include hu hf hs hT hε in
theorem realize_common (z : FreeBox (boxes F i) e) (hz : freeLog z ∈ ball 0 (1-ε)) :
    ∀ᶠ y in 𝓝 SliceTop.midpoint, ∃ w : FreeBox (boxes F i) e,
      freeLog w ∈ ball 0 (1-ε) ∧ (∀ l, e l ∈ T → freeLog w l = freeLog z l) ∧
      (G i).fullEquation (Midpoint.coeff F) (fill (boxes F i) e u w) = 0 ∧
      (G i).ratio F (fill (boxes F i) e u w) = SlicePeriods.args F y := by
  let P := boxes F i
  have hZ : P.Z = fun _ => box F := (boxes_spec F i).1
  let v := fullLog P e u z
  have hv (j) : v j ∈ cube F := logs_mem F ((congrFun hZ j) ▸ (u z j).property)
  have H := SlicePeriods.realize F (G i) T hT v (fun j _ => hv j)
  filter_upwards [H.self_of_nhds] with y hy
  obtain ⟨x,hx,hn,_,_,_,he,hr⟩ := hy
  have hx' (l) : x l ∈ cube F := by
    by_cases h : l ∈ T
    · rw [hx l h]
      exact hv l
    · exact mem_closedBall_zero_iff.mpr ((hn l h).trans (by norm_num))
  let w : FreeBox P e := fun l => ⟨localChart F (x (e l)),by
    rw [hZ]
    exact ⟨_,hx' _,rfl⟩⟩
  have hw (l) : freeLog w l = x (e l) := logs_chart F (hx' _)
  have ha (l) (hl : e l ∈ T) : freeLog w l = freeLog z l := by
    rw [hw,hx _ hl]
    exact fullLog_free hu z l
  have hfill : fill P e u w = expAll F x := by
    funext j
    by_cases hj : j ∈ univ.map e
    · obtain ⟨l,_,rfl⟩ := mem_map.mp hj
      rw [FiniteANOVA.fill,hu]
      rfl
    · have ht : j ∈ fixedSet e := mem_sdiff.mpr ⟨mem_univ _,hj⟩
      rw [FiniteANOVA.fill,hf j ht w z]
      change (u z j).val = localChart F (x j)
      rw [hx j (hs ht)]
      exact (chart_logs F ((congrFun hZ j) ▸ (u z j).property)).symm
  refine ⟨w,?_,ha,by rw [hfill]; exact he,by rw [hfill]; exact hr⟩
  rw [mem_ball_zero_iff,pi_norm_lt_iff (by linarith : 0 < 1-ε)] at hz ⊢
  intro l
  by_cases hl : e l ∈ T
  · rw [ha l hl]
    exact hz l
  · rw [hw]
    exact (hn _ hl).trans_lt (by linarith)

include hu hf hs hT hε in
theorem common_support (f : PeriodCriterion.Index F i → FreeBox (boxes F i) e → ℝ)
    (hdep : ∀ j z w, (∀ l, e l ∈ T → freeLog z l = freeLog w l) → f j z = f j w)
    (hq : ∀ w, freeLog w ∈ ball 0 (1-ε) →
      (G i).fullEquation (Midpoint.coeff F) (fill (boxes F i) e u w) = 0 →
      (∑ j, obs F i hη (fill (boxes F i) e u w) j * f j w) = 0)
    (z : FreeBox (boxes F i) e) (hz : freeLog z ∈ ball 0 (1-ε)) :
    ∀ j, f j z = 0 := by
  apply constant_rows F i hη (fun j => f j z)
  filter_upwards [realize_common F i hu hf T hs hT hε z hz] with y hy
  obtain ⟨w,hw,ha,he,hr⟩ := hy
  have hh := hq w hw he
  simp only [obs,hr,fun j => hdep j w z ha] at hh
  exact hh

end ZagierComparison
#print axioms ZagierComparison.constant_rows
#print axioms ZagierComparison.realize_common
#print axioms ZagierComparison.common_support
