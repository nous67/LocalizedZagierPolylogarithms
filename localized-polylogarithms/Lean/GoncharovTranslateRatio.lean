import GoncharovFree
import SliceTranslateRatio

/-!
# Invariance of the scaled argument under logarithmic shifts
-/
noncomputable section
open NumberField Finset SliceShift MainData DirectLabels DirectLabels.Groups
open DirectBox (Coord)
open scoped Classical
namespace GoncharovBox
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 4100

variable {F : Type} [Field F] [NumberField F] {C : Type} [Fintype C] {N : ℕ}
    (R : ℝ) (hr : 0 < R) (G : Groups C (4*N+2)) (d : Coeff F)

theorem coeffRatio_shift (S : Finset C) (x : C → Coord F) (t : shifts G S (Coord F)) :
    G.coeffRatio d (expAll F R hr (x - t.val)) = G.coeffRatio d (expAll F R hr x) := by
  have h (A : Finset C) (ha : ∑ i ∈ A, t.val i = 0) (v : InfinitePlace F) :
      (∏ i ∈ A, placeValue F v (TileApprox.chart F (expAll F R hr (x-t.val) i))) =
        ∏ i ∈ A, placeValue F v (TileApprox.chart F (expAll F R hr x i)) := by
    change (∏ i ∈ A, placeValue F v (TileApprox.chart F
      (DirectBox.expAll F (fun j => scale F R hr ((x-t.val) j)) i))) =
      ∏ i ∈ A, placeValue F v (TileApprox.chart F
        (DirectBox.expAll F (fun j => scale F R hr (x j)) i))
    rw [place_prod_logs,place_prod_logs,← map_sum,← map_sum]
    simp only [Pi.sub_apply,sum_sub_distrib,ha,sub_zero]
  obtain ⟨_,ha,_,hc⟩ := t.property
  funext v
  rw [coeffRatio,coeffRatio,ratio,ratio,h G.a ha,h G.c hc]

theorem coeffRatio_exp_continuous :
    Continuous (G.coeffRatio d ∘ expAll F R hr) := by
  have hc : Continuous (G.ratio F ∘ expAll F R hr) :=
    G.ratio_exp_continuous.comp (show Continuous (fun x : C → Coord F =>
      fun i => scale F R hr (x i)) from continuous_pi fun i =>
        (scale F R hr).continuous.comp (continuous_apply i))
  apply continuous_pi
  intro v
  exact ((continuous_apply v).comp hc).mul
    (continuous_const (y:=v.embedding (2 * (d.a:F) / -(d.c:F))))

end GoncharovBox
#print axioms GoncharovBox.coeffRatio_shift
#print axioms GoncharovBox.coeffRatio_exp_continuous

