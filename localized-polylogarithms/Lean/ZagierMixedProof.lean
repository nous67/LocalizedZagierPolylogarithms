import ZagierAnalytic
import ZagierMixed

/-! The previous open condition itself follows by choosing a narrower
common cutoff inside its observation window. -/
noncomputable section
open NumberField Finset PeriodCriterion FiniteANOVA
open scoped Classical
namespace ZagierComparison
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 650
set_option maxRecDepth 4400
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ}

theorem mixed_supports (hη : 0 < η) : MixedSupports F i η := by
  intro k e he u hu hf ε hε hs C inst s g hl hn _ hg hq
  have hr : 0 < min η (1/8) / 4 := by positivity
  refine smooth_independence F i hr e he.le u hu hf ε hε hs C s g hl hn hg ?_
  intro z hz heq
  let x := (G i).ratio F (fill (boxes F i) e u z)
  by_cases hc : placeCutoff hr x = 0
  · apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_left (mul_eq_zero_of_left hc _) _
  have hv := hq z hz heq x rfl (fun σ => (placeCutoff_ne hr hc σ).trans_le (min_le_left _ _))
  have h := congrArg (fun a : ℝ => placeCutoff hr x * a) hv
  dsimp only at h
  rw [mul_zero,Finset.mul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  exact mul_assoc _ _ _

end ZagierComparison
#print axioms ZagierComparison.mixed_supports
