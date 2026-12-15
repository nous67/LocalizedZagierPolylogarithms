import SliceTranslateLinear
import DirectRatio

/-!
# Zero logarithmic totals preserve all ratio observables

At real and complex places alike, the product of the local coordinates
depends only on the sum of the logs in that group. The identity is global
in the logarithmic variables.
-/
noncomputable section
open NumberField Finset DirectBox SliceShift
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type} [Fintype C] {N : ℕ}

omit [Fintype C] in
theorem place_prod_logs (v : InfinitePlace F) (A : Finset C) (x : C → Coord F) :
    (∏ i ∈ A, placeValue F v (TileApprox.chart F (expAll F x i))) =
      placeValue F v (TileApprox.chart F (localChart F (∑ i ∈ A, x i))) := by
  rw [exp_sum F A]
  unfold expAll placeValue
  by_cases h : v.IsReal
  · simp only [dif_pos h,Prod.fst_prod,prod_apply,Complex.ofReal_prod]
  · simp only [dif_neg h,Prod.snd_prod,prod_apply]

theorem ratio_shift (G : Groups C (4*N+2)) (S : Finset C) (x : C → Coord F)
    (t : shifts G S (Coord F)) :
    G.ratio F (expAll F (x - t.val)) = G.ratio F (expAll F x) := by
  funext v
  obtain ⟨_,ha,_,hc⟩ := t.property
  simp only [ratio,place_prod_logs,Pi.sub_apply,sum_sub_distrib,ha,hc,sub_zero]

theorem ratio_exp_continuous (G : Groups C (4*N+2)) :
    Continuous (G.ratio F ∘ expAll F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine (G.smooth_ratio (expAll F x) ?_).continuousAt.comp (expAll_continuous F).continuousAt
  intro i _ v
  rw [expAll,chart_box]
  rcases v.isReal_or_isComplex with hr|hc
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hr]
    exact norm_ne_zero_iff.mpr (Real.exp_pos _).ne'
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hc]
    exact norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.ratio_shift
#print axioms DirectLabels.Groups.ratio_exp_continuous
