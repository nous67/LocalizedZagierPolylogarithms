import SliceAnalyticChainPlaces
import SliceTopReal

/-!
# Local polynomial independence for the actual period rows

Near the midpoint the common cutoff equals one at every place. The
constant row is separated and the other rows are indexed by the
distinct, parity-compatible place and weight pairs. The resulting
conclusion concerns the full index of PeriodCriterion.archTest.
-/
noncomputable section
open NumberField PeriodCriterion MvPolynomial Filter
open SliceTop (Totals Face realTotals midpoint)
open scoped Classical Topology
namespace SlicePeriods
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem cutoff :
    ∀ᶠ y : Axis F → ℝ in 𝓝 midpoint, placeCutoff hη (args F y) = 1 := by
  have ht : ∀ᶠ y : Axis F → ℝ in 𝓝 midpoint,
      ∀ σ : InfinitePlace F, ‖args F y σ - 1/2‖ < min η (1/8)/4 := by
    apply eventually_all.mpr
    intro σ
    have hc : Continuous (fun y : Axis F → ℝ => ‖args F y σ - 1/2‖) :=
      (((continuous_apply _).comp SliceTop.split_continuous).sub continuous_const).norm
    have he : ‖args F midpoint σ - 1/2‖ < min η (1/8)/4 := by
      rw [args,SliceTop.split_midpoint,sub_self,norm_zero]
      positivity
    exact (hc.tendsto midpoint).eventually (gt_mem_nhds he)
  exact ht.mono fun y hy => placeCutoff_one hη (fun σ => (hy σ).le)

theorem independent (a b : Axis F → ℝ) (P : Index F i → Totals (Axis F) ℂ)
    (h : ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 midpoint,
      (∑ j, (archTest hη F i j (args F y) : ℂ) * eval (realTotals a b t y) (P j)) = 0) :
    ∀ j, P j = 0 := by
  suffices hh : P (.inl none) = 0 ∧ ∀ k, P (row F i k) = 0 by
    intro j
    rcases row_cases F i j with rfl|⟨k,rfl⟩
    · exact hh.1
    · exact hh.2 k
  apply SliceTop.local_independence (atPlace F i) (weight F i) (row_injective F i)
    (row_odd F i) a b (P (.inl none)) (fun k => P (row F i k))
  filter_upwards [h] with t ht
  filter_upwards [ht,cutoff F hη] with y hy hc
  rw [row_sum] at hy
  have he : archValue F i (.inl none) (args F y) = 1 := rfl
  simpa only [archTest,hc,one_mul,he,Complex.ofReal_one,row_value] using hy

/-- Evaluate the coefficient polynomials using real totals. -/
def totals (a b t y : Axis F → ℝ) (u : Axis F × Face) : ℝ :=
  SliceTop.faceValues a b t y u.2 u.1

omit [NumberField F] in
theorem eval_real (a b t y : Axis F → ℝ) (P : Totals (Axis F) ℝ) :
    eval (realTotals a b t y) (MvPolynomial.map Complex.ofRealHom P) =
      (eval (totals F a b t y) P : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp Complex.ofRealHom (totals F a b t y) P).symm

theorem independent_real (a b : Axis F → ℝ) (P : Index F i → Totals (Axis F) ℝ)
    (h : ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 midpoint,
      (∑ j, archTest hη F i j (args F y) * eval (totals F a b t y) (P j)) = 0) :
    ∀ j, P j = 0 := by
  have hm : ∀ j, MvPolynomial.map Complex.ofRealHom (P j) = 0 := by
    apply independent F i hη a b (fun j => MvPolynomial.map Complex.ofRealHom (P j))
    filter_upwards [h] with t ht
    filter_upwards [ht] with y hy
    simpa only [eval_real,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using
      congrArg Complex.ofReal hy
  intro j
  exact MvPolynomial.map_injective (f:=Complex.ofRealHom) Complex.ofReal_injective
    ((hm j).trans (map_zero _).symm)

end SlicePeriods
#print axioms SlicePeriods.cutoff
#print axioms SlicePeriods.independent
#print axioms SlicePeriods.independent_real
