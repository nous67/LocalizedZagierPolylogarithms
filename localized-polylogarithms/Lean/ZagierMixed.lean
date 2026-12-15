import ZagierCommon

/-!
# Reduction to smooth sums using more than one small support

Only collections whose combined supports and frozen coordinates exceed
the label budget can occur in the remaining independence hypothesis.
-/
noncomputable section
open NumberField Finset MeasureTheory WeightFive.FourierCount Metric PeriodCriterion
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceMollify FiniteANOVA
open scoped Classical Topology ContDiff
namespace ZagierComparison
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 510
set_option maxRecDepth 3800

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

def MixedSupports (η : ℝ) : Prop :=
  let P := boxes F i
  ∀ {k : ℕ} (e : Fin k ↪ Labels i), (fixedSet e).card < i+2 →
  ∀ (u : FreeBox P e → ∀ l, ↥(P.Z l)), (∀ z l, u z (e l) = z l) →
    (∀ l ∈ fixedSet e, ∀ z y, u z l = u y l) →
  ∀ ε : ℝ, 0 < ε → ε < 1/6 →
  ∀ (C : PeriodCriterion.Index F i → Type) [∀ j, Fintype (C j)]
    (s : ∀ j, C j → Finset (Labels i)) (g : ∀ j c, (Active e (s j c) → Coord F) → ℝ),
    (∀ j c, fixedSet e ⊆ s j c) → (∀ j c, (s j c).card ≤ i+2) →
    (¬ ∃ T : Finset (Labels i), fixedSet e ⊆ T ∧ T.card ≤ i+2 ∧ ∀ j c, s j c ⊆ T) →
    (∀ j c, ContDiffOn ℝ ∞ (g j c) (ball 0 (1-ε))) →
    (∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) →
      (G i).fullEquation (Midpoint.coeff F) (fill P e u z) = 0 →
      ∀ x : InfinitePlace F → ℂ, x = (G i).ratio F (fill P e u z) →
      (∀ σ, ‖x σ - 1/2‖ < min η (1/8) / 4) →
      (∑ j, archValue F i j x * ∑ c, g j c (fun l => freeLog z l.val)) = 0) →
    ∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) →
      ∀ j, (∑ c, g j c (fun l => freeLog z l.val)) = 0


theorem common_sum {k : ℕ} (e : Fin k ↪ Labels i)
    (u : FreeBox (boxes F i) e → ∀ j, ↥((boxes F i).Z j))
    (hu : ∀ z l, u z (e l) = z l) (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l)
    {ε : ℝ} (hε : ε < 1/6)
    (C : PeriodCriterion.Index F i → Type) [∀ j, Fintype (C j)]
    (s : ∀ j, C j → Finset (Labels i)) (g : ∀ j c, (Active e (s j c) → Coord F) → ℝ)
    (hc : ∃ T : Finset (Labels i), fixedSet e ⊆ T ∧ T.card ≤ i+2 ∧ ∀ j c, s j c ⊆ T)
    (hq : ∀ w, freeLog w ∈ ball 0 (1-ε) →
      (G i).fullEquation (Midpoint.coeff F) (fill (boxes F i) e u w) = 0 →
      (∑ j, obs F i hη (fill (boxes F i) e u w) j * ∑ c, g j c (fun l => freeLog w l.val)) = 0) :
    ∀ z : FreeBox (boxes F i) e, freeLog z ∈ ball 0 (1-ε) →
      ∀ j, (∑ c, g j c (fun l => freeLog z l.val)) = 0 := by
  obtain ⟨T,hfT,hcT,hsub⟩ := hc
  refine common_support F i hη hu hf T hfT hcT hε
    (fun j z => ∑ c, g j c (fun l => freeLog z l.val)) ?_ hq
  intro j z w h
  exact Finset.sum_congr rfl fun c _ =>
    congrArg (g j c) (funext fun l => h l.val (hsub j c l.property))

theorem terminal_slice {k : ℕ} (e : Fin k ↪ Labels i) (he : (fixedSet e).card = i+2)
    (u : FreeBox (boxes F i) e → ∀ j, ↥((boxes F i).Z j))
    (hu : ∀ z l, u z (e l) = z l) (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l) :
    SmoothSlice (boxes F i) (G i) e u (archTest hη F i) := by
  intro ε _ hs C inst s g hl hn _ hq
  refine common_sum F i hη e u hu hf hs C s g ⟨fixedSet e,Subset.rfl,he.le,?_⟩ hq
  intro j c
  exact (Finset.eq_of_subset_of_card_le (hl j c) ((hn j c).trans he.ge)).ge

theorem terminal_injective {k : ℕ} (e : Fin k ↪ Labels i) (he : (fixedSet e).card = i+2)
    (u : FreeBox (boxes F i) e → ∀ j, ↥((boxes F i).Z j))
    (hu : ∀ z l, u z (e l) = z l) (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l)
    (ν : Measure (FreeBox (boxes F i) e))
    (sol : FiniteANOVA.Solution (boxes F i) (Midpoint.coeff F) (G i) e (by unfold length; omega) u ν) :
    InjectiveOn (PairWeak.source (boxes F i)) e ν
      (obs F i hη ∘ fill (boxes F i) e u) (i+2) := by
  obtain ⟨hz,hs,hp,hP⟩ := boxes_spec F i
  intro f hsmall hzero
  exact sol.zero_original hu hf hz hp hs (archTest hη F i)
    (fun j => (archTest_smooth hη F i j).continuous)
    (terminal_slice F i hη e he u hu hf) f
    (fun j => sol.logarithmic hu hf hz hp hP he.le (hsmall j)) hzero

theorem smooth_of_mixed (hw : MixedSupports F i η) : SmoothIndependence F i hη := by
  intro k e he u hu hf
  rcases he.eq_or_lt with he | he
  · exact terminal_slice F i hη e he u hu hf
  intro ε hε hs C inst s g hl hn hg hq
  by_cases ht : ∃ T : Finset (Labels i), fixedSet e ⊆ T ∧ T.card ≤ i+2 ∧ ∀ j c, s j c ⊆ T
  · exact common_sum F i hη e u hu hf hs C s g ht hq
  apply hw e he u hu hf ε hε hs C s g hl hn ht hg
  rintro z hz heq x rfl hx
  have hc := placeCutoff_one hη (fun σ => (hx σ).le)
  simpa only [archTest,hc,one_mul] using hq z hz heq

theorem independence_of_mixed (hw : MixedSupports F i η) : Independence F i hη :=
  independence_of_smooth F i hη (smooth_of_mixed F i hη hw)

open ZagierIntegral
include hη

theorem determinant_of_mixed (hw : MixedSupports F i η) (v : Values F) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Comparison F v j))
    (R : Comparison F v i) (hborel : R.covolume F v i) :
    ClassicalConclusion F v i η R :=
  comparison_determinant F v i hη (independence_of_mixed F i hη hw) hv lower R hborel

end ZagierComparison
#print axioms ZagierComparison.common_sum
#print axioms ZagierComparison.terminal_slice
#print axioms ZagierComparison.terminal_injective
#print axioms ZagierComparison.smooth_of_mixed
#print axioms ZagierComparison.independence_of_mixed
#print axioms ZagierComparison.determinant_of_mixed
