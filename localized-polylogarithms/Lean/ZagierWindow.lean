import ZagierSmoothOriginal
import ZagierClassical

/-!
# A smooth, pointwise statement involving the classical functions alone

It suffices to use a neighborhood of one half in every place. Neither
the cutoff nor the singular equation measure occurs in this hypothesis.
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

def WindowIndependence (η : ℝ) : Prop :=
  let P := boxes F i
  ∀ {k : ℕ} (e : Fin k ↪ Labels i), (fixedSet e).card ≤ i+2 →
  ∀ (u : FreeBox P e → ∀ l, ↥(P.Z l)), (∀ z l, u z (e l) = z l) →
    (∀ l ∈ fixedSet e, ∀ z y, u z l = u y l) →
  ∀ ε : ℝ, 0 < ε → ε < 1/6 →
  ∀ (C : PeriodCriterion.Index F i → Type) [∀ j, Fintype (C j)]
    (s : ∀ j, C j → Finset (Labels i)) (g : ∀ j c, (Active e (s j c) → Coord F) → ℝ),
    (∀ j c, fixedSet e ⊆ s j c) → (∀ j c, (s j c).card ≤ i+2) →
    (∀ j c, ContDiffOn ℝ ∞ (g j c) (ball 0 (1-ε))) →
    (∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) →
      (G i).fullEquation (Midpoint.coeff F) (fill P e u z) = 0 →
      ∀ x : InfinitePlace F → ℂ, x = (G i).ratio F (fill P e u z) →
      (∀ σ, ‖x σ - 1/2‖ < min η (1/8) / 4) →
      (∑ j, archValue F i j x * ∑ c, g j c (fun l => freeLog z l.val)) = 0) →
    ∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) →
      ∀ j, (∑ c, g j c (fun l => freeLog z l.val)) = 0

theorem smooth_of_window (hw : WindowIndependence F i η) : SmoothIndependence F i hη := by
  intro k e he u hu hf ε hε hs C inst s g hl hn hg hq
  apply hw e he u hu hf ε hε hs C s g hl hn hg
  rintro z hz heq x rfl hx
  have hc := placeCutoff_one hη (fun σ => (hx σ).le)
  simpa only [archTest,hc,one_mul] using hq z hz heq

end ZagierComparison

namespace ZagierIntegral
open ZagierComparison
variable (F : Type) [Field F] [NumberField F] {η : ℝ} (hη : 0 < η)

theorem dilogarithm (hind : Independence F 0 hη) :
    ∃ w : Place F 2 → FormalZ F,
      (∀ j, (∑ x ∈ (w j).support, w j x • bot F x.val) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 0).det (fun j => classicalColumn F 0 (w j)) ≠ 0 := by
  let v : Values F := fun j => periods F (j+2)
  obtain ⟨w,h,hn,hd⟩ := weight_two F v hη hind (fun _ _ => rfl)
  refine ⟨w,?_,hn,?_⟩
  · intro j
    simpa only [sumBoundary,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
      Finsupp.sum,raw] using h j
  · simpa only [sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
      Finsupp.sum,classicalColumn,v] using hd

end ZagierIntegral
#print axioms ZagierComparison.smooth_of_window
#print axioms ZagierIntegral.dilogarithm
