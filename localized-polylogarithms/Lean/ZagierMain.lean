import ZagierRepresentatives

/-!
# From pointwise smooth independence to the classical determinant

The single analytic assumption concerns smooth finite sums on contracted
boxes at the actual midpoint. In particular, the measure, approximation,
coercivity, finite grid selection and passage to exact integral boundaries
are all internal to this deduction.
-/
noncomputable section
open NumberField Module PeriodCriterion MeasureTheory
open scoped Classical
namespace ZagierComparison
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem independence_of_smooth (hinj : SmoothIndependence F i hη) :
    Independence F i hη := by
  obtain ⟨hz,hs,hp,hP⟩ := boxes_spec F i
  intro k e he u hu hf ν sol f hsmall hzero
  exact sol.zero_original hu hf hz hp hs (archTest hη F i)
    (fun j => (archTest_smooth hη F i j).continuous)
    (hinj e he u hu hf) f (fun j => sol.logarithmic hu hf hz hp hP he (hsmall j)) hzero

theorem independence_of_window (hw : WindowIndependence F i η) :
    Independence F i hη :=
  independence_of_smooth F i hη (smooth_of_window F i hη hw)

open ZagierIntegral
include hη

theorem weight_two_of_window (hw : WindowIndependence F 0 η) :
    ∃ w : Place F 2 → FormalZ F,
      (∀ j, (∑ x ∈ (w j).support, w j x • bot F x.val) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 0).det (fun j => classicalColumn F 0 (w j)) ≠ 0 :=
  dilogarithm F hη (independence_of_window F 0 hη hw)

variable (v : Values F)

theorem rank_of_window (hw : WindowIndependence F i η) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → RationalPeriods F v j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F v i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  obtain ⟨w,h,hn,hd⟩ := integral_rank F v i hη (independence_of_window F i hη hw) hv lower
  have heq : (fun j => sumPeriods F v i (w j)) = (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F v i hv _ (hn j)
  rw [heq] at hd
  exact ⟨w,h,hn,hd⟩

theorem generation_of_window (hw : WindowIndependence F i η) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → RationalPeriods F v j) (R : Comparison F v i) :
    ∃ S : Finset (Args F), (∀ a ∈ S, region F η a.val) ∧
      ∀ y : (δ F v i).ker, ∃ (n : ℤ) (z : FormalZ F), 0 < n ∧ z.support ⊆ S ∧
        sumBoundary F v i z = 0 ∧ realize F v i z = n • y.val :=
  localized_generation F v i hη (independence_of_window F i hη hw) hv lower (R.ref F v i)

theorem determinant_of_window (hw : WindowIndependence F i η) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Comparison F v j))
    (R : Comparison F v i) (hborel : R.covolume F v i) :
    ClassicalConclusion F v i η R :=
  comparison_determinant F v i hη (independence_of_window F i hη hw) hv lower R hborel

end ZagierComparison
#print axioms ZagierComparison.independence_of_smooth
#print axioms ZagierComparison.independence_of_window
#print axioms ZagierComparison.weight_two_of_window
#print axioms ZagierComparison.rank_of_window
#print axioms ZagierComparison.generation_of_window
#print axioms ZagierComparison.determinant_of_window
