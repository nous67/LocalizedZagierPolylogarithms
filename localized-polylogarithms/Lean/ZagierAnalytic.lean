import SupportFreeSmooth
import SupportFreeZero
import ZagierMain

/-!
# Unconditional analytic localization and its arithmetic consequences

The midpoint independence, positivity, finite restriction and real span
hold for every number field. Weight two needs no lower comparison.
-/
noncomputable section
open NumberField Module PeriodCriterion WeightFive.FourierCount DirectLabels.Groups DirectSymbol
open scoped Classical
namespace ZagierComparison
set_option maxHeartbeats 8300000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 650
set_option maxRecDepth 4400
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem smooth_independence : SmoothIndependence F i hη := by
  intro k e he u hu hf
  exact SupportFree.smooth F i e u hη hu hf (SupportFree.zero F i e hη he)

theorem independence : Independence F i hη :=
  independence_of_smooth F i hη (smooth_independence F i hη)

theorem strict : SliceProblem F i hη :=
  positive_of_independence F i hη (independence F i hη)

include hη

theorem finite_grid :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧
      RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
        (fun x : Solution F i S η => x.val) (tests F i (arg F i S η)) :=
  finite_restriction F i hη (strict F i hη)

theorem real_coordinates :
    ∃ X : Finset F, (∀ x ∈ X, x ≠ 0 ∧ x ≠ 1 ∧ region F η x) ∧
      ∀ y : TopRow F i, ∃ c : ↥X → ℝ,
        (∑ x, c x • lowerVector F i x.val) = 0 ∧
        ∀ σ : Place F (i+2), (∑ x, c x * period F (i+2) σ x.val) = y σ :=
  real_span F i hη (independence F i hη)

open ZagierIntegral

theorem weight_two :
    ∃ w : Place F 2 → FormalZ F,
      (∀ j, (∑ x ∈ (w j).support, w j x • bot F x.val) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 0).det (fun j => classicalColumn F 0 (w j)) ≠ 0 :=
  dilogarithm F hη (independence F 0 hη)

variable (v : Values F)

theorem integral_period_rank (hv : Agrees F v i η)
    (lower : ∀ j, j < i → RationalPeriods F v j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F v i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  obtain ⟨w,h,hn,hd⟩ := integral_rank F v i hη (independence F i hη) hv lower
  have heq : (fun j => sumPeriods F v i (w j)) = (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F v i hv _ (hn j)
  rw [heq] at hd
  exact ⟨w,h,hn,hd⟩

theorem local_generation (hv : Agrees F v i η)
    (lower : ∀ j, j < i → RationalPeriods F v j) (R : Comparison F v i) :
    ∃ S : Finset (Args F), (∀ a ∈ S, region F η a.val) ∧
      ∀ y : (δ F v i).ker, ∃ (n : ℤ) (z : FormalZ F), 0 < n ∧ z.support ⊆ S ∧
        sumBoundary F v i z = 0 ∧ realize F v i z = n • y.val :=
  localized_generation F v i hη (independence F i hη) hv lower (R.ref F v i)

theorem classical_determinant (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Comparison F v j))
    (R : Comparison F v i) (hborel : R.covolume F v i) :
    ClassicalConclusion F v i η R :=
  comparison_determinant F v i hη (independence F i hη) hv lower R hborel

end ZagierComparison
#print axioms ZagierComparison.smooth_independence
#print axioms ZagierComparison.independence
#print axioms ZagierComparison.strict
#print axioms ZagierComparison.finite_grid
#print axioms ZagierComparison.real_coordinates
#print axioms ZagierComparison.weight_two
#print axioms ZagierComparison.integral_period_rank
#print axioms ZagierComparison.local_generation
#print axioms ZagierComparison.classical_determinant
