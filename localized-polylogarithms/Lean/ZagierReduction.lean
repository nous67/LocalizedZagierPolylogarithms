import ZagierReal
import ZagierObservable
import FiniteANOVAInjective
import DirectBoxNear
import ZagierTensor
import ZagierDescent

/-!
# The two remaining inputs to the classical determinant

The analytic question asks only about vanishing on the actual midpoint
equation. All marginal and coercivity statements are derived. The
arithmetic input supplies the comparison with a reference regulator.
-/

noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory
open PeriodCriterion DirectLabels.Groups DirectSymbol
open scoped Classical TensorProduct
namespace ZagierComparison
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

/-- If the sum of the period tests times small-coordinate functions
vanishes for the equation measure, then all its coefficient functions
vanish for the product law. This is required on each frozen slice. -/
def Independence : Prop :=
  FiniteANOVA.DirectInjective (boxes F i) (Midpoint.coeff F) (G i) (obs F i hη)

theorem positive_of_independence (h : Independence F i hη) :
    SliceProblem F i hη := by
  intro k e
  obtain ⟨_,_,_,hp⟩ := boxes_spec F i
  exact FiniteANOVA.DirectInjective.positive (boxes F i) (Midpoint.coeff F)
    (G i) (obs F i hη) hp (obs_continuous F i hη _ hp) h e

theorem real_span (h : Independence F i hη) :
    ∃ X : Finset F, (∀ x ∈ X, x ≠ 0 ∧ x ≠ 1 ∧ region F η x) ∧
      ∀ y : TopRow F i, ∃ c : ↥X → ℝ,
        (∑ x, c x • lowerVector F i x.val) = 0 ∧
        ∀ σ : Place F (i+2), (∑ x, c x * period F (i+2) σ x.val) = y σ :=
  coordinates F i hη (positive_of_independence F i hη h)

variable {U W : ℕ → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
  {Y K : Type} [AddCommGroup Y] [AddCommGroup K] [Module ℚ K]

theorem reduction (h : Independence F i hη)
    (algebra : ∀ T : Labels i → Finset (𝓞 F), Valid F i T →
      Nonempty (Regulator F i T η U W Y K)) :
    ∃ T : Labels i → Finset (𝓞 F), Valid F i T ∧
      ∃ R : Regulator F i T η U W Y K, Conclusion F i T R :=
  determinant F i hη (positive_of_independence F i hη h) algebra

end ZagierComparison

#print axioms ZagierComparison.positive_of_independence
#print axioms ZagierComparison.real_span
#print axioms ZagierComparison.reduction
