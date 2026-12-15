import ZagierDeterminant
import ContinuumSlices

/-!
# Explicit criteria for the real span statement

These theorems involve only a field, a weight and a neighbourhood.
No symbol tower or reference regulator appears here.
-/

noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory
open PeriodCriterion DirectLabels.Groups DirectSymbol PairWeak
open scoped Classical TensorProduct
namespace ZagierComparison
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 360000
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

/-- The equation formulation permits the use of a singular measure.
The identities only test continuous functions of a union of two supports. -/
def EquationProblem : Prop :=
  FiniteANOVA.ContinuousSlices (source (boxes F i))
    (kernel (boxes F i) (Midpoint.coeff F) (G i) (obs F i hη))

theorem slices_of_equation (he : EquationProblem F i hη) : SliceProblem F i hη := by
  let P := boxes F i
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  obtain ⟨_,_,_,hp⟩ := boxes_spec F i
  have hc := kernel_continuous P (Midpoint.coeff F) (G i) (obs F i hη) hp
    ((regular F i hη P hp).continuous P (obs F i hη))
  intro k e
  exact FiniteANOVA.ContinuousSlices.positive he hc e

theorem coordinates (h : SliceProblem F i hη) :
    ∃ X : Finset F, (∀ x ∈ X, x ≠ 0 ∧ x ≠ 1 ∧ region F η x) ∧
      ∀ y : TopRow F i, ∃ c : ↥X → ℝ,
        (∑ x, c x • lowerVector F i x.val) = 0 ∧
        ∀ σ : Place F (i+2), (∑ x, c x * period F (i+2) σ x.val) = y σ := by
  obtain ⟨_,hs,_,hp⟩ := boxes_spec F i
  exact ZagierSpan.coordinates F i hη _ hp hs h

/-- Weight five. All columns use the classical local series. -/
theorem five (h : SliceProblem F 3 hη) :
    ∃ X : Finset F, (∀ x ∈ X, x ≠ 0 ∧ x ≠ 1 ∧ region F η x) ∧
      ∀ y : Place F 5 → ℝ, ∃ c : ↥X → ℝ,
        (∑ x, c x • lowerVector F 3 x.val) = 0 ∧
        ∀ σ : Place F 5, (∑ x, c x * period F 5 σ x.val) = y σ :=
  coordinates F 3 hη h

end ZagierComparison
#print axioms ZagierComparison.slices_of_equation
#print axioms ZagierComparison.coordinates
#print axioms ZagierComparison.five
