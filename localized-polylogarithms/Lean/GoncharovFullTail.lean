import GoncharovFullCommute
import GoncharovFullSymbolKernel
import GoncharovPeriodTestsRational

/-!
# Exterior cancellation of successive logarithmic factors

The rational maps on the primitive spaces agree with the mixed component
of the full cut. Thus the double contraction identity from Jacobi applies
without any extra tensor hypothesis on the period data.
-/
noncomputable section
open scoped TensorProduct
open GoncharovPeriod
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3400

variable {F : Type} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)
    (hc : Presentation.Compatible W) (d₁ : Space W →ₗ[ℚ] Square W)
    (hd : ∀ L, d₁ (cor W L) = cut W L)

include hd

theorem step_slice (m : ℕ) (x : (truncated W ha hc).K (m+1+2))
    (g : Module.Dual ℚ (G F)) :
    (sliceRight g (stepMap W ha hc d₁ m x)).val = sliceRight g (mixed W (d₁ x.val)) := by
  rw [← stepMap_mixed W ha hc d₁ hd m x,sliceRight_map]
  rfl

theorem step_slices_comm (m : ℕ) (x : (truncated W ha hc).K (m+1+1+2))
    (g h : Module.Dual ℚ (G F)) :
    sliceRight g (sliceRight h ((stepMap W ha hc d₁ m).rTensor (G F)
      (stepMap W ha hc d₁ (m+1) x))) =
    sliceRight h (sliceRight g ((stepMap W ha hc d₁ m).rTensor (G F)
      (stepMap W ha hc d₁ (m+1) x))) := by
  rw [sliceRight_map,sliceRight_map]
  apply Subtype.ext
  rw [step_slice W ha hc d₁ hd,step_slice W ha hc d₁ hd,step_slice W ha hc d₁ hd,
    step_slice W ha hc d₁ hd]
  exact mixed_comm W ha hc d₁ hd x.val x.property.2 g h

theorem tailWedge (p : ∀ m : ℕ, ↥((truncated W ha hc).K (m+2)) →ₗ[ℚ]
    (PeriodCriterion.Place F (m+2) → ℝ)) :
    (rationalData W ha hc d₁ p).TailWedge := by
  intro m
  apply LinearMap.ext
  intro x
  exact tail_of_slices _ (step_slices_comm W ha hc d₁ hd m x)

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.step_slices_comm
#print axioms GoncharovCut.Presentation.Full.tailWedge
