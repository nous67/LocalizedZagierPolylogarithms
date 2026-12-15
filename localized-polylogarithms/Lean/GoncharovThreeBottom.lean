import GoncharovThreeJacobi
import GoncharovFullSymbolKernel
import GoncharovPeriodTestsRational

/-! # The exterior relation for the actual period differential in weight three -/
noncomputable section
open scoped TensorProduct Classical
open TensorProduct GoncharovPeriod
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 720

variable {F : Type} [Field F] (W : Submodule ℚ (Free F))
    (ha : Arel F ≤ W) (hc : Presentation.Compatible W)
    (d₁ : Space W →ₗ[ℚ] Square W) (hd : ∀ L, d₁ (cor W L) = cut W L)

include hd in
theorem bottomWedge (p : ∀ m : ℕ, ↥((truncated W ha hc).K (m+2)) →ₗ[ℚ]
      (PeriodCriterion.Place F (m+2) → ℝ)) :
    (rationalData W ha hc d₁ p).BottomWedge := by
  apply LinearMap.ext
  intro x
  change wedgeQ (G F) ((baseMap W ha hc d₁).rTensor (G F) (stepMap W ha hc d₁ 0 x)) = 0
  have he : baseMap W ha hc d₁ = ((baseProject W).comp d₁).comp
      ((truncated W ha hc).K 2).subtype := rfl
  rw [he,LinearMap.rTensor_comp,LinearMap.comp_apply,stepMap_mixed W ha hc d₁ hd,
    base_wedge]
  exact (congrArg ((-(1/2):ℚ) • ·) (bottom_jacobi W ha d₁ hd x.val)).trans (smul_zero _)

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.bottomWedge
