import ZagierComparison

/-!
# The individual period tests on the product of boxes
-/
noncomputable section
open NumberField WeightFive.FourierCount GlobalSieve PeriodCriterion
namespace ZagierComparison

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (P : Family (Axis F) (Labels i))

theorem obs_continuous
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (j : PeriodCriterion.Index F i) :
    ContinuousOn (fun x => obs F i hη x j) (Set.univ.pi P.Z) := by
  obtain ⟨_,hk⟩ := (G i).ratio_lipschitz P hP
  exact (archTest_smooth hη F i j).continuous.comp_continuousOn hk.continuousOn

end ZagierComparison
#print axioms ZagierComparison.obs_continuous
