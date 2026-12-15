import GoncharovZagierTransfer

/-!
# Rational relations on the full set of nondegenerate arguments

A triangular period vector defines a linear period on the formal symbols
exactly when every rational relation between symbols also holds for their
vectors. Restriction then gives the functional equation on each local region.
-/
noncomputable section
open scoped Classical
open ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3300

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

def GlobalTest : Prop :=
  ∀ j, j ≤ i →
    LinearMap.ker (Finsupp.linearCombination ℚ (integralSymbol F j)) ≤
    LinearMap.ker (Finsupp.linearCombination ℚ fun (a : Args F)
      (σ : PeriodCriterion.Place F (j+2)) =>
        globalPeriod (j+2) (σ.val.embedding a.val) +
          BBDR.lowerLogSum j (BBDR.krsCoeff (j+2)) (σ.val.embedding a.val))

theorem global_iff : GlobalTest F i ↔ ∃ p : Periods F, GlobalValues F i p := by
  constructor
  · intro h
    have g (j : ℕ) : ∃ f : ↥((formal F).K (j+2)) →ₗ[ℚ]
        (PeriodCriterion.Place F (j+2) → ℝ), j ≤ i → ∀ (a : Args F)
        (σ : PeriodCriterion.Place F (j+2)),
        f (integralSymbol F j a) σ =
          globalPeriod (j+2) (σ.val.embedding a.val) +
            BBDR.lowerLogSum j (BBDR.krsCoeff (j+2)) (σ.val.embedding a.val) := by
      by_cases hj : j ≤ i
      · obtain ⟨f,hf⟩ := (relations_iff_linear _ _).mp (h j hj)
        exact ⟨f, fun _ a => congrFun (hf a)⟩
      · exact ⟨0, fun hj' => (hj hj').elim⟩
    choose p hp using g
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩ j hj
    exact (relations_iff_linear _ _).mpr ⟨p j, fun a => funext (hp j hj a)⟩

theorem global_local_test (η : ℝ) : GlobalTest F i → FunctionalEquation F i η := by
  rw [global_iff, functional_iff_relations, relationTest_iff]
  rintro ⟨p,hp⟩
  exact ⟨p, global_local F i η p hp⟩

end GoncharovCut.Presentation.Spec

#print axioms GoncharovCut.Presentation.Spec.global_iff
#print axioms GoncharovCut.Presentation.Spec.global_local_test
