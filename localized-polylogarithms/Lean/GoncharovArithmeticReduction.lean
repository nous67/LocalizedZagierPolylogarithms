import GoncharovFunctionalEquation
import GoncharovFullRecovery
import GoncharovPeriodBound
import GoncharovPeriodDet
import GoncharovPeriodWeak

/-!
# The arithmetic inputs for simultaneous generation and depth

The finite rational rank bound and a functional equation test imply the
existence of normalized periods with invertible primitive matrices in all
weights under consideration. We also prove the converse. No comparison
map, basis, determinant, or lower rank bound appears in the two tests.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod Goncharov
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 830
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (hη : 0 < η)

include hη

/-- Two possible ways to close the inductive step. It suffices either to
bound the finite dimension above, or to separate full primitives over ℝ. -/
theorem recover_periods (p : Periods F) (hs : SymbolValues F i η p)
    (hb : ∀ j, j ≤ i →
      (Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
        Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) ≤
          Fintype.card (PeriodCriterion.Place F (j+2))) ∨
      Sep (primitiveCut F j) (p j)) :
    PeriodInput F i η p := by
  refine ⟨?_,hs⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have surj := period_surjective F m η hη p
      (fun j hj => ih j hj (hj.le.trans hm)) (fun j hj => hs j (hj.trans hm))
    apply det_of_bijective
    rcases hb m hm with ⟨hf,hle⟩ | hinj
    · exact bijective_of_bound _ _ hf hle surj
    · exact ⟨hinj,surj⟩

theorem arithmetic_iff_periods :
    FunctionalEquation F i η ∧ PrimitiveBound F i ↔ ∃ p : Periods F, PeriodInput F i η p := by
  rw [functional_iff_relations,relationTest_iff]
  constructor
  · rintro ⟨⟨p,hp⟩,hb⟩
    exact ⟨p,recover_periods F i η hη p hp (fun j hj => Or.inl (hb j hj))⟩
  · rintro ⟨p,hp⟩
    exact ⟨⟨p,hp.symbol⟩,fun j hj => Det.bound _ _ (hp.determinant j hj)⟩

theorem depth_from_separation (p : Periods F) (hs : SymbolValues F i η p)
    (hp : ∀ j, j ≤ i → Sep (primitiveCut F j) (p j)) : Claim F i η :=
  depth_from_periods F i η hη p (recover_periods F i η hη p hs (fun j hj => Or.inr (hp j hj)))

theorem depth_from_arithmetic (he : FunctionalEquation F i η) (hb : PrimitiveBound F i) :
    Claim F i η := by
  obtain ⟨p,hp⟩ := (arithmetic_iff_periods F i η hη).mp ⟨he,hb⟩
  exact depth_from_periods F i η hη p hp

theorem exact_dimension (he : FunctionalEquation F i η) (hb : PrimitiveBound F i) :
    ∀ j, j ≤ i → Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
      Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) =
        Fintype.card (PeriodCriterion.Place F (j+2)) := by
  obtain ⟨p,hp⟩ := (arithmetic_iff_periods F i η hη).mp ⟨he,hb⟩
  exact fun j hj => Det.dimension _ _ (hp.determinant j hj)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.recover_periods
#print axioms GoncharovCut.Presentation.Spec.arithmetic_iff_periods
#print axioms GoncharovCut.Presentation.Spec.depth_from_separation
#print axioms GoncharovCut.Presentation.Spec.depth_from_arithmetic
#print axioms GoncharovCut.Presentation.Spec.exact_dimension
