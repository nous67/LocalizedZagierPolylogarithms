import GoncharovTriPeriod
import GoncharovUniversalDepth

/-!
# Period relations are only required in weights at least four

The weight-two and weight-three coordinates have been constructed on the
actual formal quotient for every embedding. These two cases can therefore
be removed from every functional equation input, including the lower
inputs used for the Zagier determinant.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField Goncharov GoncharovPeriod PeriodCriterion ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)

def HigherEquations : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ (c : Points F η →₀ ℚ) (y : A (RatFunc F)),
    y ∈ (affine (RatFunc F)).weights (j+2) →
    cutMod (R (j+1) (RatFunc F)) y = 0 →
    atPoint (0:F) y - atPoint (1:F) y = affineCombination F η j c →
    Finsupp.linearCombination ℚ (fun (x : Points F η)
      (σ : PeriodCriterion.Place F (j+2)) => normalized (j+2) (σ.val.embedding x.val)) c = 0

theorem functional_iff_higher : FunctionalEquation F i η ↔ HigherEquations F i η := by
  refine ⟨fun h j _ hj => h j hj,fun h j hj => ?_⟩
  by_cases hj' : 4 ≤ j+2
  · exact h j hj' hj
  exact GoncharovBW.pair_functional F η j (by omega)

theorem higher_iff_periods (hη : 0 < η) :
    HigherEquations F i η ∧ PrimitiveBound F i ↔ ∃ p : Periods F, PeriodInput F i η p := by
  rw [← functional_iff_higher,arithmetic_iff_periods F i η hη]

theorem depth_higher (hη : 0 < η) (he : HigherEquations F i η) (hb : PrimitiveBound F i) :
    Claim F i η :=
  depth_from_arithmetic F i η hη ((functional_iff_higher F i η).mpr he) hb

theorem both_higher (hη : 0 < η) (R : BBDR.Input F i)
    (he : HigherEquations F i η) (hb : PrimitiveBound F i) (hv : R.volume F i) :
    Claim F i η ∧ BBDR.Manuscript F i R η :=
  both_local F i η hη R ((functional_iff_higher F i η).mpr he) hb hv

theorem zagier_higher (hη : 0 < η) (R : BBDR.Input F i)
    (lower : ∀ j, j < i → HigherEquations F j η ∧ PrimitiveBound F j)
    (hv : R.volume F i) : BBDR.Manuscript F i R η :=
  manuscript_from_lower F i η hη R (fun j hj =>
    ⟨(functional_iff_higher F j η).mpr (lower j hj).1,(lower j hj).2⟩) hv

theorem small_lower (hi : i+2 ≤ 4)
    (hb : ∀ j, j < i → PrimitiveBound F j) :
    ∀ j, j < i → FunctionalEquation F j η ∧ PrimitiveBound F j :=
  fun j hj => ⟨fun k hk => GoncharovBW.pair_functional F η k (by omega),hb j hj⟩

theorem low_det (hη : 0 < η) (hi : i+2 ≤ 4)
    (hb : ∀ j, j < i → PrimitiveBound F j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j, Supported F η (w j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 :=
  local_lower_only F i η hη (small_lower F i η hi hb)

theorem low_zagier (hη : 0 < η) (hi : i+2 ≤ 4) (R : BBDR.Input F i)
    (hb : ∀ j, j < i → PrimitiveBound F j) (hv : R.volume F i) :
    BBDR.Manuscript F i R η :=
  manuscript_from_lower F i η hη R (small_lower F i η hi hb) hv

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms functional_iff_higher
#print axioms higher_iff_periods
#print axioms depth_higher
#print axioms both_higher
#print axioms zagier_higher
#print axioms low_det
#print axioms low_zagier
