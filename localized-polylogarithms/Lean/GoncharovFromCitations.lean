import GoncharovClosedDiscHodge
import GoncharovCofreeBound
import GoncharovUniversalDepth
import ZagierFromPublished

/-!
# Two independent routes from the literature statements

Cofreeness is used only for maps out of a line in a single degree.
The formal realization must be an equivalence over the number field.
The complex Hodge period is only tested on classical symbols. The
Zagier comparison enters the last theorem and only in the top weight.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
open NumberField.InfinitePlace

/-- External comparison on the whole graded object, including the
weight-one part. The bound on the cogenerators is the rank input. -/
structure GradedComparison where
  C : Type
  [addC : AddCommGroup C]
  [modC : Module ℚ C]
  δ : C →ₗ[ℚ] C ⊗[ℚ] C
  realization : C ≃ₗ[ℚ] Full.V (W F)
  cut : ∀ x, fullCut F (realization x).1 =
    TensorProduct.congr realization realization (δ x)
  U : ℕ → Submodule ℚ C
  grade : ∀ n, 2 ≤ n → n ≤ i+2 → ∀ x : C,
    x ∈ U n ↔ (realization x).1 ∈ (formal F).weights n ∧ (realization x).2 = 0
  E : ℕ → Type
  [addE : ∀ n, AddCommGroup (E n)]
  [modE : ∀ n, Module ℚ (E n)]
  π : ∀ n, U n →ₗ[ℚ] E n
  lines : ∀ n, 2 ≤ n → n ≤ i+2 → Cofree.LineLifts (δ.comp (U n).subtype) (π n)
  finite : ∀ n, 2 ≤ n → n ≤ i+2 → Module.Finite ℚ (E n)
  rank : ∀ n, 2 ≤ n → n ≤ i+2 → finrank ℚ (E n) ≤
    if Even n then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F

attribute [instance] GradedComparison.addC GradedComparison.modC
  GradedComparison.addE GradedComparison.modE

variable (G : GradedComparison F i) (a : ℕ → ℝ) (P : ComplexPeriods)
    (hP : ComplexClosedFormula i a P)

include G in
theorem rank_from_citations : PrimitiveBound F i :=
  primitiveBound_of_cofree F G.δ G.realization G.cut G.U G.E G.π i
    G.grade G.lines G.finite G.rank

include hP in
theorem relations_from_citations (η : ℝ) : FunctionalEquation F i η :=
  global_local_test F i η ((global_iff F i).mpr
    ⟨_,complex_literal_global i a P F hP⟩)

variable {η : ℝ} (hη : 0 < η)

include G hP hη in
theorem goncharov_from_citations : Claim F i η :=
  depth_from_arithmetic F i η hη
    (relations_from_citations F i a P hP η) (rank_from_citations F i G)

include G hP hη in
theorem both_from_citations
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (r : E →ₗ[ℚ] Reg F i) (hr : BBDR.BorelLaw F i r)
    (g : BBDR.Quot F i →+ E) (hg : BBDR.RegulatorFormula F i r g) :
    Claim F i η ∧ BBDR.LocalizedRank F i g η :=
  both_local F i η hη (BBDR.citedInput F i r hr g hg)
    (relations_from_citations F i a P hP η) (rank_from_citations F i G)
    (BBDR.citedInput_volume F i r hr g hg)


end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.rank_from_citations
#print axioms GoncharovCut.Presentation.Spec.relations_from_citations
#print axioms GoncharovCut.Presentation.Spec.goncharov_from_citations
#print axioms GoncharovCut.Presentation.Spec.both_from_citations
