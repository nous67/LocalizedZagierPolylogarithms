import GoncharovCofree

/-!
# Transferring an arithmetic rank bound to formal full primitives

The grading U and the cogenerator family E are indexed by the actual
weight. In the intended application the external data are the cofree
property from KRS Theorem 5.12 and the graded realization isomorphism
from Corollary 7.13. Only the dimensions of E are used as rank inputs.
-/
noncomputable section
open scoped TensorProduct Classical
open NumberField.InfinitePlace
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 840
set_option maxRecDepth 3400

variable (F : Type) [Field F] [NumberField F] (j : ℕ)
  {C : Type*} [AddCommGroup C] [Module ℚ C]
  (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (r : C ≃ₗ[ℚ] Full.V (W F))
  (hr : ∀ x : C, fullCut F (r x).1 = TensorProduct.congr r r (δ x))

section OneWeight
variable (U : Submodule ℚ C)
  (hu : ∀ x : C, x ∈ U ↔ (r x).1 ∈ (formal F).weights (j+2) ∧ (r x).2 = 0)
  {E : Type*} [AddCommGroup E] [Module ℚ E] (π : U →ₗ[ℚ] E)
  (hc : Cofree.LineLifts (δ.comp U.subtype) π)

/-- The full kernel is identified with the cogenerator space in this degree. -/
def cofreePrimitiveEquiv : ↥(LinearMap.ker (primitiveCut F j)) ≃ₗ[ℚ] E :=
  (realizationPrimitiveEquiv F j δ r hr U hu).trans
    (Cofree.primitiveEquiv (δ.comp U.subtype) π hc)

theorem cofreePrimitiveEquiv_apply (x : LinearMap.ker (primitiveCut F j)) :
    cofreePrimitiveEquiv F j δ r hr U hu π hc x =
      π ⟨r.symm (x.val.val,0), by
        rw [hu, LinearEquiv.apply_symm_apply]
        exact ⟨x.val.property.1,rfl⟩⟩ := rfl

include hr hu hc in
theorem cofreePrimitiveDimension (hf : Module.Finite ℚ E) :
    Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
    Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) = Module.finrank ℚ E := by
  let e := cofreePrimitiveEquiv F j δ r hr U hu π hc
  exact ⟨(Module.Finite.equiv_iff e).mpr hf,e.finrank_eq⟩

end OneWeight

variable (U : ℕ → Submodule ℚ C) (E : ℕ → Type*)
  [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
  (π : ∀ n, U n →ₗ[ℚ] E n)

include hr in
theorem primitiveBound_of_cofree (i : ℕ)
    (hu : ∀ n, 2 ≤ n → n ≤ i+2 → ∀ x : C,
      x ∈ U n ↔ (r x).1 ∈ (formal F).weights n ∧ (r x).2 = 0)
    (hc : ∀ n, 2 ≤ n → n ≤ i+2 → Cofree.LineLifts (δ.comp (U n).subtype) (π n))
    (hf : ∀ n, 2 ≤ n → n ≤ i+2 → Module.Finite ℚ (E n))
    (hb : ∀ n, 2 ≤ n → n ≤ i+2 → Module.finrank ℚ (E n) ≤
      if Even n then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F) :
    PrimitiveBound F i := by
  intro m hm
  have hlo : 2 ≤ m+2 := by omega
  have hhi : m+2 ≤ i+2 := by omega
  obtain ⟨hfin,heq⟩ := cofreePrimitiveDimension F m δ r hr (U (m+2))
    (hu _ hlo hhi) (π (m+2)) (hc _ hlo hhi) (hf _ hlo hhi)
  refine ⟨hfin,?_⟩
  rw [heq, PeriodCriterion.card_places]
  exact hb _ hlo hhi

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms cofreePrimitiveEquiv
#print axioms cofreePrimitiveEquiv_apply
#print axioms cofreePrimitiveDimension
#print axioms primitiveBound_of_cofree
