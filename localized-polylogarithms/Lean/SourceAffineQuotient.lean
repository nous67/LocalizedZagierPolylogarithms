import SourceAffine
import SourceAffineWeights

/-!
# Exact-weight quotient and the Lean correlator class

In weights at least two the source is the affine weight modulo just
the degree-n relation space. The linear equivalence takes each source
tuple to the identical list in the formal quotient, with no scaling.
-/
noncomputable section
namespace GoncharovCut.Presentation.SourceAffine
open Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3100

variable (F : Type*) [Field F]

def affineEquiv : Space (relations F) ≃ₗ[ℚ] A F :=
  Submodule.quotEquivOfEq _ _ (relations_eq F)

theorem affineEquiv_cor (L : List F) :
    affineEquiv F (cor (relations F) L) = cor (Arel F) L := rfl

def weightRelations (n : ℕ) : Submodule ℚ ↥((affine F).weights n) :=
  (degree F n).comap ((affine F).weights n).subtype

theorem weightRelations_kernel (n : ℕ) :
    weightRelations F n = LinearMap.ker ((bar F).domRestrict ((affine F).weights n)) := by
  ext x
  change x.val ∈ degree F n ↔ bar F x.val = 0
  rw [← kernel_weight,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_iff_left x.property

variable [Infinite F]

theorem map_weight (n : ℕ) : ((affine F).weights n).map (bar F) = (formal F).weights n := by
  unfold Coalgebra.weights
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℚ)
  ext x
  constructor
  · rintro ⟨_,⟨e,L,hL,rfl⟩,rfl⟩
    exact ⟨e,L,hL,rfl⟩
  · rintro ⟨e,L,hL,rfl⟩
    exact ⟨_,⟨e,L,hL,rfl⟩,rfl⟩

/-- The weight-n quotient in (9) for n ≥ 2. In degrees 0 and 1 the
two higher-weight summands used here are both zero. -/
def weightEquiv (n : ℕ) :
    (↥((affine F).weights n) ⧸ weightRelations F n) ≃ₗ[ℚ] ↥((formal F).weights n) :=
  let f := (bar F).domRestrict ((affine F).weights n)
  (Submodule.quotEquivOfEq _ _ (weightRelations_kernel F n)).trans
    (f.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict,map_weight])))

theorem weightEquiv_mk (n : ℕ) (x : (affine F).weights n) :
    (weightEquiv F n (Submodule.Quotient.mk x)).val = bar F x.val := rfl

theorem weightEquiv_cor (n : ℕ) (L : List F) (hL : L.length = n+1) :
    (weightEquiv F n (Submodule.Quotient.mk
      (⟨affineEquiv F (cor (relations F) L),(affine F).cor_mem_weights hL⟩ :
        ↥((affine F).weights n)))).val = cor (W F) L := rfl

end GoncharovCut.Presentation.SourceAffine
open GoncharovCut.Presentation.SourceAffine
#print axioms affineEquiv_cor
#print axioms weightRelations_kernel
#print axioms map_weight
#print axioms weightEquiv
#print axioms weightEquiv_mk
#print axioms weightEquiv_cor
