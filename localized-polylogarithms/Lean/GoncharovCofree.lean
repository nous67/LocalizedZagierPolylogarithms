import GoncharovRelations

/-!
# Full primitives via maps from a one-dimensional coalgebra

In degree n a map out of the zero-cobracket object ℚ[n] is a linear
map whose composite with the cobracket vanishes. The cofree property
for these sources alone identifies the primitive kernel with the
degree n cogenerators.

The second part applies this argument to the full cyclic cut. The
graded realization, cofree lifts and the arithmetic rank of the
cogenerators are external hypotheses. The identification of kernels
includes the passage from the truncated primitive space to all
elements of the indicated weight.
-/
noncomputable section
open scoped TensorProduct Classical
namespace GoncharovCut.Cofree

variable {U D E : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    (δ : U →ₗ[ℚ] D) (π : U →ₗ[ℚ] E)

/-- The universal property restricted to the source ℚ in one weight.
The target of its zero cobracket disappears from the morphism law. -/
def LineLifts : Prop :=
  ∀ g : ℚ →ₗ[ℚ] E, ∃! f : ℚ →ₗ[ℚ] U, δ.comp f = 0 ∧ π.comp f = g

theorem primitive_bijective (h : LineLifts δ π) :
    Function.Bijective (π.comp (LinearMap.ker δ).subtype) := by
  constructor
  · intro x y he
    let g := LinearMap.toSpanSingleton ℚ E (π x.val)
    have lift (z : LinearMap.ker δ) (hz : π z.val = π x.val) :
        δ.comp (LinearMap.toSpanSingleton ℚ U z.val) = 0 ∧
        π.comp (LinearMap.toSpanSingleton ℚ U z.val) = g := by
      constructor
      · apply LinearMap.ext
        intro q
        change δ (q • z.val) = 0
        rw [map_smul, LinearMap.mem_ker.mp z.property, smul_zero]
      · apply LinearMap.ext
        intro q
        change π (q • z.val) = q • π x.val
        rw [map_smul, hz]
    exact Subtype.ext (LinearMap.toSpanSingleton_injective ℚ U
      ((h g).unique (lift x rfl) (lift y he.symm)))
  · intro e
    obtain ⟨f,⟨hf,hg⟩,_⟩ := h (LinearMap.toSpanSingleton ℚ E e)
    refine ⟨⟨f 1, LinearMap.mem_ker.mpr (LinearMap.congr_fun hf 1)⟩,?_⟩
    exact (LinearMap.congr_fun hg 1).trans (LinearMap.toSpanSingleton_one ℚ E e)

/-- The equivalence is induced by the given cogenerator projection. -/
def primitiveEquiv (h : LineLifts δ π) : ↥(LinearMap.ker δ) ≃ₗ[ℚ] E :=
  LinearEquiv.ofBijective _ (primitive_bijective δ π h)

@[simp] theorem primitiveEquiv_apply (h : LineLifts δ π) (x : LinearMap.ker δ) :
    primitiveEquiv δ π h x = π x.val := rfl

end GoncharovCut.Cofree

namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 840
set_option maxRecDepth 3400

variable (F : Type) [Field F] [NumberField F] (j : ℕ)

/-- In a homogeneous degree the vanishing of the full cut already
implies the vanishing of the truncated cut. -/
theorem cofree_full_primitive :
    (formal F).K (j+2) ⊓ LinearMap.ker (fullCut F) =
      (formal F).weights (j+2) ⊓ LinearMap.ker (fullCut F) :=
  Full.full_primitive (W F) (Arel_le_W F) (compatible F) (fullCut F)
    (Full.descend_cor _ (fullCompatible F)) j

variable {C : Type*} [AddCommGroup C] [Module ℚ C]
  (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (r : C ≃ₗ[ℚ] Full.V (W F))
  (hr : ∀ x : C, fullCut F (r x).1 = TensorProduct.congr r r (δ x))

include hr in
theorem realization_cut_zero (x : C) : δ x = 0 ↔ fullCut F (r x).1 = 0 := by
  rw [hr]
  exact ((TensorProduct.congr r r).map_eq_zero_iff).symm

variable (U : Submodule ℚ C)
  (hu : ∀ x : C, x ∈ U ↔ (r x).1 ∈ (formal F).weights (j+2) ∧ (r x).2 = 0)

/-- Identify primitives on the actual formal quotient and on a second
graded coalgebra via an isomorphism respecting degree and cobracket. -/
def realizationPrimitiveEquiv :
    ↥(LinearMap.ker (primitiveCut F j)) ≃ₗ[ℚ] ↥(LinearMap.ker (δ.comp U.subtype)) where
  toFun x :=
    ⟨⟨r.symm (x.val.val,0), by
      rw [hu,LinearEquiv.apply_symm_apply]
      exact ⟨x.val.property.1,rfl⟩⟩, by
      apply LinearMap.mem_ker.mpr
      change δ (r.symm (x.val.val,0)) = 0
      rw [realization_cut_zero F δ r hr,LinearEquiv.apply_symm_apply]
      exact x.property⟩
  invFun y :=
    let h := (hu y.val.val).mp y.val.property
    let hz := (realization_cut_zero F δ r hr y.val.val).mp y.property
    let hw : (r y.val.val).1 ∈ (formal F).K (j+2) ⊓ LinearMap.ker (fullCut F) := by
      rw [cofree_full_primitive]
      exact ⟨h.1,hz⟩
    ⟨⟨(r y.val.val).1,hw.1⟩,hz⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (r (r.symm (x.val.val,0))).1 = x.val.val
    rw [LinearEquiv.apply_symm_apply]
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change r.symm ((r y.val.val).1,0) = y.val.val
    rw [← ((hu y.val.val).mp y.val.property).2, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change r.symm (x.val.val + y.val.val,0) = r.symm (x.val.val,0) + r.symm (y.val.val,0)
    rw [← map_add]
    simp
  map_smul' a x := by
    apply Subtype.ext
    apply Subtype.ext
    change r.symm (a • x.val.val,0) = a • r.symm (x.val.val,0)
    rw [← map_smul]
    simp

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Cofree.primitiveEquiv
#print axioms GoncharovCut.Presentation.Spec.realizationPrimitiveEquiv
