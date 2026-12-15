import IntegralCycles

/-!
# Real separation from primitive classes

The rational map to the reference space is required to be injective
only on the kernel of the differential. Compatibility is checked on
rational primitive vectors. No surjectivity onto the reference space
is used. The map into the reference space may be defined on cycles
only, even if the period is defined on the whole symbol space.
-/

noncomputable section
open Module
open scoped TensorProduct
namespace IntegralCycles

variable {U V W K : Type*}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup K] [Module ℚ K]
  (d : U →ₗ[ℚ] V) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W)
  (ψ : LinearMap.ker d →ₗ[ℚ] K) (r : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W)
  (c : ℝ)
  (hcomp : ∀ u : LinearMap.ker d, r ((1:ℝ) ⊗ₜ[ℚ] ψ u) = c • p ((1:ℝ) ⊗ₜ[ℚ] u.val))

include hcomp in
theorem primitive_compatibility (x : ℝ ⊗[ℚ] LinearMap.ker d) :
    r (ψ.baseChange ℝ x) = c • p ((LinearMap.ker d).subtype.baseChange ℝ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,smul_add]
  | tmul a u =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    change r (a ⊗ₜ[ℚ] ψ u) = c • p (a ⊗ₜ[ℚ] u.val)
    have ha (b : K) : a ⊗ₜ[ℚ] b = a • ((1:ℝ) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hb (b : U) : a ⊗ₜ[ℚ] b = a • ((1:ℝ) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha,hb,map_smul,map_smul,hcomp,smul_comm a]

include hcomp in
theorem separates_of_primitive_injection
    (hi : Function.Injective ψ) (hr : Function.Injective r) :
    Separates d p := by
  intro u hu hp
  have hm : u ∈ LinearMap.ker (d.baseChange ℝ) := hu
  rw [real_ker] at hm
  obtain ⟨x,rfl⟩ := hm
  have hzero : r (ψ.baseChange ℝ x) = 0 := by
    rw [primitive_compatibility d p ψ r c hcomp, hp, smul_zero]
  have inj : Function.Injective (ψ.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) ψ hi
  have he : x = 0 := inj (hr (by rw [hzero,map_zero,map_zero]))
  rw [he,map_zero]

end IntegralCycles
#print axioms IntegralCycles.primitive_compatibility
#print axioms IntegralCycles.separates_of_primitive_injection
