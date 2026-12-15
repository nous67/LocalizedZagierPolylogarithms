import GoncharovSeparation

/-! # From a rational primitive determinant to separation with tensor tails

The determinant below is an input on a basis of the kernel over ℚ.
Exactness of scalar extension identifies this kernel after passage to ℝ.
Tensoring with a carried real vector space does not require finite rank.
The period target is indexed by a finite set, which can be empty. -/
noncomputable section
open scoped Classical TensorProduct
open TensorProduct
namespace GoncharovPeriod
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

variable {U D I W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup D] [Module ℚ D]
    [Fintype I] [AddCommGroup W] [Module ℝ W]
    (d : U →ₗ[ℚ] D) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] (I → ℝ))

/-- The arithmetic comparison input. Rows are indexed by places and
columns by a rational basis of the full primitive kernel. -/
def Regular : Prop :=
  ∃ e : Module.Basis I ℚ (LinearMap.ker d),
    Matrix.det (Matrix.of fun i j : I => p ((1:ℝ) ⊗ₜ[ℚ] (e j).val) i) ≠ 0

theorem primitive_injective (h : Regular d p) :
    Function.Injective (p.comp ((LinearMap.ker d).subtype.baseChange ℝ)) := by
  obtain ⟨e, he⟩ := h
  apply LinearMap.injective_of_linearIndependent (e.baseChange ℝ).span_eq
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero he
  simp only [Function.comp_def, LinearMap.comp_apply, Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul]
  exact hi

theorem primitive_joint (h : Regular d p) (x : ℝ ⊗[ℚ] U)
    (hd : d.baseChange ℝ x = 0) (hp : p x = 0) : x = 0 := by
  have hx : x ∈ LinearMap.range ((LinearMap.ker d).subtype.baseChange ℝ) := by
    rw [show LinearMap.range ((LinearMap.ker d).subtype.baseChange ℝ) =
        LinearMap.ker (d.baseChange ℝ) from (Module.Flat.ker_lTensor_eq ℝ ℝ d).symm]
    exact LinearMap.mem_ker.mpr hd
  obtain ⟨y,rfl⟩ := hx
  have hy : y = 0 := (injective_iff_map_eq_zero _).mp (primitive_injective d p h) y hp
  rw [hy, map_zero]

/-- Apply the period in the first slot, returning one tensor per place. -/
def read (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ((ℝ ⊗[ℚ] U) ⊗[ℝ] W) →ₗ[ℝ] (I → W) :=
  (TensorProduct.piScalarRight ℝ ℝ W I).toLinearMap.comp
    ((TensorProduct.comm ℝ (I → ℝ) W).toLinearMap.comp (p.rTensor W))

theorem read_tmul (x : ℝ ⊗[ℚ] U) (w : W) (i : I) :
    read p W (x ⊗ₜ[ℝ] w) i = p x i • w := by
  simp [read]

theorem joint (h : Regular d p) (z : (ℝ ⊗[ℚ] U) ⊗[ℝ] W)
    (hd : (d.baseChange ℝ).rTensor W z = 0) (hp : read p W z = 0) : z = 0 := by
  apply GoncharovSeparation.tensor_joint _ _ (primitive_joint d p h) z hd
  apply (TensorProduct.comm ℝ (I → ℝ) W).injective
  apply (TensorProduct.piScalarRight ℝ ℝ W I).injective
  rw [map_zero, map_zero]
  exact hp

/-- The target of the differential may be embedded into any convenient
real tensor model. Its injectivity is needed only before attaching W. -/
theorem joint_of_embedding {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : Regular d p) (e : (ℝ ⊗[ℚ] D) →ₗ[ℝ] E) (he : Function.Injective e)
    (z : (ℝ ⊗[ℚ] U) ⊗[ℝ] W)
    (hd : (e.comp (d.baseChange ℝ)).rTensor W z = 0)
    (hp : read p W z = 0) : z = 0 := by
  apply joint d p h z _ hp
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := W) e he
  rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact hd

end GoncharovPeriod
#print axioms GoncharovPeriod.primitive_joint
#print axioms GoncharovPeriod.joint_of_embedding
