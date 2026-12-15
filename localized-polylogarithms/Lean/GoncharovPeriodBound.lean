import GoncharovPeriodRational

/-!
# The rational primitive dimension bound

Surjectivity after extension to the reals gives the lower dimension bound
by rank-nullity. A matching upper bound on the finite rational kernel
therefore implies bijectivity. Conversely the primitive determinant
provides a rational basis indexed by the target coordinates.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovPeriod

variable {M D I : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup D] [Module ℚ D]
    [Fintype I] (d : M →ₗ[ℚ] D) (p : M →ₗ[ℚ] (I → ℝ))

theorem bijective_of_bound (hf : Module.Finite ℚ (LinearMap.ker d))
    (hle : Module.finrank ℚ (LinearMap.ker d) ≤ Fintype.card I)
    (hsurj : Function.Surjective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ)) :
    Function.Bijective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ) := by
  let T := (p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ
  letI := hf
  have eq : Module.finrank ℝ (ℝ ⊗[ℚ] ↥(LinearMap.ker d)) = Module.finrank ℝ (I → ℝ) := by
    apply le_antisymm
    · rw [Module.finrank_baseChange,Module.finrank_pi]
      exact hle
    · have hr := LinearMap.finrank_range_add_finrank_ker T
      rw [LinearMap.range_eq_top.mpr hsurj,finrank_top] at hr
      exact hr ▸ Nat.le_add_right _ _
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hsurj,hsurj⟩

theorem Det.dimension (h : Det d p) :
    Module.Finite ℚ (LinearMap.ker d) ∧ Module.finrank ℚ (LinearMap.ker d) = Fintype.card I := by
  obtain ⟨e,_⟩ := h
  exact ⟨Module.Finite.of_basis e,Module.finrank_eq_card_basis e⟩

theorem Det.bound (h : Det d p) :
    Module.Finite ℚ (LinearMap.ker d) ∧ Module.finrank ℚ (LinearMap.ker d) ≤ Fintype.card I :=
  ⟨(h.dimension d p).1,(h.dimension d p).2.le⟩

end GoncharovPeriod
#print axioms GoncharovPeriod.bijective_of_bound
#print axioms GoncharovPeriod.Det.dimension
#print axioms GoncharovPeriod.Det.bound
