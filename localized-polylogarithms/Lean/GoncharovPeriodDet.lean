import GoncharovPeriodRational

/-!
# The primitive determinant and scalar extension

Start with any rational basis of the primitive kernel. After scalar
extension a bijective period map carries it to a real basis indexed by
the same set. Comparing that basis with the coordinate basis reindexes
the rational one by the places. No rank hypothesis is needed.
-/
noncomputable section
open scoped Classical TensorProduct
open Module
namespace GoncharovPeriod
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000

variable {M D I : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup D] [Module ℚ D]
    [Fintype I] (d : M →ₗ[ℚ] D) (p : M →ₗ[ℚ] (I → ℝ))

private theorem det_eq_basis (b : Basis I ℚ (LinearMap.ker d)) :
    Matrix.det (Matrix.of fun i j : I => p (b j).val i) =
      (Pi.basisFun ℝ I).det
        (((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ) ∘ (b.baseChange ℝ)) := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  rw [Matrix.of_apply,Basis.toMatrix_apply,Pi.basisFun_repr,Function.comp_apply,
    Basis.baseChange_apply,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

theorem det_of_bijective
    (h : Function.Bijective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ)) :
    Det d p := by
  let e := LinearEquiv.ofBijective _ h
  let b := Module.Free.chooseBasis ℚ (LinearMap.ker d)
  let ι := ((b.baseChange ℝ).map e).indexEquiv (Pi.basisFun ℝ I)
  let c := b.reindex ι
  let r := (c.baseChange ℝ).map e
  refine ⟨c,?_⟩
  rw [det_eq_basis]
  exact ((Pi.basisFun ℝ I).is_basis_iff_det.mp ⟨r.linearIndependent,r.span_eq⟩).ne_zero

theorem Det.bijective (h : Det d p) :
    Function.Bijective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ) := by
  obtain ⟨b,hb⟩ := h
  rw [det_eq_basis] at hb
  obtain ⟨hi,hs⟩ := (Pi.basisFun ℝ I).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hb)
  refine ⟨LinearMap.injective_of_linearIndependent (b.baseChange ℝ).span_eq hi,?_⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨b.baseChange ℝ i,rfl⟩

theorem det_iff_bijective : Det d p ↔
    Function.Bijective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ) :=
  ⟨Det.bijective d p,det_of_bijective d p⟩

end GoncharovPeriod
#print axioms GoncharovPeriod.det_of_bijective
#print axioms GoncharovPeriod.Det.bijective
#print axioms GoncharovPeriod.det_iff_bijective
