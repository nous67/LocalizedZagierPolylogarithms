import Mathlib

/-!
Arithmetic localization, Theorem 10.3. Use the direct sum of the
boundary maps as d. Its kernel on the chosen rational support is
the space of simultaneous cycles. K can be the product of the
target K-groups in the prescribed weights.
-/
open TensorProduct
noncomputable section
namespace ArithmeticLocalization

variable {A S W K B P : Type}
  [AddCommGroup S] [Module ℚ S] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup P] [Module ℝ P]

/-- A comparison on rational cycles extends to all real cycles. -/
theorem compare_real (d : S →ₗ[ℚ] W) (ψ : LinearMap.ker d →ₗ[ℚ] K)
    (period : (ℝ ⊗[ℚ] S) →ₗ[ℝ] P) (reg : (ℝ ⊗[ℚ] K) →ₗ[ℝ] P)
    (compare : ∀ x : LinearMap.ker d, period ((1:ℝ) ⊗ₜ[ℚ] x.val) =
      reg ((1:ℝ) ⊗ₜ[ℚ] ψ x)) :
    period.comp ((LinearMap.ker d).subtype.baseChange ℝ) =
      reg.comp (ψ.baseChange ℝ) := by
  letI := Module.compHom P (algebraMap ℚ ℝ)
  letI : IsScalarTower ℚ ℝ P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  have h := congrArg (fun v => r • v) (compare x)
  simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
    ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

/-- Only pure period targets are needed in the real column span.
The first component records the extended boundary in injective
coordinates. Injectivity of reg is over the reals. -/
theorem simultaneous (d : S →ₗ[ℚ] W) (ψ : LinearMap.ker d →ₗ[ℚ] K)
    (b : (ℝ ⊗[ℚ] W) →ₗ[ℝ] B) (hb : Function.Injective b)
    (period : (ℝ ⊗[ℚ] S) →ₗ[ℝ] P) (reg : (ℝ ⊗[ℚ] K) →ₗ[ℝ] P)
    (hr : Function.Injective reg)
    (compare : ∀ x : LinearMap.ker d, period ((1:ℝ) ⊗ₜ[ℚ] x.val) =
      reg ((1:ℝ) ⊗ₜ[ℚ] ψ x))
    (u : A → S)
    (span : ∀ p : P, ((0:B),p) ∈ Submodule.span ℝ
      (Set.range fun a => (b ((1:ℝ) ⊗ₜ[ℚ] d (u a)), period ((1:ℝ) ⊗ₜ[ℚ] u a)))) :
    Function.Surjective ψ := by
  let L := (b.comp (d.baseChange ℝ)).prod period
  have H : ∀ p : P, ((0:B),p) ∈ LinearMap.range L := by
    intro p
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ _ ≤ LinearMap.range L) (span p)
    rintro _ ⟨a,rfl⟩
    exact ⟨(1:ℝ) ⊗ₜ[ℚ] u a, rfl⟩
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective ℚ ℝ ψ).mp
  intro k
  obtain ⟨x,hx⟩ := H (reg k)
  have e : b (d.baseChange ℝ x) = 0 := congrArg Prod.fst hx
  have e' : period x = reg k := congrArg Prod.snd hx
  have hz : d.lTensor ℝ x = 0 := hb (e.trans (map_zero b).symm)
  have hflat := Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map d)
  obtain ⟨y,hy⟩ := (hflat x).mp hz
  refine ⟨y,hr ?_⟩
  have h := DFunLike.congr_fun (compare_real d ψ period reg compare) y
  change period ((LinearMap.ker d).subtype.lTensor ℝ y) = reg (ψ.lTensor ℝ y) at h
  rw [← h,hy,e']

end ArithmeticLocalization
#print axioms ArithmeticLocalization.compare_real
#print axioms ArithmeticLocalization.simultaneous
