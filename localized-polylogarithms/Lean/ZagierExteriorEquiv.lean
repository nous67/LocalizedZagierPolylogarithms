import ZagierExterior

/-!
# Invertibility of the exterior and bottom row comparisons

The inverse sends each rational exterior generator to the exterior product
of its scalar extensions. Equality on a basis suffices for the real side,
while the rational side uses the span of exterior generators.
-/
noncomputable section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace IntegralCycles
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (T : Type*) [AddCommGroup T] [Module ℚ T]

def extendAlternating (n : ℕ) : T [⋀^Fin n]→ₗ[ℚ] (⋀[ℝ]^n (ℝ ⊗[ℚ] T)) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti ℝ n (M := ℝ ⊗[ℚ] T)).toMultilinearMap.restrictScalars ℚ).compLinearMap
      (fun _ => TensorProduct.mk ℚ ℝ T 1)
  map_eq_zero_of_eq' v i j he hn :=
    (exteriorPower.ιMulti ℝ n).map_eq_zero_of_eq
      (fun k => (1 : ℝ) ⊗ₜ[ℚ] v k) (i:=i) (j:=j) (congrArg (fun x : T => (1:ℝ) ⊗ₜ[ℚ] x) he) hn

def extendExterior (n : ℕ) :
    (ℝ ⊗[ℚ] (⋀[ℚ]^n T)) →ₗ[ℝ] (⋀[ℝ]^n (ℝ ⊗[ℚ] T)) :=
  (exteriorPower.alternatingMapLinearEquiv (extendAlternating T n)).liftBaseChange ℝ

theorem extendExterior_pure (n : ℕ) (r : ℝ) (v : Fin n → T) :
    extendExterior T n (r ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ n v) =
      r • exteriorPower.ιMulti ℝ n (fun j => (1 : ℝ) ⊗ₜ[ℚ] v j) := by
  rw [extendExterior,LinearMap.liftBaseChange_tmul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem exterior_left (n : ℕ) :
    (extendExterior T n).comp (realExterior T n) = LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply Module.Basis.ext_alternating ((Module.Free.chooseBasis ℚ T).baseChange ℝ)
  intro v _
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,LinearMap.id_apply,
    Module.Basis.baseChange_apply,realExterior_pure,extendExterior_pure,one_smul]

theorem exterior_right (n : ℕ) :
    (realExterior T n).comp (extendExterior T n) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r z
  let m := TensorProduct.mk ℚ ℝ (⋀[ℚ]^n T) r
  have h : (((realExterior T n).comp (extendExterior T n)).restrictScalars ℚ).comp m = m := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℚ n T)
    rintro _ ⟨v,rfl⟩
    simp only [m,LinearMap.comp_apply,LinearMap.coe_restrictScalars,TensorProduct.mk_apply,
      extendExterior_pure,map_smul,realExterior_pure,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  exact LinearMap.congr_fun h z

def realExteriorEquiv (n : ℕ) :
    (⋀[ℝ]^n (ℝ ⊗[ℚ] T)) ≃ₗ[ℝ] ℝ ⊗[ℚ] (⋀[ℚ]^n T) :=
  LinearEquiv.ofLinear (realExterior T n) (extendExterior T n)
    (exterior_right T n) (exterior_left T n)

def realBottomEquiv (i : ℕ) : DirectSymbol.Bottom (ℝ ⊗[ℚ] T) i ≃ₗ[ℝ]
    ℝ ⊗[ℚ] ((⋀[ℚ]^2 T) ⊗[ℚ] TensorPower ℚ i T) :=
  (TensorProduct.congr (realExteriorEquiv T 2) (realPower T i).symm).trans
    (distribBaseChange ℚ ℝ (⋀[ℚ]^2 T) (TensorPower ℚ i T)).symm

theorem realBottomEquiv_apply (i : ℕ) (x : DirectSymbol.Bottom (ℝ ⊗[ℚ] T) i) :
    realBottomEquiv T i x = realBottom T i x := rfl

theorem realBottom_bijective (i : ℕ) : Function.Bijective (realBottom T i) :=
  (realBottomEquiv T i).bijective

end IntegralCycles

#print axioms IntegralCycles.realExteriorEquiv
#print axioms IntegralCycles.realBottomEquiv_apply
#print axioms IntegralCycles.realBottom_bijective
