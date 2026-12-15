import GoncharovPeriodTestsExterior

/-! # Scalar extension on two and three local slots -/
noncomputable section
open scoped TensorProduct
open TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace GoncharovPeriod
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3400

variable {D E H : Type} [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup H] [Module ℚ H]

def extendTwo (E D : Type) [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D] :
    (E ⊗[ℚ] D) →+ (ℝ ⊗[ℚ] E) ⊗[ℝ] (ℝ ⊗[ℚ] D) :=
  (distribBaseChange ℚ ℝ E D).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.mk ℚ ℝ _ 1).toAddMonoidHom

theorem extendTwo_tmul (e : E) (x : D) :
    extendTwo E D (e ⊗ₜ[ℚ] x) = ((1:ℝ) ⊗ₜ[ℚ] e) ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] x) := rfl

def extendThree (E D : Type) [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D] :
    ((E ⊗[ℚ] D) ⊗[ℚ] D) →+ ((ℝ ⊗[ℚ] E) ⊗[ℝ] (ℝ ⊗[ℚ] D)) ⊗[ℝ] (ℝ ⊗[ℚ] D) :=
  ((distribBaseChange ℚ ℝ E D).toLinearMap.rTensor (ℝ ⊗[ℚ] D)).toAddMonoidHom.comp
    (extendTwo (E ⊗[ℚ] D) D)

theorem extendThree_tmul (z : E ⊗[ℚ] D) (x : D) :
    extendThree E D (z ⊗ₜ[ℚ] x) = extendTwo E D z ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] x) := rfl

theorem extend_exchange (z : (E ⊗[ℚ] D) ⊗[ℚ] D) :
    exchange _ _ (extendThree E D z) = extendThree E D (exchangeQ E D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u y =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul e x => rw [extendThree_tmul, extendTwo_tmul, exchange_tmul, exchangeQ_tmul, extendThree_tmul, extendTwo_tmul]

theorem extend_step (d : H →ₗ[ℚ] E ⊗[ℚ] D) (δ : (ℝ ⊗[ℚ] H) →ₗ[ℝ] (ℝ ⊗[ℚ] E) ⊗[ℝ] (ℝ ⊗[ℚ] D))
    (he : ∀ x, δ ((1 : ℝ) ⊗ₜ[ℚ] x) = extendTwo E D (d x))
    (z : H ⊗[ℚ] D) :
    δ.rTensor _ (extendTwo H D z) = extendThree E D (d.rTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul h x =>
    rw [extendTwo_tmul, LinearMap.rTensor_tmul, he, LinearMap.rTensor_tmul, extendThree_tmul]

def extendAlt (D : Type) [AddCommGroup D] [Module ℚ D] (n : ℕ) :
    (⋀[ℚ]^n D) →ₗ[ℚ] (⋀[ℝ]^n (ℝ ⊗[ℚ] D)) :=
  ((IntegralCycles.realExteriorEquiv D n).symm.toLinearMap.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ ℝ _ 1)

theorem extendAlt_pure (n : ℕ) (v : Fin n → D) :
    extendAlt D n (exteriorPower.ιMulti ℚ n v) =
      exteriorPower.ιMulti ℝ n (fun j => (1:ℝ) ⊗ₜ[ℚ] v j) :=
  (IntegralCycles.realExteriorEquiv D n).symm_apply_eq.mpr
    (IntegralCycles.realExterior_pure D n v).symm

theorem extend_boundary (d : H →ₗ[ℚ] ⋀[ℚ]^2 D)
    (δ : (ℝ ⊗[ℚ] H) →ₗ[ℝ] ⋀[ℝ]^2 (ℝ ⊗[ℚ] D))
    (he : ∀ x, δ ((1:ℝ) ⊗ₜ[ℚ] x) = extendAlt D 2 (d x))
    (z : H ⊗[ℚ] D) :
    GoncharovKoszul.wedge _ (δ.rTensor _ (extendTwo H D z)) =
      extendAlt D 3 (wedgeQ D (d.rTensor D z)) := by
  have h (p : D) (t : ⋀[ℚ]^2 D) :
      GoncharovKoszul.wedge _ (extendAlt D 2 t ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] p)) =
        extendAlt D 3 (wedgeQ D (t ⊗ₜ[ℚ] p)) := by
    have ht : t ∈ Submodule.span ℚ (Set.range (exteriorPower.ιMulti ℚ 2 (M:=D))) := by
      rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, add_tmul, ha, hb]
    | smul c a _ ha =>
      rw [map_smul, ← smul_one_smul ℝ c (extendAlt D 2 a),
        ← smul_tmul', map_smul, ha, smul_one_smul,
        ← smul_tmul', map_smul, map_smul]
    | mem a ha =>
      obtain ⟨v,rfl⟩ := ha
      rw [show v = ![v 0,v 1] by funext j; fin_cases j <;> rfl]
      rw [wedgeQ_tmul, extendAlt_pure, extendAlt_pure]
      have h₂ : (fun j => (1:ℝ) ⊗ₜ[ℚ] ![v 0, v 1] j) =
          ![(1:ℝ) ⊗ₜ[ℚ] v 0, (1:ℝ) ⊗ₜ[ℚ] v 1] := by
        funext j; fin_cases j <;> rfl
      rw [h₂, GoncharovKoszul.wedge_apply]
      apply congrArg (exteriorPower.ιMulti ℝ 3 (M := ℝ ⊗[ℚ] D))
      funext j; fin_cases j <;> rfl
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [extendTwo_tmul, LinearMap.rTensor_tmul, he, LinearMap.rTensor_tmul, h]

end GoncharovPeriod
#print axioms GoncharovPeriod.extend_exchange
#print axioms GoncharovPeriod.extend_step
#print axioms GoncharovPeriod.extend_boundary

