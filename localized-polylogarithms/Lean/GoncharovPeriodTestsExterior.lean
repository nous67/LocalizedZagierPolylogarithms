import GoncharovPeriodTests
import ZagierExteriorEquiv

/-! # Local rational exterior equations and the extension of scalars -/

noncomputable section
open scoped TensorProduct
open TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace GoncharovPeriod
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3200

variable {D E : Type*} [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]

abbrev pairQ (x y : D) : ⋀[ℚ]^2 D := exteriorPower.ιMulti ℚ 2 ![x,y]

theorem pairQ_swap (x y : D) : pairQ x y = -pairQ y x := by
  have h := (exteriorPower.ιMulti ℚ 2 (M := D)).map_swap ![y,x] (show (0 : Fin 2) ≠ 1 by decide)
  have eq : ![y,x] ∘ Equiv.swap 0 1 = ![x,y] := by funext i; fin_cases i <;> simp
  rw [eq] at h
  exact h

def pairQuotient (D : Type*) [AddCommGroup D] [Module ℚ D] :
    D ⊗[ℚ] D →ₗ[ℚ] ⋀[ℚ]^2 D :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (pairQ (D:=D))
    (fun _ _ _ => AlternatingMap.map_vecCons_add _ _ _ _)
    (fun _ _ _ => AlternatingMap.map_vecCons_smul _ _ _ _)
    (fun x y z => by
      rw [pairQ_swap x, pairQ_swap x y, pairQ_swap x z, ← neg_add]
      exact congrArg Neg.neg (AlternatingMap.map_vecCons_add _ _ _ _))
    (fun c x y => by
      rw [pairQ_swap x, pairQ_swap x y, smul_neg]
      exact congrArg Neg.neg (AlternatingMap.map_vecCons_smul _ _ _ _)))

def tailWedgeQ (E D : Type*) [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D] :
    (E ⊗[ℚ] D) ⊗[ℚ] D →ₗ[ℚ] E ⊗[ℚ] (⋀[ℚ]^2 D) :=
  ((pairQuotient D).lTensor E).comp (TensorProduct.assoc ℚ E D D).toLinearMap

theorem tailWedgeQ_tmul (e : E) (x y : D) :
    tailWedgeQ E D ((e ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y) = e ⊗ₜ[ℚ] pairQ x y := rfl

def wedgeQ (D : Type*) [AddCommGroup D] [Module ℚ D] :
    (⋀[ℚ]^2 D) ⊗[ℚ] D →ₗ[ℚ] ⋀[ℚ]^3 D :=
  TensorProduct.lift (LinearMap.flip
    (exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
      (exteriorPower.ιMulti ℚ 3 (M := D)).curryLeft))

theorem wedgeQ_tmul (x y z : D) :
    wedgeQ D (pairQ x y ⊗ₜ[ℚ] z) = exteriorPower.ιMulti ℚ 3 ![z,x,y] := by
  simp [wedgeQ, pairQ]

private def altPair (D : Type*) [AddCommGroup D] [Module ℚ D] :
    D [⋀^Fin 2]→ₗ[ℚ] (D ⊗[ℚ] D) where
  toFun v := v 0 ⊗ₜ[ℚ] v 1 - v 1 ⊗ₜ[ℚ] v 0
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update, add_tmul, tmul_add] <;> abel
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update, tmul_smul, smul_tmul', smul_sub]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have he : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact h.symm
    rw [he, sub_self]

def exchangeQ (E D : Type*) [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D] :
    Module.End ℚ ((E ⊗[ℚ] D) ⊗[ℚ] D) :=
  (TensorProduct.assoc ℚ E D D).symm.toLinearMap.comp
    (((TensorProduct.comm ℚ D D).toLinearMap.lTensor E).comp
      (TensorProduct.assoc ℚ E D D).toLinearMap)

theorem exchangeQ_tmul (e : E) (x y : D) :
    exchangeQ E D ((e ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y) = (e ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] x := rfl

theorem exchangeQ_of_wedge (z : (E ⊗[ℚ] D) ⊗[ℚ] D) (h : tailWedgeQ E D z = 0) :
    exchangeQ E D z = z := by
  let f := ((TensorProduct.assoc ℚ E D D).symm.toLinearMap).comp
    ((exteriorPower.alternatingMapLinearEquiv (altPair D)).lTensor E)
  have hf (t : (E ⊗[ℚ] D) ⊗[ℚ] D) :
      f (tailWedgeQ E D t) = t - exchangeQ E D t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]; abel
    | tmul u y =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb, map_add]; abel
      | tmul e x =>
        rw [tailWedgeQ_tmul, exchangeQ_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          pairQ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        change (TensorProduct.assoc ℚ E D D).symm
          (e ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] x)) = _
        rw [tmul_sub, map_sub]
        rfl
  have he := hf z
  rw [h, map_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

end GoncharovPeriod

#print axioms GoncharovPeriod.exchangeQ_of_wedge
#print axioms GoncharovPeriod.wedgeQ_tmul
