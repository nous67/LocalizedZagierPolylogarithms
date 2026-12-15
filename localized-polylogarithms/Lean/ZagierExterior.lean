import ZagierTensor
import DirectSymbolPowers

/-!
# Real scalar extension of the exterior row

The alternating inclusion into the tensor power has a left inverse in
characteristic zero. Compose this inclusion with the inverse of the tensor
comparison and the rational exterior projection, dividing by the factorial.
The resulting map compares the bottom row on arbitrary pure generators.
No finite-dimensionality assumption on the logarithm space is needed.
-/
noncomputable section
open scoped TensorProduct
open PiTensorProduct (tprod)
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace IntegralCycles
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (T : Type*) [AddCommGroup T] [Module ℚ T]

theorem splitPower_tprod (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (n : ℕ) (v : Fin (n+1) → M) :
    splitPower K M n (tprod K v) =
      (tprod K (fun j : Fin n => v (Fin.castAdd 1 j))) ⊗ₜ[K] v (Fin.natAdd n (0 : Fin 1)) := by
  have h : TensorPower.mulEquiv
      ((tprod K (fun j : Fin n => v (Fin.castAdd 1 j))) ⊗ₜ[K]
        (tprod K (fun j : Fin 1 => v (Fin.natAdd n j)))) = tprod K v := by
    refine (TensorPower.tprod_mul_tprod K (fun j : Fin n => v (Fin.castAdd 1 j))
      (fun j : Fin 1 => v (Fin.natAdd n j))).trans ?_
    rw [Fin.append_castAdd_natAdd]
  rw [← h,splitPower,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.lTensor_tmul,PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem realPower_tprod (n : ℕ) (v : Fin n → T) :
    realPower T n ((1 : ℝ) ⊗ₜ[ℚ] tprod ℚ v) =
      tprod ℝ (fun j => (1 : ℝ) ⊗ₜ[ℚ] v j) := by
  induction n with
  | zero =>
    rw [realPower,LinearEquiv.trans_apply,baseChange_pure,
      PiTensorProduct.isEmptyEquiv_apply_tprod,LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.rid_tmul,one_smul,LinearEquiv.symm_apply_eq,
      PiTensorProduct.isEmptyEquiv_apply_tprod]
  | succ n ih =>
    rw [realPower,LinearEquiv.trans_apply,baseChange_pure,splitPower_tprod,
      LinearEquiv.trans_apply,distribute_tmul,LinearEquiv.trans_apply,LinearEquiv.rTensor_tmul,
      ih,LinearEquiv.symm_apply_eq,splitPower_tprod]

/-- The quotient from a tensor power to the exterior power. -/
def exteriorProjection (n : ℕ) : TensorPower ℚ n T →ₗ[ℚ] ⋀[ℚ]^n T :=
  PiTensorProduct.lift (exteriorPower.ιMulti ℚ n).toMultilinearMap

theorem exteriorProjection_tprod (n : ℕ) (v : Fin n → T) :
    exteriorProjection T n (tprod ℚ v) = exteriorPower.ιMulti ℚ n v :=
  PiTensorProduct.lift.tprod v

def realExterior (n : ℕ) :
    (⋀[ℝ]^n (ℝ ⊗[ℚ] T)) →ₗ[ℝ] ℝ ⊗[ℚ] (⋀[ℚ]^n T) :=
  (n.factorial : ℝ)⁻¹ • (((exteriorProjection T n).baseChange ℝ).comp
    ((realPower T n).symm.toLinearMap.comp
      (exteriorPower.toTensorPower ℝ (ℝ ⊗[ℚ] T) n)))

theorem realExterior_pure (n : ℕ) (v : Fin n → T) :
    realExterior T n (exteriorPower.ιMulti ℝ n (fun j => (1 : ℝ) ⊗ₜ[ℚ] v j)) =
      (1 : ℝ) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ n v := by
  rw [realExterior,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,exteriorPower.toTensorPower_apply_ιMulti,map_sum,map_sum]
  have h (σ : Equiv.Perm (Fin n)) :
      (exteriorProjection T n).baseChange ℝ ((realPower T n).symm
        (Equiv.Perm.sign σ • tprod ℝ (fun j => (1 : ℝ) ⊗ₜ[ℚ] v (σ j)))) =
          (1 : ℝ) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ n v := by
    rw [Units.smul_def,map_zsmul,map_zsmul,← realPower_tprod T n (fun j => v (σ j)),
      LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul,exteriorProjection_tprod,
      show (fun j => v (σ j)) = v ∘ σ from rfl, AlternatingMap.map_perm]
    change Equiv.Perm.sign σ •
        (TensorProduct.mk ℚ ℝ _ 1 (Equiv.Perm.sign σ • exteriorPower.ιMulti ℚ n v)) = _
    rw [Units.smul_def,Units.smul_def,map_zsmul]
    change Equiv.Perm.sign σ • (Equiv.Perm.sign σ •
      ((1 : ℝ) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ n v)) = _
    rw [smul_smul,Int.units_mul_self,one_smul]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

theorem realExterior_pair (q p : T) :
    realExterior T 2 (exteriorPower.ιMulti ℝ 2 ![(1 : ℝ) ⊗ₜ[ℚ] q, (1 : ℝ) ⊗ₜ[ℚ] p]) =
      (1 : ℝ) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 2 ![q,p] := by
  have h : ![(1 : ℝ) ⊗ₜ[ℚ] q, (1 : ℝ) ⊗ₜ[ℚ] p] =
      fun j => (1 : ℝ) ⊗ₜ[ℚ] (![q,p] j) := by
    funext j
    fin_cases j <;> rfl
  rw [h,realExterior_pure]

/-- Reassemble the exterior square and the ordinary logarithmic tail. -/
def realBottom (i : ℕ) : DirectSymbol.Bottom (ℝ ⊗[ℚ] T) i →ₗ[ℝ]
    ℝ ⊗[ℚ] ((⋀[ℚ]^2 T) ⊗[ℚ] TensorPower ℚ i T) :=
  (distribBaseChange ℚ ℝ (⋀[ℚ]^2 T) (TensorPower ℚ i T)).symm.toLinearMap.comp
    (TensorProduct.map (realExterior T 2) (realPower T i).symm.toLinearMap)

theorem realBottom_diag (i : ℕ) (q p : T) :
    realBottom T i (DirectSymbol.bottom i ((1 : ℝ) ⊗ₜ[ℚ] q) ((1 : ℝ) ⊗ₜ[ℚ] p)) =
      (1 : ℝ) ⊗ₜ[ℚ] (exteriorPower.ιMulti ℚ 2 ![q,p] ⊗ₜ[ℚ] tprod ℚ (fun _ : Fin i => p)) := by
  rw [realBottom,DirectSymbol.bottom,DirectSymbol.pure,LinearMap.comp_apply,
    TensorProduct.map_tmul,realExterior_pair,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    ← realPower_diag,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_eq,distribute_tmul]

end IntegralCycles
#print axioms IntegralCycles.realPower_tprod
#print axioms IntegralCycles.realExterior_pure
#print axioms IntegralCycles.realExterior_pair
#print axioms IntegralCycles.realBottom_diag
