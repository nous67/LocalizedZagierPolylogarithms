import DirectSymbolPowers

/-!
# Contraction of tensor powers by a real linear form

Evaluate the first r−s factors against the form and keep the last s
factors, in order. For s larger than r the map is defined to be zero.
-/
noncomputable section
open DirectSymbol
open scoped TensorProduct Classical
namespace GoncharovTensor
set_option maxHeartbeats 1900000

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ)

def contractForm (r s : ℕ) (h : s ≤ r) :
    MultilinearMap ℝ (fun _ : Fin r => E) (TensorPower ℝ s E) :=
  let a := (MultilinearMap.mkPiAlgebra ℝ (Fin (r-s)) ℝ).compLinearMap (fun _ => L)
  let b := PiTensorProduct.tprod ℝ (s := fun _ : Fin s => E)
  let e : Fin (r-s) ⊕ Fin s ≃ Fin r := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h))
  (TensorProduct.lid ℝ (TensorPower ℝ s E)).toLinearMap.compMultilinearMap
    ((a.domCoprod b).domDomCongr e)

def contract (r s : ℕ) : TensorPower ℝ r E →ₗ[ℝ] TensorPower ℝ s E :=
  if h : s ≤ r then PiTensorProduct.lift (contractForm L r s h) else 0

theorem contract_tprod (r s : ℕ) (h : s ≤ r) (p : Fin r → E) :
    contract L r s (PiTensorProduct.tprod ℝ p) =
      let e : Fin (r-s) ⊕ Fin s ≃ Fin r := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h))
      (∏ j : Fin (r-s), L (p (e (.inl j)))) •
        PiTensorProduct.tprod ℝ (fun j : Fin s => p (e (.inr j))) := by
  rw [contract,dif_pos h,PiTensorProduct.lift.tprod]
  rfl

theorem contract_pure (r s : ℕ) (h : s ≤ r) (p : E) :
    contract L r s (pure r p) = L p ^ (r-s) • pure s p := by
  rw [DirectSymbol.pure,contract_tprod L r s h]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,DirectSymbol.pure]

theorem contract_of_lt {r s : ℕ} (h : r < s) : contract L r s = 0 := by
  rw [contract,dif_neg (not_le.mpr h)]

end GoncharovTensor
#print axioms GoncharovTensor.contract
#print axioms GoncharovTensor.contract_tprod
#print axioms GoncharovTensor.contract_pure
#print axioms GoncharovTensor.contract_of_lt
