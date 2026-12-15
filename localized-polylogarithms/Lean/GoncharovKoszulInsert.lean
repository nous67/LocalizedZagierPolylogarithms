import DirectSymbolPowers

/-!
# Inserting a vector into each slot of a tensor

The sum preserves the order of the original factors. On the diagonal
all k+1 summands coincide.
-/
noncomputable section
open DirectSymbol
open scoped TensorProduct Classical
namespace GoncharovKoszul
set_option maxHeartbeats 1900000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def insertAt (k : ℕ) (i : Fin (k+1)) :
    TensorPower ℝ k V →ₗ[ℝ] V →ₗ[ℝ] TensorPower ℝ (k+1) V :=
  let f := (PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V)).curryMid i
  (PiTensorProduct.lift.toLinearMap.comp f).flip

def insert (k : ℕ) : TensorPower ℝ k V →ₗ[ℝ] V →ₗ[ℝ] TensorPower ℝ (k+1) V :=
  ∑ i : Fin (k+1), insertAt k i

theorem insertAt_tprod (k : ℕ) (i : Fin (k+1)) (p : Fin k → V) (v : V) :
    insertAt k i (PiTensorProduct.tprod ℝ p) v =
      PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V) (i.insertNth v p) := by
  change PiTensorProduct.lift
    ((PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V)).curryMid i v)
    (PiTensorProduct.tprod ℝ p) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

theorem insert_pure (k : ℕ) (p v : V) :
    insert k (DirectSymbol.pure k p) v =
      ∑ i : Fin (k+1), PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V)
        (Function.update (fun _ : Fin (k+1) => p) i v) := by
  simp only [insert,LinearMap.sum_apply,DirectSymbol.pure,insertAt_tprod]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V))
    (Fin.insertNth_removeNth i v (fun _ : Fin (k+1) => p))

theorem insert_self (k : ℕ) (p : V) :
    insert k (DirectSymbol.pure k p) p = ((k:ℝ)+1) • DirectSymbol.pure (k+1) p := by
  rw [insert_pure]
  have he (i : Fin (k+1)) : Function.update (fun _ : Fin (k+1) => p) i p =
      (fun _ : Fin (k+1) => p) := Function.update_eq_self i _
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,DirectSymbol.pure,
    ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one]

end GoncharovKoszul
#print axioms GoncharovKoszul.insert
#print axioms GoncharovKoszul.insertAt_tprod
#print axioms GoncharovKoszul.insert_pure
#print axioms GoncharovKoszul.insert_self
