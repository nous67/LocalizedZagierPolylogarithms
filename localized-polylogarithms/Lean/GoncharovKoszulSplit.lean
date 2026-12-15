import DirectSymbolPowers

/-!
# Separating one slot of a diagonal tensor

We take the last factor to the front. On a pure power this gives the
original vector tensored with the shorter power.
-/
noncomputable section
open scoped TensorProduct

namespace GoncharovKoszul
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def split (k : ℕ) : TensorPower ℝ (k+1) V →ₗ[ℝ] V ⊗[ℝ] TensorPower ℝ k V :=
  (TensorProduct.comm ℝ (TensorPower ℝ k V) V).toLinearMap.comp
    ((TensorProduct.map LinearMap.id
      (PiTensorProduct.subsingletonEquiv (R:=ℝ) (M:=V) (0 : Fin 1)).toLinearMap).comp
        (TensorPower.mulEquiv (n:=k) (m:=1)).symm.toLinearMap)

theorem split_pure (k : ℕ) (p : V) :
    split k (DirectSymbol.pure (k+1) p) = p ⊗ₜ[ℝ] DirectSymbol.pure k p := by
  simp [split, DirectSymbol.pure, TensorPower.mulEquiv, PiTensorProduct.reindex_symm]

end GoncharovKoszul
#print axioms GoncharovKoszul.split_pure
