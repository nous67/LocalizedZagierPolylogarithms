import GoncharovCoordinateTests

/-!
# The last two tensor slots

The recursive period coordinates attach every new logarithm at the end.
An adjacent swap either acts entirely on an earlier tail or exchanges
the last two logarithms.
-/
noncomputable section
open scoped TensorProduct
open TensorProduct GoncharovTensor
namespace GoncharovPeriod
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {D : Type*} [AddCommGroup D] [Module ℝ D] {r : ℕ}

abbrev tensorOf (v : Fin r → D) : TensorPower ℝ r D :=
  PiTensorProduct.tprod ℝ (s := fun _ : Fin r => D) v

theorem split_snoc (v : Fin r → D) (x : D) :
    GoncharovKoszul.split r (tensorOf (Fin.snoc v x)) = x ⊗ₜ[ℝ] tensorOf v := by
  have hm : TensorPower.mulEquiv (n:=r) (m:=1)
      (tensorOf v ⊗ₜ[ℝ] tensorOf (fun _ : Fin 1 => x)) = tensorOf (Fin.snoc v x) := by
    simpa only [TensorPower.gMul_def, Fin.append_right_eq_snoc] using
      TensorPower.tprod_mul_tprod ℝ v (fun _ : Fin 1 => x)
  rw [← hm, GoncharovKoszul.split, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  simp [tensorOf]

omit [AddCommGroup D] [Module ℝ D] in
theorem snoc_swap (v : Fin r → D) (x : D) (i j : Fin r) :
    (Fin.snoc v x : Fin (r+1) → D) ∘ Equiv.swap i.castSucc j.castSucc =
      Fin.snoc (v ∘ Equiv.swap i j) x := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [Equiv.swap_apply_def, (Fin.castSucc_ne_last i).symm, (Fin.castSucc_ne_last j).symm]
  · by_cases hi : l = i
    · subst l; simp
    · by_cases hj : l = j
      · subst l; simp
      · simp [Equiv.swap_apply_def, hi, hj]

omit [AddCommGroup D] [Module ℝ D] in
theorem snoc_swap_last (v : Fin r → D) (x y : D) :
    (Fin.snoc (Fin.snoc v x) y : Fin (r+2) → D) ∘
        Equiv.swap (Fin.last r).castSucc (Fin.last (r+1)) =
      Fin.snoc (Fin.snoc v y) x := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) l
    · simp
    · simp [Equiv.swap_apply_def]

end GoncharovPeriod
#print axioms GoncharovPeriod.split_snoc
#print axioms GoncharovPeriod.snoc_swap
#print axioms GoncharovPeriod.snoc_swap_last
