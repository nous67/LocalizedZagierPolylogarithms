import GoncharovPeriodTestsSwap
import GoncharovPeriodMap

/-!
# Adjacent transpositions and one exterior test commute with tail formation
-/
noncomputable section
open scoped TensorProduct
open TensorProduct GoncharovTensor
namespace GoncharovPeriod
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 680
set_option maxRecDepth 3600

variable {D E H : Type*} [AddCommGroup D] [Module ℝ D]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H] {r : ℕ}

theorem append_snoc (v : Fin r → D) (x : D) :
    append D r (x ⊗ₜ[ℝ] tensorOf v) = tensorOf (Fin.snoc v x) :=
  (separate D r).symm_apply_eq.mpr (split_snoc v x).symm

theorem map_join (f : E →ₗ[ℝ] H) (z : (E ⊗[ℝ] D) ⊗[ℝ] TensorPower ℝ r D) :
    f.rTensor _ (join E D r z) = join H D r (((f.rTensor D).rTensor _) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul e d => rw [join_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, join_tmul]

theorem swap_join (z : (E ⊗[ℝ] D) ⊗[ℝ] TensorPower ℝ r D) (i j : Fin r) :
    (tailPerm D (Equiv.swap i.castSucc j.castSucc)).lTensor E (join E D r z) =
      join E D r ((tailPerm D (Equiv.swap i j)).lTensor _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul e d =>
      induction w using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | smul_tprod c v =>
        simp only [tmul_smul, map_smul, join_tmul, LinearMap.lTensor_tmul,
          append_snoc, tailPerm_apply, snoc_swap]

/-- Exchange the two logarithms extracted in consecutive applications of the differential. -/
def exchange (E D : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D] :
    Module.End ℝ ((E ⊗[ℝ] D) ⊗[ℝ] D) :=
  (TensorProduct.assoc ℝ E D D).symm.toLinearMap.comp
    (((TensorProduct.comm ℝ D D).toLinearMap.lTensor E).comp
      (TensorProduct.assoc ℝ E D D).toLinearMap)

theorem exchange_tmul (e : E) (x y : D) :
    exchange E D ((e ⊗ₜ[ℝ] x) ⊗ₜ[ℝ] y) = (e ⊗ₜ[ℝ] y) ⊗ₜ[ℝ] x := rfl

theorem swap_join_last (z : ((E ⊗[ℝ] D) ⊗[ℝ] D) ⊗[ℝ] TensorPower ℝ r D) :
    (tailPerm D (Equiv.swap (Fin.last r).castSucc (Fin.last (r+1)))).lTensor E
        (join E D (r+1) (join (E ⊗[ℝ] D) D r z)) =
      join E D (r+1) (join (E ⊗[ℝ] D) D r ((exchange E D).rTensor _ z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul t d =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul e d' =>
        induction w using PiTensorProduct.induction_on with
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | smul_tprod c v =>
          simp only [tmul_smul, map_smul, join_tmul, LinearMap.lTensor_tmul,
            LinearMap.rTensor_tmul, exchange_tmul, append_snoc, tailPerm_apply, snoc_swap_last]

theorem boundary_join (z : ((⋀[ℝ]^2 D) ⊗[ℝ] D) ⊗[ℝ] TensorPower ℝ r D) :
    GoncharovKoszul.boundary D r (join (⋀[ℝ]^2 D) D r z) =
      (GoncharovKoszul.wedge D).rTensor _ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul e d =>
      rw [join_tmul, GoncharovKoszul.boundary, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.lTensor_tmul, split_append]
      rfl

end GoncharovPeriod

#print axioms GoncharovPeriod.swap_join
#print axioms GoncharovPeriod.swap_join_last
#print axioms GoncharovPeriod.boundary_join
