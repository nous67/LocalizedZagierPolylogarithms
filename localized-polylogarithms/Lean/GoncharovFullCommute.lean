import GoncharovFullMixed
import GoncharovPeriodTestsExterior

/-!
# Commuting logarithmic contractions

Two logarithm covectors need not commute as tests on the full coalgebra.
Their bracket tests only the higher-weight component. Consequently the
Jacobi defect of the two mixed contractions vanishes on the truncated
primitive kernel. Symmetry of all double contractions kills the exterior
product of the corresponding two tensor slots.
-/
noncomputable section
open scoped TensorProduct
open GoncharovPeriod
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3200

variable {F : Type} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)
    (hc : Presentation.Compatible W) (d₁ : Space W →ₗ[ℚ] Square W)
    (hd : ∀ L, d₁ (cor W L) = cut W L)

include hd in
theorem mixed_comm (x : Space W) (hx : (truncated W ha hc).d x = 0)
    (g h : Module.Dual ℚ (G F)) :
    sliceRight g (mixed W (d₁ (sliceRight h (mixed W (d₁ x))))) =
      sliceRight h (mixed W (d₁ (sliceRight g (mixed W (d₁ x))))) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro a
  let b := (Br W d₁ (loCov W g) (loCov W h)).comp
    (LinearMap.inl ℚ (Space W) (G F))
  have hb : Br W d₁ (loCov W g) (loCov W h) = hiCov W b := LinearMap.ext fun _ => rfl
  have hJ := jacobi W ha d₁ hd (hiCov W a) (loCov W g) (loCov W h)
  rw [hb,br_hi W ha hc d₁ hd,br_mixed W d₁ a g,br_mixed W d₁ a h,
    br_mixed W d₁, antisymm W ha d₁ hd (loCov W g),br_mixed W d₁] at hJ
  have hs := LinearMap.congr_fun hJ (x,0)
  change dualBracket (truncated W ha hc).d a b x =
    a (sliceRight g (mixed W (d₁ (sliceRight h (mixed W (d₁ x)))))) +
    -a (sliceRight h (mixed W (d₁ (sliceRight g (mixed W (d₁ x)))))) at hs
  rw [dualBracket,LinearMap.comp_apply,hx,map_zero,← sub_eq_add_neg] at hs
  rw [map_sub]
  exact hs.symm

section
variable {E D : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D]

theorem exchange_slice (z : (E ⊗[ℚ] D) ⊗[ℚ] D) (g h : Module.Dual ℚ D) :
    sliceRight g (sliceRight h (exchangeQ E D z)) = sliceRight h (sliceRight g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
  | tmul u y =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [TensorProduct.add_tmul,map_add,map_add,map_add,hx,hz,map_add,map_add]
    | tmul e x =>
      rw [exchangeQ_tmul,sliceRight_tmul,sliceRight_tmul,map_smul,map_smul,
        sliceRight_tmul,sliceRight_tmul,smul_comm]

theorem tailWedge_exchange (z : (E ⊗[ℚ] D) ⊗[ℚ] D) :
    tailWedgeQ E D (exchangeQ E D z) = -tailWedgeQ E D z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,neg_add]
  | tmul u y =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [TensorProduct.add_tmul,map_add,map_add,hx,hz,map_add,neg_add]
    | tmul e x =>
      rw [exchangeQ_tmul,tailWedgeQ_tmul,tailWedgeQ_tmul,pairQ_swap y x,
        TensorProduct.tmul_neg]

theorem tail_of_slices (z : (E ⊗[ℚ] D) ⊗[ℚ] D)
    (he : ∀ g h : Module.Dual ℚ D, sliceRight g (sliceRight h z) =
      sliceRight h (sliceRight g z)) : tailWedgeQ E D z = 0 := by
  have hs : exchangeQ E D z = z := by
    apply sliceRight_ext
    intro h
    apply sliceRight_ext
    intro g
    rw [exchange_slice,he]
  have ht := tailWedge_exchange z
  rw [hs,eq_neg_iff_add_eq_zero,← two_smul ℚ] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

end
end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.mixed_comm
#print axioms GoncharovCut.Presentation.Full.tail_of_slices
