import GoncharovThreeLog

/-! # The exterior relation for the actual period differential in weight three -/
noncomputable section
open scoped TensorProduct Classical
open TensorProduct GoncharovPeriod
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 720

variable {F : Type} [Field F] (W : Submodule ℚ (Free F))
    (ha : Arel F ≤ W) (hc : Presentation.Compatible W)
    (d₁ : Space W →ₗ[ℚ] Square W) (hd : ∀ L, d₁ (cor W L) = cut W L)

def pairCov (a b : Module.Dual ℚ (G F)) : Module.Dual ℚ (Space W) :=
  (a.comp (sliceRight b)).comp ((logSquare W).comp d₁)

theorem br_low (a b : Module.Dual ℚ (G F)) :
    Br W d₁ (loCov W a) (loCov W b) = hiCov W (pairCov W d₁ a b) := by
  have eq (u : Square W) :
      TensorProduct.dualDistrib ℚ _ _ (loCov W a ⊗ₜ[ℚ] loCov W b) u =
        a (sliceRight b (logSquare W u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [logSquare,loCov,mul_comm]
    | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,map_add]
  exact LinearMap.ext fun z => eq (d₁ z.1)

def rawThree (x : Space W) : Three (G F) :=
  ((logSquare W).comp d₁).rTensor (G F) (mixed W (d₁ x))

theorem triple_low (x : Space W) (a b c : Module.Dual ℚ (G F)) :
    covThree a b c (rawThree W d₁ x) =
      Br W d₁ (Br W d₁ (loCov W a) (loCov W b)) (loCov W c) (x,0) := by
  rw [br_low,br_mixed,covThree,LinearMap.comp_apply,rawThree,sliceRight_map]
  rfl

include ha hd in
theorem cyclic_br (a b c : Module.Dual ℚ (V W)) :
    Br W d₁ (Br W d₁ a b) c + Br W d₁ (Br W d₁ b c) a + Br W d₁ (Br W d₁ c a) b = 0 := by
  have he : Br W d₁ (Br W d₁ c a) b = Br W d₁ b (Br W d₁ a c) := by
    rw [antisymm W ha d₁ hd _ b,antisymm W ha d₁ hd c a]
    simp only [Br,dualBracket,tmul_neg,map_neg,LinearMap.neg_comp,neg_neg]
  rw [he,antisymm W ha d₁ hd (Br W d₁ b c) a,jacobi W ha d₁ hd a b c]
  abel

include ha hd in
theorem bottom_jacobi (x : Space W) :
    altThree (G F) (rawThree W d₁ x) = 0 := by
  apply altThree_zero
  intro a b c
  rw [triple_low,triple_low,triple_low]
  exact LinearMap.congr_fun (cyclic_br W ha d₁ hd (loCov W a) (loCov W b) (loCov W c)) (x,0)

theorem base_wedge (u : Space W ⊗[ℚ] G F) :
    wedgeQ _ (((baseProject W).comp d₁).rTensor (G F) u) =
      (-(1/2):ℚ) • altThree (G F) (((logSquare W).comp d₁).rTensor (G F) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.comp_apply,
      LinearMap.comp_apply,baseProject,LinearMap.smul_apply,LinearMap.comp_apply,← smul_tmul',
      map_smul,altThree,LinearMap.comp_apply,LinearMap.rTensor_tmul]
    rfl

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.bottom_jacobi
