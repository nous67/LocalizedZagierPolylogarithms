import GoncharovFullJacobi
import GoncharovFullSymbolMaps

/-!
# A mixed cut on a truncated primitive has a primitive first factor

Contracting the logarithmic component against any covector gives a
derivation on the truncated dual bracket by the full Jacobi law. Thus every
such contraction of the mixed cut preserves truncated primitivity. Algebraic
tensor separation upgrades this assertion to membership in the tensor of
the actual primitive subspace, with no finite dimensionality assumption.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3800

section
variable {X Y Z : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup Z] [Module ℚ Z]

def sliceRight (g : Module.Dual ℚ Y) : X ⊗[ℚ] Y →ₗ[ℚ] X :=
  (TensorProduct.rid ℚ X).toLinearMap.comp (TensorProduct.map LinearMap.id g)

@[simp] theorem sliceRight_tmul (g : Module.Dual ℚ Y) (x : X) (y : Y) :
    sliceRight g (x ⊗ₜ[ℚ] y) = g y • x := by simp [sliceRight]

theorem sliceRight_map (g : Module.Dual ℚ Y) (A : X →ₗ[ℚ] Z) (x : X ⊗[ℚ] Y) :
    sliceRight g (A.rTensor Y x) = A (sliceRight g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [LinearMap.rTensor_tmul,sliceRight_tmul,sliceRight_tmul,map_smul]
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]

theorem sliceRight_ext (u v : X ⊗[ℚ] Y)
    (h : ∀ g : Module.Dual ℚ Y, sliceRight g u = sliceRight g v) : u = v := by
  let b := Module.Free.chooseBasis ℚ X
  let c := Module.Free.chooseBasis ℚ Y
  apply (b.tensorProduct c).repr.injective
  apply Finsupp.ext
  rintro ⟨i,j⟩
  have he (w : X ⊗[ℚ] Y) : (b.tensorProduct c).repr w (i,j) =
      b.coord i (sliceRight (c.coord j) w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Module.Basis.coord_apply]
    | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,map_add,map_add]
  rw [he,he,h]

end

variable {F : Type} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)
    (hc : Presentation.Compatible W) (d₁ : Space W →ₗ[ℚ] Square W)
    (hd : ∀ L, d₁ (cor W L) = cut W L)

def hiCov (a : Module.Dual ℚ (Space W)) : Module.Dual ℚ (V W) :=
  a.comp (LinearMap.fst ℚ _ _)

def loCov (g : Module.Dual ℚ (G F)) : Module.Dual ℚ (V W) :=
  g.comp (LinearMap.snd ℚ _ _)

include hd in
theorem br_hi (a b : Module.Dual ℚ (Space W)) :
    Br W d₁ (hiCov W a) (hiCov W b) =
      hiCov W (dualBracket (truncated W ha hc).d a b) := by
  let P := TensorProduct.map (LinearMap.fst ℚ (Space W) (G F)) (LinearMap.fst ℚ (Space W) (G F))
  have he : P.comp d₁ = (truncated W ha hc).d := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply,hd]
    exact (project_cut W ha L).trans (Presentation.descend_cor W hc L).symm
  have eq (u : Square W) :
      TensorProduct.dualDistrib ℚ _ _ (hiCov W a ⊗ₜ[ℚ] hiCov W b) u =
      TensorProduct.dualDistrib ℚ _ _ (a ⊗ₜ[ℚ] b) (P u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [P,hiCov]
    | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  apply LinearMap.ext
  intro z
  change TensorProduct.dualDistrib ℚ _ _ (hiCov W a ⊗ₜ[ℚ] hiCov W b) (d₁ z.1) =
    TensorProduct.dualDistrib ℚ _ _ (a ⊗ₜ[ℚ] b) ((truncated W ha hc).d z.1)
  rw [eq,← he,LinearMap.comp_apply]

def mixedCov (a : Module.Dual ℚ (Space W)) (g : Module.Dual ℚ (G F)) :
    Module.Dual ℚ (Space W) :=
  a.comp ((sliceRight g).comp ((mixed W).comp d₁))

theorem br_mixed (a : Module.Dual ℚ (Space W)) (g : Module.Dual ℚ (G F)) :
    Br W d₁ (hiCov W a) (loCov W g) = hiCov W (mixedCov W d₁ a g) := by
  have eq (u : Square W) :
      TensorProduct.dualDistrib ℚ _ _ (hiCov W a ⊗ₜ[ℚ] loCov W g) u =
        a (sliceRight g (mixed W u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mixed,hiCov,loCov,mul_comm]
    | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,map_add]
  exact LinearMap.ext fun z => eq (d₁ z.1)

include hd in
theorem mixed_primitive (x : Space W) (hx : (truncated W ha hc).d x = 0)
    (g : Module.Dual ℚ (G F)) :
    (truncated W ha hc).d (sliceRight g (mixed W (d₁ x))) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [primitive_iff]
  intro a b
  have h := jacobi W ha d₁ hd (hiCov W a) (hiCov W b) (loCov W g)
  rw [br_hi W ha hc d₁ hd a b,br_mixed W d₁ a g,br_mixed W d₁ b g,
    br_hi W ha hc d₁ hd,br_mixed W d₁,br_hi W ha hc d₁ hd] at h
  have hs := LinearMap.congr_fun h (x,0)
  change dualBracket _ a (mixedCov W d₁ b g) x =
    dualBracket (truncated W ha hc).d a b (sliceRight g (mixed W (d₁ x))) +
      dualBracket _ b (mixedCov W d₁ a g) x at hs
  have hz (u v : Module.Dual ℚ (Space W)) : dualBracket (truncated W ha hc).d u v x = 0 := by
    rw [dualBracket,LinearMap.comp_apply,hx,map_zero]
  rw [hz a (mixedCov W d₁ b g),hz b (mixedCov W d₁ a g),add_zero] at hs
  exact hs.symm

include hd in
theorem mixed_mem (m : ℕ) (x : (truncated W ha hc).K (m+1+2))
    (hw : mixed W (d₁ x.val) ∈ LinearMap.range
      (((truncated W ha hc).weights (m+2)).subtype.rTensor (G F))) :
    mixed W (d₁ x.val) ∈ LinearMap.range
      (((truncated W ha hc).K (m+2)).subtype.rTensor (G F)) := by
  let B := truncated W ha hc
  let z := mixed W (d₁ x.val)
  refine ⟨(projectK B m).rTensor (G F) z,?_⟩
  apply sliceRight_ext
  intro g
  rw [sliceRight_map,sliceRight_map]
  have hw' : sliceRight g z ∈ B.weights (m+2) := by
    obtain ⟨u,hu⟩ := hw
    rw [show z = _ from hu.symm,sliceRight_map]
    exact (sliceRight g u).property
  exact B.projK_fix _ _ hw' (mixed_primitive W ha hc d₁ hd x.val x.property.2 g)

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.mixed_primitive
#print axioms GoncharovCut.Presentation.Full.mixed_mem
