import Mathlib

/-! # Separation of real coordinates by the full primitive kernels

A stage records a first slot in U, its full differential d, its period p and
all the untouched tensor slots W. The proof needs no dimension bound. -/

noncomputable section
open scoped TensorProduct
namespace GoncharovSeparation

section Tensor
variable {U V P W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
    [AddCommGroup W] [Module ℝ W]
    (d : U →ₗ[ℝ] V) (p : U →ₗ[ℝ] P)

/-- The period separates the full primitive kernel after tensoring with W. -/
theorem tensor_joint (sep : ∀ u, d u = 0 → p u = 0 → u = 0)
    (z : U ⊗[ℝ] W) (hd : d.rTensor W z = 0) (hp : p.rTensor W z = 0) : z = 0 := by
  have hi : Function.Injective (d.prod p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact sep x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := W) (d.prod p) hi
  let E := TensorProduct.prodLeft ℝ ℝ V P W
  have eq : ∀ t : U ⊗[ℝ] W,
      E ((d.prod p).rTensor W t) = (d.rTensor W t, p.rTensor W t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul u w => rfl
    | add a b ha hb => simp only [map_add, ha, hb]; rfl
  apply h
  apply E.injective
  rw [eq, hd, hp, map_zero, map_zero]
  rfl

/-- An injective period on the primitive subspace gives joint injectivity
of the two maps, including in the presence of untouched tensor slots. -/
theorem tensor_injective (W : Type*) [AddCommGroup W] [Module ℝ W]
    (sep : Function.Injective (p.comp (LinearMap.ker d).subtype)) :
    Function.Injective ((d.rTensor W).prod (p.rTensor W)) := by
  have hs (u : U) (hd : d u = 0) (hp : p u = 0) : u = 0 := by
    have hu : (⟨u, hd⟩ : LinearMap.ker d) = 0 :=
      (injective_iff_map_eq_zero _).mp sep _ hp
    exact congrArg Subtype.val hu
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  exact tensor_joint d p hs z (congrArg Prod.fst hz) (congrArg Prod.snd hz)

end Tensor

/-- A block corresponds to one stage; W contains the carried slots. -/
structure Block where
  U : Type*
  V : Type*
  P : Type*
  W : Type*
  [addU : AddCommGroup U]
  [modU : Module ℝ U]
  [addV : AddCommGroup V]
  [modV : Module ℝ V]
  [addP : AddCommGroup P]
  [modP : Module ℝ P]
  [addW : AddCommGroup W]
  [modW : Module ℝ W]
  d : U →ₗ[ℝ] V
  p : U →ₗ[ℝ] P

attribute [instance] Block.addU Block.modU Block.addV Block.modV
  Block.addP Block.modP Block.addW Block.modW

def Block.Separates (b : Block) : Prop := ∀ u, b.d u = 0 → b.p u = 0 → u = 0

variable {n : ℕ} {Y D : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup D] [Module ℝ D] (B : Fin (n+1) → Block)
    (bottom : Y →ₗ[ℝ] D) (T : ∀ i, Y →ₗ[ℝ] ((B i).U ⊗[ℝ] (B i).W))

/-- The first entry is the weight-one boundary. Index i in the product
represents weight i+2, ending at weight n+2. -/
def coordinates : Y →ₗ[ℝ] D × (∀ i, (B i).P ⊗[ℝ] (B i).W) :=
  bottom.prod (LinearMap.pi fun i => ((B i).p.rTensor (B i).W).comp (T i))

theorem coordinates_injective
    (sep : ∀ i, (B i).Separates)
    (base : ∀ y, bottom y = 0 → (B 0).d.rTensor (B 0).W (T 0 y) = 0)
    (step : ∀ (i : Fin n) y, T i.castSucc y = 0 →
      (B i.succ).d.rTensor (B i.succ).W (T i.succ y) = 0)
    (top : Function.Injective (T (Fin.last n))) :
    Function.Injective (coordinates B bottom T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hb : bottom y = 0 := congrArg Prod.fst hy
  have hp (i) : (B i).p.rTensor (B i).W (T i y) = 0 :=
    congrFun (congrArg Prod.snd hy) i
  have hall (i : Fin (n+1)) : T i y = 0 := by
    induction i using Fin.induction with
    | zero => exact tensor_joint _ _ (sep 0) _ (base y hb) (hp 0)
    | succ i ih => exact tensor_joint _ _ (sep i.succ) _ (step i y ih) (hp i.succ)
  exact (injective_iff_map_eq_zero _).mp top y (hall _)

end GoncharovSeparation
#print axioms GoncharovSeparation.tensor_joint
#print axioms GoncharovSeparation.tensor_injective
#print axioms GoncharovSeparation.coordinates_injective
