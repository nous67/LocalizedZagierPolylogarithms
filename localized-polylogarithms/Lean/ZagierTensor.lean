import IntegralCycles

/-!
# Separation for symbols with a rational tensor tail

The boundary and period are jointly injective after real scalar extension.
Tensor that joint map with the real extension of a rational vector space.
The distributivity isomorphisms for products and scalar extension then
give the two extended maps separately. The tail can have infinite dimension.
-/

noncomputable section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace IntegralCycles
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

section Real

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (f : A →ₗ[ℝ] B) (g : A →ₗ[ℝ] C) (X : Type*) [AddCommGroup X] [Module ℝ X]

theorem prod_tensor (x : A ⊗[ℝ] X) :
    TensorProduct.prodLeft ℝ ℝ B C X (((f.prod g).rTensor X) x) =
      ((f.rTensor X) x, (g.rTensor X) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul a b => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]; rfl

theorem joint_tensor (h : ∀ a, f a = 0 → g a = 0 → a = 0)
    (x : A ⊗[ℝ] X) (hf : f.rTensor X x = 0) (hg : g.rTensor X x = 0) : x = 0 := by
  have hi : Function.Injective (f.prod g) := by
    intro a b he
    apply sub_eq_zero.mp
    apply h <;> rw [map_sub, sub_eq_zero]
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := X) (f.prod g) hi
  apply (TensorProduct.prodLeft ℝ ℝ B C X).injective
  rw [prod_tensor, hf, hg, map_zero, map_zero]
  rfl

end Real

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℝ W]
    (d : U →ₗ[ℚ] V) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W)
    (T : Type*) [AddCommGroup T] [Module ℚ T]

theorem distribute_tmul (r : ℝ) (u : U) (t : T) :
    distribBaseChange ℚ ℝ U T (r ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] t)) =
      (r ⊗ₜ[ℚ] u) ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] t) := rfl

theorem distribute_boundary (x : ℝ ⊗[ℚ] (U ⊗[ℚ] T)) :
    (d.baseChange ℝ).rTensor (ℝ ⊗[ℚ] T) (distribBaseChange ℚ ℝ U T x) =
      distribBaseChange ℚ ℝ V T ((d.rTensor T).baseChange ℝ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul u t => rfl

/-- Append the tail after applying the period to the symbol factor. -/
def tensorPeriod : (ℝ ⊗[ℚ] (U ⊗[ℚ] T)) →ₗ[ℝ] W ⊗[ℝ] (ℝ ⊗[ℚ] T) :=
  (p.rTensor (ℝ ⊗[ℚ] T)).comp (distribBaseChange ℚ ℝ U T).toLinearMap

@[simp] theorem tensorPeriod_tmul (r : ℝ) (u : U) (t : T) :
    tensorPeriod p T (r ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] t)) =
      p (r ⊗ₜ[ℚ] u) ⊗ₜ[ℝ] ((1:ℝ) ⊗ₜ[ℚ] t) := rfl

variable {d p} in
theorem Separates.rTensor (hp : Separates d p) (T : Type*) [AddCommGroup T] [Module ℚ T] :
    Separates (d.rTensor T) (tensorPeriod p T) := by
  intro x hd hx
  apply (distribBaseChange ℚ ℝ U T).injective
  rw [map_zero]
  apply joint_tensor (d.baseChange ℝ) p (ℝ ⊗[ℚ] T) hp (distribBaseChange ℚ ℝ U T x) _ hx
  rw [distribute_boundary, hd, map_zero]


section Transport
variable {d p}
    {U' V' W' : Type*} [AddCommGroup U'] [Module ℚ U']
    [AddCommGroup V'] [Module ℚ V'] [AddCommGroup W'] [Module ℝ W']

/-- Change the source and targets by injections, for example the
associators used to place the next logarithm at the front of a tail. -/
theorem Separates.transport (hp : Separates d p)
    (a : U' →ₗ[ℚ] U) (b : V →ₗ[ℚ] V') (c : W →ₗ[ℝ] W')
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c) :
    Separates (b.comp (d.comp a)) (c.comp (p.comp (a.baseChange ℝ))) := by
  have hi : Function.Injective (a.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) a ha
  have hj : Function.Injective (b.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) b hb
  intro x hd hx
  apply hi
  rw [map_zero]
  apply hp
  · apply hj
    rw [map_zero]
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using hd
  · apply hc
    rw [map_zero]
    exact hx

/-- The composed statement for the boundary and period in new coordinates. -/
theorem Separates.rTensor_transport (hp : Separates d p)
    (T : Type*) [AddCommGroup T] [Module ℚ T]
    (a : U' ≃ₗ[ℚ] U ⊗[ℚ] T) (b : V ⊗[ℚ] T ≃ₗ[ℚ] V')
    (c : W ⊗[ℝ] (ℝ ⊗[ℚ] T) ≃ₗ[ℝ] W') :
    Separates (b.toLinearMap.comp ((d.rTensor T).comp a.toLinearMap))
      (c.toLinearMap.comp ((tensorPeriod p T).comp (a.toLinearMap.baseChange ℝ))) :=
  (hp.rTensor T).transport a.toLinearMap b.toLinearMap c.toLinearMap
    a.injective b.injective c.injective

end Transport


section Powers
open PiTensorProduct (tprod isEmptyEquiv subsingletonEquiv)

/-- Split off the last factor, including the case of an empty remaining tail. -/
def splitPower (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (n : ℕ) :
    TensorPower K (n+1) M ≃ₗ[K] TensorPower K n M ⊗[K] M :=
  (TensorPower.mulEquiv (n := n) (m := 1)).symm.trans
    ((subsingletonEquiv (0 : Fin 1)).lTensor _)

theorem splitPower_diag (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (n : ℕ) (x : M) :
    splitPower K M n (tprod K (fun _ : Fin (n+1) => x)) =
      (tprod K (fun _ : Fin n => x)) ⊗ₜ[K] x := by
  have h : TensorPower.mulEquiv
      ((tprod K (fun _ : Fin n => x)) ⊗ₜ[K] (tprod K (fun _ : Fin 1 => x))) =
      tprod K (fun _ : Fin (n+1) => x) := by
    refine (TensorPower.tprod_mul_tprod K (fun _ : Fin n => x) (fun _ : Fin 1 => x)).trans ?_
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp
  rw [← h,splitPower,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.lTensor_tmul,PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- Distribute the real scalar extension over every tensor factor. -/
def realPower : (n : ℕ) →
    (ℝ ⊗[ℚ] TensorPower ℚ n T) ≃ₗ[ℝ] TensorPower ℝ n (ℝ ⊗[ℚ] T)
  | 0 =>
    (LinearEquiv.baseChange ℚ ℝ _ _ (isEmptyEquiv (Fin 0))).trans
      ((TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).trans (isEmptyEquiv (Fin 0)).symm)
  | n+1 =>
    (LinearEquiv.baseChange ℚ ℝ _ _ (splitPower ℚ T n)).trans
      ((distribBaseChange ℚ ℝ (TensorPower ℚ n T) T).trans
        (((realPower n).rTensor (ℝ ⊗[ℚ] T)).trans (splitPower ℝ (ℝ ⊗[ℚ] T) n).symm))

theorem baseChange_pure {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (e : A ≃ₗ[ℚ] B) (r : ℝ) (a : A) :
    LinearEquiv.baseChange ℚ ℝ A B e (r ⊗ₜ[ℚ] a) = r ⊗ₜ[ℚ] (e a) := rfl

theorem realPower_diag (n : ℕ) (x : T) :
    realPower T n ((1:ℝ) ⊗ₜ[ℚ] tprod ℚ (fun _ : Fin n => x)) =
      tprod ℝ (fun _ : Fin n => (1:ℝ) ⊗ₜ[ℚ] x) := by
  induction n with
  | zero =>
    rw [realPower,LinearEquiv.trans_apply,baseChange_pure,
      PiTensorProduct.isEmptyEquiv_apply_tprod,LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.rid_tmul,one_smul,LinearEquiv.symm_apply_eq,
      PiTensorProduct.isEmptyEquiv_apply_tprod]
  | succ n ih =>
    rw [realPower,LinearEquiv.trans_apply,baseChange_pure,splitPower_diag,
      LinearEquiv.trans_apply,distribute_tmul,LinearEquiv.trans_apply,LinearEquiv.rTensor_tmul,
      ih,LinearEquiv.symm_apply_eq,splitPower_diag]

end Powers

end IntegralCycles

#print axioms IntegralCycles.distribute_boundary
#print axioms IntegralCycles.tensorPeriod_tmul
#print axioms IntegralCycles.Separates.rTensor
#print axioms IntegralCycles.Separates.rTensor_transport
#print axioms IntegralCycles.realPower_diag
