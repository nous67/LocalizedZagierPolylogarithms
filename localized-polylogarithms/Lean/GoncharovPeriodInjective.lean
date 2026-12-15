import GoncharovPeriodMap

/-! # Injectivity of the iterated real coordinate map

Each real first-slot differential is presented as the extension of a
rational map followed by an injective realization. The period comparison
is required only on a rational basis of its primitive kernel. The maps
extracting and attaching slots, and the induction over all visible
degrees in the target, are part of the proof. -/

noncomputable section
open scoped Classical TensorProduct
open DirectSymbol GoncharovCut GoncharovTensor TensorProduct
namespace GoncharovPeriod
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 700
set_option maxRecDepth 3600

section Model
variable {M E I : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup E] [Module ℝ E] [Fintype I]

structure Model (δ : (ℝ ⊗[ℚ] M) →ₗ[ℝ] E) (p : (ℝ ⊗[ℚ] M) →ₗ[ℝ] (I → ℝ)) where
  D : Type
  [addD : AddCommGroup D]
  [modD : Module ℚ D]
  d : M →ₗ[ℚ] D
  embed : (ℝ ⊗[ℚ] D) →ₗ[ℝ] E
  inj : Function.Injective embed
  realization : δ = embed.comp (d.baseChange ℝ)
  regular : Regular d p

attribute [instance] Model.addD Model.modD

theorem Model.joint {δ : (ℝ ⊗[ℚ] M) →ₗ[ℝ] E} {p : (ℝ ⊗[ℚ] M) →ₗ[ℝ] (I → ℝ)}
    (H : Model δ p) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (z : (ℝ ⊗[ℚ] M) ⊗[ℝ] W) (hd : δ.rTensor W z = 0) (hp : read p W z = 0) : z = 0 := by
  rw [H.realization] at hd
  exact joint_of_embedding H.d p H.regular H.embed H.inj z hd hp

end Model

private theorem remove_empty {M D : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup D] [Module ℝ D] (z : M)
    (h : z ⊗ₜ[ℝ] DirectSymbol.pure 0 (0 : D) = 0) : z = 0 := by
  let s := PiTensorProduct.isEmptyEquiv (R := ℝ) (s := fun _ : Fin 0 => D) (Fin 0)
  have he := congrArg (s.toLinearMap.lTensor M) h
  rw [LinearMap.lTensor_tmul, map_zero] at he
  have he' := congrArg (TensorProduct.rid ℝ M) he
  simpa [s, DirectSymbol.pure] using he'

namespace Data
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (S : Data B) (i : ℕ)

/-- Only the weights 2 through i+2 require a primitive determinant. -/
structure Certified : Prop where
  bottom : Nonempty (Model S.base (S.period 0))
  next : ∀ m, m < i → Nonempty (Model (S.step m) (S.period (m+1)))

theorem read_zero (y : ℝ ⊗[ℚ] B.Letters i) (hy : S.A i y = 0)
    (m r : ℕ) (h : m+r ≤ i) :
    read (S.period m) _ (S.T i m r y) = 0 := by
  let t : Deg i := ⟨r,by omega⟩
  funext σ
  rcases lt_or_eq_of_le (show m ≤ i by omega) with hm | rfl
  · have ht := S.A_lower i y ⟨m,hm⟩ σ t
    rw [hy] at ht
    exact ht.symm
  · have ht := S.A_upper _ y σ t
    rw [hy] at ht
    exact ht.symm

theorem T_vanish (hreg : S.Certified i) (y : ℝ ⊗[ℚ] B.Letters i) (hy : S.A i y = 0)
    (m r : ℕ) (h : m+r ≤ i) : S.T i m r y = 0 := by
  induction m generalizing r with
  | zero =>
    obtain ⟨H⟩ := hreg.bottom
    apply H.joint _ _ (S.read_zero i y hy 0 r h)
    have ht := S.A_bottom i y ⟨r+2,by omega⟩
    rw [if_pos (by dsimp; omega), hy] at ht
    exact ht.symm
  | succ m ih =>
    obtain ⟨H⟩ := hreg.next m (by omega)
    apply H.joint _ _ (S.read_zero i y hy (m+1) r h)
    have ht := ih (r+1) (by omega)
    rw [T_succ] at ht
    apply (join (U B m) (RealLog F) r).injective
    rw [ht, map_zero]

theorem injective (hreg : S.Certified i) : Function.Injective (S.A i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply (unpack B i).injective
  rw [map_zero]
  funext m
  have ht := S.T_vanish i hreg y hy m.val 0 (by omega)
  rw [T, component, dif_pos m.isLt] at ht
  exact remove_empty (D := RealLog F) (unpack B i y m) ht

end Data
end GoncharovPeriod
#print axioms GoncharovPeriod.Model.joint
#print axioms GoncharovPeriod.Data.T_vanish
#print axioms GoncharovPeriod.Data.injective
