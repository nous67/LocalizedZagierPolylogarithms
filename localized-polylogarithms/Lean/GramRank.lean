import GramWitness
import RankTower

/-! A conditional route from a positive Gram form and dual tests to the
rational rank of supported cycles. No assumption of full rank. -/

noncomputable section
open Finset Module RankTower
open scoped TensorProduct
namespace GramRank

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    {U W : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (D : ∀ i, U (i+1) →ₗ[ℚ] U i)
    (S : ∀ i, E →ₗ[ℚ] U i)
    (P : ∀ i, (ℝ ⊗[ℚ] U (i+1)) →ₗ[ℝ] W i)
    {X L : Type*} [Fintype X] [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]

theorem full_rank (i : ℕ)
    (compat : ∀ j, j < i+1 → (D j).comp (S (j+1)) = S j)
    (sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0)
    (w : X → ℝ) (F : X → Dual ℝ L) (hw : ∀ x, 0 < w x)
    (pos : ∀ u, u ≠ 0 → 0 < GramWitness.energy w F u)
    (a : X → ℝ ⊗[ℚ] E)
    (test : ∀ y : W i, ∃ (m : Dual ℝ L) (C : ℝ), 0 ≤ C ∧
      (∀ u, (m u)^2 ≤ C * GramWitness.energy w F u) ∧
      ∀ φ : Dual ℝ (((ℝ ⊗[ℚ] U 0) × (∀ j : Fin i, W j.val)) × W i), ∃ v,
        (∀ x, F x v = φ (((rows S P i).prod (row S P i)) (a x))) ∧ m v = φ (0,y)) :
    finrank ℚ (supported D S i) = finrank ℝ (W i) := by
  let A := supported D S i
  let j := A.subtype.baseChange ℝ
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) A.subtype
      (fun _ _ h => Subtype.ext h)
  have hz : (D i).comp A.subtype = 0 := by
    apply LinearMap.ext
    intro a
    exact a.property.1
  have hz' : ∀ x, (D i).baseChange ℝ (j x) = 0 := by
    intro x
    change ((D i).baseChange ℝ ∘ₗ A.subtype.baseChange ℝ) x = 0
    rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero, LinearMap.zero_apply]
  have hinj : Function.Injective ((P i).comp j) := by
    intro x y h
    apply hj
    apply sub_eq_zero.mp
    apply sep i (Nat.lt_succ_self i)
    · rw [map_sub, hz', hz', sub_self]
    · rw [map_sub]
      exact sub_eq_zero.mpr h
  have hsur : Function.Surjective ((P i).comp j) := by
    apply LinearMap.range_eq_top.mp
    change LinearMap.range ((P i).comp ((supported D S i).subtype.baseChange ℝ)) = ⊤
    rw [← RankTower.attainable D S P compat sep i (Nat.lt_succ_self i)]
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨m,C,hC,hm,hφ⟩ := test y
    let M := (rows S P i).prod (row S P i)
    obtain ⟨c,hc,_⟩ := GramWitness.witness w F pos hw m C hC hm (fun x => M (a x)) (0,y) hφ
    have h : M (∑ x,c x • a x) = (0,y) := by
      simp only [map_sum, map_smul]
      exact hc
    exact ⟨⟨_,congrArg Prod.fst h⟩, congrArg Prod.snd h⟩
  have e := (LinearEquiv.ofBijective ((P i).comp j) ⟨hinj,hsur⟩).finrank_eq
  rw [Module.finrank_baseChange] at e
  exact e

end GramRank
#print axioms GramRank.full_rank
