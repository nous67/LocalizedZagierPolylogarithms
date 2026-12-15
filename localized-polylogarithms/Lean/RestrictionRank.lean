import GramRank

/-!
From qualitative restriction to the rational rank.
T is the whole finite product. X indexes only the solutions under
consideration. V can be any real coefficient subspace, in particular
the space of sums of functions depending on at most N labels.
-/
noncomputable section
open Finset Module RankTower
open scoped TensorProduct
namespace RestrictionRank

variable {J T X : Type*} [Fintype J] [Fintype X] [Fintype T]
    (V : Submodule ℝ (T → ℝ)) (π : X → T) (f : X → J → ℝ)

def atTuple (b : J → ℝ) (t : T) : Dual ℝ (J → V) where
  toFun G := ∑ j, b j * (G j).val t
  map_add' G G' := by simp [mul_add, sum_add_distrib]
  map_smul' r G := by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    simp [mul_left_comm]

def Restriction : Prop :=
  ∀ G : J → V, (∀ x, ∑ j, f x j * (G j).val (π x) = 0) → G = 0

omit [Fintype T] in
theorem positive (res : Restriction V π f) (u : J → V) (hu : u ≠ 0) :
    0 < GramWitness.energy (fun _ : X => (1:ℝ)) (fun x => atTuple V (f x) (π x)) u := by
  have hn : ¬ ∀ x, atTuple V (f x) (π x) u = 0 := fun h => hu (res u h)
  obtain ⟨x,hx⟩ := not_forall.mp hn
  unfold GramWitness.energy
  exact Finset.sum_pos' (fun _ _ => mul_nonneg zero_le_one (sq_nonneg _))
    ⟨x,mem_univ _,mul_pos one_pos (sq_pos_of_ne_zero hx)⟩

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    {U W : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (D : ∀ i, U (i+1) →ₗ[ℚ] U i)
    (S : ∀ i, E →ₗ[ℚ] U i)
    (P : ∀ i, (ℝ ⊗[ℚ] U (i+1)) →ₗ[ℝ] W i)

theorem rank_of_restriction (i : ℕ)
    (compat : ∀ j, j < i+1 → (D j).comp (S (j+1)) = S j)
    (sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0)
    (res : Restriction V π f)
    (a : X → ℝ ⊗[ℚ] E)
    (H : J → T → ((ℝ ⊗[ℚ] U 0) × (∀ j : Fin i, W j.val)) × W i)
    (decompose : ∀ x, ((rows S P i).prod (row S P i)) (a x) =
      ∑ j, f x j • H j (π x))
    (piece : ∀ (φ : Dual ℝ (((ℝ ⊗[ℚ] U 0) × (∀ j : Fin i, W j.val)) × W i)) (j : J),
      (fun t => φ (H j t)) ∈ V)
    (top : ∀ y : W i, ∃ (t : T) (b : J → ℝ), (∑ j, b j • H j t) = (0,y)) :
    finrank ℚ (supported D S i) = finrank ℝ (W i) := by
  let F := fun x => atTuple V (f x) (π x)
  let w := fun _ : X => (1:ℝ)
  have pos : ∀ u, u ≠ 0 → 0 < GramWitness.energy w F u := positive V π f res
  refine GramRank.full_rank D S P i compat sep w F (fun _ => one_pos) pos a ?_
  intro y
  obtain ⟨t,b,ht⟩ := top y
  let m := atTuple V b t
  obtain ⟨u,hu⟩ := GramWitness.onto w F pos m
  refine ⟨m, ∑ x, (F x u)^2, sum_nonneg (fun x _ => sq_nonneg _), ?_, ?_⟩
  · intro v
    rw [← hu, GramWitness.gram_apply]
    simpa only [GramWitness.energy, w, one_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => F x u) (fun x => F x v))
  · intro φ
    let G : J → V := fun j => ⟨_,piece φ j⟩
    refine ⟨G,?_,?_⟩
    · intro x
      rw [decompose x, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    · rw [← ht, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl

end RestrictionRank
#print axioms RestrictionRank.positive
#print axioms RestrictionRank.rank_of_restriction
