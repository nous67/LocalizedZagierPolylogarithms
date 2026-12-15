import RestrictionRank

/-!
# Low-coordinate coefficient functions and the rank in fixed weight

Each label takes values in its own type. The degree bound for evaluations
of multilinear forms on a sum of label logarithms is proved by expanding
over all choices of labels, including repetitions. Constants can be
folded into any one nonempty label index. A basis of the period space
provides the constant top block.
-/
noncomputable section
open Finset Module RankTower
open scoped TensorProduct
namespace SymbolRows

variable {I : Type*} (α : I → Type*) (n : ℕ)

/-- Real linear combinations of functions involving at most n labels. -/
def small : Submodule ℝ ((∀ i, α i) → ℝ) :=
  Submodule.span ℝ {g | ∃ S : Finset I, S.card ≤ n ∧
    ∀ t t' : (∀ i, α i), (∀ i ∈ S, t i = t' i) → g t = g t'}

theorem constant (r : ℝ) : (fun _ => r) ∈ small α n := by
  apply Submodule.subset_span
  exact ⟨∅, by simp, fun _ _ _ => rfl⟩

variable [Fintype I]
    {A M : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup M] [Module ℝ M]

omit [Module ℝ A] in
theorem absorb (i₀ : I) (c : A) (p : ∀ i, α i → A) :
    ∃ p' : ∀ i, α i → A, ∀ t : (∀ i, α i), (∑ i, p' i (t i)) = c + ∑ i, p i (t i) := by
  classical
  refine ⟨fun i a => (if i = i₀ then c else 0) + p i a, fun t => ?_⟩
  simp [sum_add_distrib]

theorem diagonal (p : ∀ i, α i → A) {m : ℕ} (hm : m ≤ n)
    (B : MultilinearMap ℝ (fun _ : Fin m => A) M) (φ : Dual ℝ M) :
    (fun t : (∀ i, α i) => φ (B (fun _ => ∑ i, p i (t i)))) ∈ small α n := by
  classical
  let g : (Fin m → I) → (∀ i, α i) → ℝ :=
    fun r t => φ (B (fun j => p (r j) (t (r j))))
  have h : (fun t : (∀ i, α i) => φ (B (fun _ => ∑ i, p i (t i)))) = ∑ r, g r := by
    funext t
    rw [B.map_sum (α := fun _ => I) (fun _ i => p i (t i)), map_sum, Finset.sum_apply]
  rw [h]
  apply Submodule.sum_mem
  intro r _
  apply Submodule.subset_span
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hm)
  · intro t t' he
    have he' : (fun j => p (r j) (t (r j))) = fun j => p (r j) (t' (r j)) := by
      funext j
      rw [he (r j) (Finset.mem_image_of_mem _ (mem_univ j))]
    change φ (B _) = φ (B _)
    rw [he']

theorem affine (i₀ : I) (c : A) (p : ∀ i, α i → A) {m : ℕ} (hm : m ≤ n)
    (B : MultilinearMap ℝ (fun _ : Fin m => A) M) (φ : Dual ℝ M) :
    (fun t : (∀ i, α i) => φ (B (fun _ => c + ∑ i, p i (t i)))) ∈ small α n := by
  obtain ⟨p',hp⟩ := absorb α i₀ c p
  simpa only [hp] using diagonal α n p' hm B φ

variable {J K X : Type*} [Fintype J] [Fintype K] [Fintype X]
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    {U W : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (D : ∀ i, U (i+1) →ₗ[ℚ] U i)
    (S : ∀ i, E →ₗ[ℚ] U i)
    (P : ∀ i, (ℝ ⊗[ℚ] U (i+1)) →ₗ[ℝ] W i)

/-- For weight i+2 the bottom row has degree i+2, the lower period
rows have smaller degrees, and the top rows are constant vectors. -/
theorem symbol_rank [∀ l, Fintype (α l)] (i : ℕ) (i₀ : I) (t₀ : ∀ l, α l)
    (compat : ∀ j, j < i+1 → (D j).comp (S (j+1)) = S j)
    (sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0)
    (π : X → ∀ l, α l) (f : X → J ⊕ K → ℝ)
    (res : RestrictionRank.Restriction (small α (i+2)) π f)
    (a : X → ℝ ⊗[ℚ] E) (c : A) (p : ∀ l, α l → A)
    (d : J → ℕ) (hd : ∀ j, d j ≤ i+2)
    (B : ∀ j : J, MultilinearMap ℝ (fun _ : Fin (d j) => A)
        (((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val)) × W i))
    (e : Basis K ℝ (W i))
    (columns : ∀ x, ((rows S P i).prod (row S P i)) (a x) =
      (∑ j : J, f x (.inl j) • B j (fun _ => c + ∑ l, p l (π x l))) +
      (∑ k : K, f x (.inr k) • (0,e k))) :
    finrank ℚ (supported D S i) = finrank ℝ (W i) := by
  classical
  let H : J ⊕ K → (∀ l, α l) → (((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val)) × W i) :=
    Sum.elim (fun j t => B j (fun _ => c + ∑ l, p l (t l))) (fun k _ => (0,e k))
  refine RestrictionRank.rank_of_restriction _ π f D S P i compat sep res a H ?_ ?_ ?_
  · intro x
    rw [Fintype.sum_sum_type]
    exact columns x
  · rintro φ (j|k)
    · exact affine α (i+2) i₀ c p (hd j) (B j) φ
    · exact constant α (i+2) (φ (0,e k))
  · intro y
    refine ⟨t₀,Sum.elim (fun _ => 0) (fun k => e.repr y k),?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, zero_smul, sum_const_zero, zero_add, Sum.elim_inr, H]
    let inc := LinearMap.inr ℝ ((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val)) (W i)
    have he := congrArg inc (e.sum_repr y)
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he

end SymbolRows
#print axioms SymbolRows.constant
#print axioms SymbolRows.absorb
#print axioms SymbolRows.diagonal
#print axioms SymbolRows.affine
#print axioms SymbolRows.symbol_rank
