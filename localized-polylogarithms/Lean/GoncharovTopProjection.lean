import DepthLift

/-!
# Lifting words using only the weights active at a given length

In a fixed total weight and length the projected word ignores coordinates
which occur in no permitted pattern. To isolate a monomial it suffices to
lift one homogeneous input at a time, with agreement only on coordinates
that can be read at that slot.
-/
noncomputable section
namespace DepthLift

variable {X Y V A : Type*} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup V] [Module ℚ V]
    {k : ℕ}

theorem expand_slots_mem (u : A → V)
    (B : MultilinearMap ℚ (fun _ : Fin k => V) Y) (M : Submodule ℚ Y)
    (h : ∀ a : Fin k → A, B (fun i => u (a i)) ∈ M)
    (z : Fin k → V) (hz : ∀ i, z i ∈ Submodule.span ℚ (Set.range u)) :
    B z ∈ M := by
  classical
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hz i)
  have he : z = fun i => ∑ j ∈ (c i).support, (c i j) • u j := funext fun i => (hc i).symm
  rw [he, B.map_sum_finset (α := fun _ => A) (fun i j => (c i j) • u j)
    (fun i => (c i).support)]
  refine M.sum_mem fun r _ => ?_
  rw [B.map_smul_univ (fun i => c i (r i)) (fun i => u (r i))]
  exact M.smul_mem _ (h r)

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]

omit [DecidableEq I] in
theorem projectWord_congr (wt : I → ℕ) (n : ℕ)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y)
    (y z : Fin k → ∀ i, K i)
    (h : ∀ m ∈ patterns wt n k, ∀ i, y i (m i) = z i (m i)) :
    projectWord wt n B y = projectWord wt n B z := by
  rw [projectWord_apply,projectWord_apply]
  exact Finset.sum_congr rfl fun m hm => congrArg (B m) (funext (h m hm))

theorem diagonal_span_slots (wt : I → ℕ) (n : ℕ) (u : A → ∀ i, K i)
    (hs : ∀ m ∈ patterns wt n k, ∀ i : Fin k, ∀ v : K (m i),
      ∃ y ∈ Submodule.span ℚ (Set.range u), ∀ r ∈ patterns wt n k,
        y (r i) = Pi.single (m i) v (r i))
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y) :
    Submodule.span ℚ (Set.range (fun a : Fin k → A =>
      projectWord wt n B (fun i => u (a i)))) = wordSpace wt n B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change projectWord wt n B (fun i => u (a i)) ∈ wordSpace wt n B
    rw [projectWord_apply]
    refine (wordSpace wt n B).sum_mem fun m hm => ?_
    exact Submodule.subset_span ⟨m,hm,(fun i => u (a i) (m i)),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,v,rfl⟩
    choose y hy hh using fun i => hs m hm i (v i)
    have he : projectWord wt n B y = B m v :=
      (projectWord_congr wt n B y (fun i => Pi.single (m i) (v i))
        (fun r hr i => hh i r hr)).trans (projectWord_single wt n B m hm v)
    rw [← he]
    refine expand_slots_mem u (projectWord wt n B) _ ?_ y hy
    intro a
    apply Submodule.subset_span
    exact ⟨a,rfl⟩

theorem diagonal_span_partial (wt : I → ℕ) (n : ℕ)
    (u : A → ∀ i, K i)
    (hs : ∀ z : ∀ i, K i, ∃ y ∈ Submodule.span ℚ (Set.range u),
      ∀ m ∈ patterns wt n k, ∀ i, y (m i) = z (m i))
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y) :
    Submodule.span ℚ (Set.range (fun a : Fin k → A =>
      projectWord wt n B (fun i => u (a i)))) = wordSpace wt n B := by
  apply diagonal_span_slots wt n u _ B
  intro m _ i v
  obtain ⟨y,hy,hh⟩ := hs (Pi.single (m i) v)
  exact ⟨y,hy,fun r hr => hh r hr i⟩

theorem image_lifts_partial (wt : I → ℕ) (n : ℕ)
    (u : A → ∀ i, K i)
    (hs : ∀ z : ∀ i, K i, ∃ y ∈ Submodule.span ℚ (Set.range u),
      ∀ m ∈ patterns wt n k, ∀ i, y (m i) = z (m i))
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y)
    (cut : X →ₗ[ℚ] Y) (lift : (Fin k → A) → X)
    (h : ∀ a, cut (lift a) = ∑ m ∈ patterns wt n k, B m (fun i => u (a i) (m i))) :
    Submodule.map cut (Submodule.span ℚ (Set.range lift)) = wordSpace wt n B := by
  rw [Submodule.map_span, ← Set.range_comp, ← diagonal_span_partial wt n u hs B]
  have hf : cut ∘ lift = fun a => projectWord wt n B (fun i => u (a i)) := by
    funext a
    simpa only [Function.comp_apply, projectWord_apply] using h a
  rw [hf]

end DepthLift
#print axioms DepthLift.expand_slots_mem
#print axioms DepthLift.projectWord_congr
#print axioms DepthLift.diagonal_span_slots
#print axioms DepthLift.diagonal_span_partial
#print axioms DepthLift.image_lifts_partial
