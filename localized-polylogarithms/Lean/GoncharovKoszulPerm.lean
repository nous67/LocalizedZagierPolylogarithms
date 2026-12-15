import GoncharovKoszulSum

/-!
# Full image of a finite endomorphism gives the permutation sum
-/
noncomputable section
open Finset
open scoped Classical
namespace GoncharovKoszul
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (H : MultilinearMap ℝ (fun _ : Fin k => V) Z) (v : Fin k → V)

theorem byImage_univ :
    byImage H v univ = ∑ σ : Equiv.Perm (Fin k), H (v ∘ σ) := by
  unfold byImage
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, eq_univ_of_forall fun i => ?_⟩
    exact mem_image.mpr ⟨σ.symm i, mem_univ _, σ.apply_symm_apply i⟩
  · intro σ _ τ _ he
    exact Equiv.ext (congrFun he)
  · intro f hf
    have hs : Function.Surjective f := by
      intro i
      have h : i ∈ univ.image f := (mem_filter.mp hf).2.symm ▸ mem_univ i
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      exact ⟨j, hj⟩
    exact ⟨Equiv.ofBijective f hs.bijective_of_finite, mem_univ _, rfl⟩
  · intro σ _
    rfl

end GoncharovKoszul
#print axioms GoncharovKoszul.byImage_univ
