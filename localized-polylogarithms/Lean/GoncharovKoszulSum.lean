import Mathlib

/-!
# Separating the multilinear expansion by the image of the indexing map
-/
noncomputable section
open Finset
open scoped Classical

namespace GoncharovKoszul
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (H : MultilinearMap ℝ (fun _ : Fin k => V) Z) (v : Fin k → V)

def byImage (s : Finset (Fin k)) : Z :=
  ∑ f : Fin k → Fin k, if univ.image f = s then H (v ∘ f) else 0

theorem sum_byImage (s : Finset (Fin k)) :
    (∑ t ∈ s.powerset, byImage H v t) = H (fun _ => ∑ i ∈ s, v i) := by
  have h : univ.filter (fun f : Fin k → Fin k => univ.image f ⊆ s) =
      Fintype.piFinset (fun _ : Fin k => s) := by
    ext f
    simp [Finset.image_subset_iff, Fintype.mem_piFinset]
  unfold byImage
  rw [sum_comm, H.map_sum_finset (α:=fun _ => Fin k) (fun _ => v) (fun _ => s)]
  simp only [sum_ite_eq, mem_powerset]
  rw [← sum_filter, h]
  rfl

theorem byImage_mem (S : Submodule ℝ Z) (h : ∀ x, H (fun _ => x) ∈ S)
    (s : Finset (Fin k)) : byImage H v s ∈ S := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hp : ∑ t ∈ s.powerset.erase s, byImage H v t ∈ S := by
      refine S.sum_mem fun t ht => ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.mp hm) hne)
    apply (S.add_mem_iff_right hp).mp
    rw [sum_erase_add _ _ (mem_powerset.mpr (Subset.refl s)), sum_byImage]
    exact h _

end GoncharovKoszul

#print axioms GoncharovKoszul.sum_byImage
#print axioms GoncharovKoszul.byImage_mem
