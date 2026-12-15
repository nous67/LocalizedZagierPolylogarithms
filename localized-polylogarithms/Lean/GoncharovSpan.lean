import GoncharovSample
import GoncharovLeading

/-!
# From shifted common grids to simultaneous real generation

Both steps work inside one ambient vector space, which may be a direct
sum of several weights. No finite-dimensionality is required.
-/

noncomputable section
namespace GoncharovSample

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {J : Type} [Fintype J]

theorem row_blocks (W : Submodule ℝ V) (H : Rows N J E V) (S : Set E)
    (grid : ∀ x ∈ S, Nonempty (Grid W H x))
    (hdense : ∀ j i, (∀ x ∈ S, H j i (fun _ => x) ∈ W) →
      ∀ x, H j i (fun _ => x) ∈ W) (j : J) :
    ∀ i x, H j i (fun _ => x) ∈ W :=
  GoncharovLeading.descend W (H j) S (fun x hx => (grid x hx).some.row j) (hdense j)

theorem span (W : Submodule ℝ V) (H : Rows N J E V) (S : Set E)
    (grid : ∀ x ∈ S, Nonempty (Grid W H x))
    (hdense : ∀ j i, (∀ x ∈ S, H j i (fun _ => x) ∈ W) →
      ∀ x, H j i (fun _ => x) ∈ W)
    (hgen : Submodule.span ℝ {v | ∃ j i x, H j i (fun _ => x) = v} = ⊤) :
    W = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,i,x,rfl⟩
  exact row_blocks W H S grid hdense j i x

end GoncharovSample

#print axioms GoncharovSample.row_blocks
#print axioms GoncharovSample.span
