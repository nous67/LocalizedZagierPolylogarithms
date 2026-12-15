import Mathlib

/-!
# Dimension bounds under a surjective comparison

The comparison maps the kernel of the composite onto the kernel in
the target. If the latter attains the dimension bound on the former,
the restriction is injective. Its kernel contains every vector killed
by the original comparison.
-/
noncomputable section
namespace GoncharovBloch
variable {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (D : B →ₗ[ℚ] C)

private def onKer : LinearMap.ker (D.comp f) →ₗ[ℚ] LinearMap.ker D :=
  (f.domRestrict (LinearMap.ker (D.comp f))).codRestrict _ (fun x => x.property)

private theorem onKer_surjective (hf : Function.Surjective f) :
    Function.Surjective (onKer f D) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨⟨x,hy⟩,rfl⟩

private theorem onKer_le (hf : Function.Surjective f)
    [Module.Finite ℚ (LinearMap.ker (D.comp f))] :
    Module.finrank ℚ (LinearMap.ker D) ≤ Module.finrank ℚ (LinearMap.ker (D.comp f)) := by
  have he := LinearMap.finrank_range_add_finrank_ker (onKer f D)
  rw [LinearMap.range_eq_top.mpr (onKer_surjective f D hf),finrank_top] at he
  exact he ▸ Nat.le_add_right _ _

theorem transfer (n : ℕ) (hf : Function.Surjective f)
    (h : Module.Finite ℚ (LinearMap.ker (D.comp f)) ∧
      Module.finrank ℚ (LinearMap.ker (D.comp f)) ≤ n) :
    Module.Finite ℚ (LinearMap.ker D) ∧ Module.finrank ℚ (LinearMap.ker D) ≤ n := by
  letI := h.1
  exact ⟨Module.Finite.of_surjective (onKer f D) (onKer_surjective f D hf),
    (onKer_le f D hf).trans h.2⟩

theorem faithful (n : ℕ) (hf : Function.Surjective f)
    (h : Module.Finite ℚ (LinearMap.ker (D.comp f)) ∧
      Module.finrank ℚ (LinearMap.ker (D.comp f)) ≤ n)
    (he : Module.finrank ℚ (LinearMap.ker D) = n) :
    Function.Injective f := by
  letI := h.1
  letI := (transfer f D n hf h).1
  have hd := le_antisymm (h.2.trans_eq he.symm) (onKer_le f D hf)
  have hi : Function.Injective (onKer f D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr (onKer_surjective f D hf)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hz : x ∈ LinearMap.ker (D.comp f) := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]
  exact congrArg Subtype.val (hi (a₁ := ⟨x,hz⟩) (a₂ := 0)
    (by rw [map_zero]; exact Subtype.ext (LinearMap.mem_ker.mp hx)))

end GoncharovBloch
#print axioms GoncharovBloch.transfer
#print axioms GoncharovBloch.faithful
