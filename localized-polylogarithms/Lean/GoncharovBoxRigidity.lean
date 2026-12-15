import GoncharovBoxInterval
import GoncharovBoxLimit
import GoncharovBoxUniform
import GoncharovBoxTransfer
import GoncharovSignFinal
import GoncharovPositiveFinal

/-!
# Rigidity of the five-term relation at any finite family of real places

The embeddings may be a proper subset of the real places. Distinctness
is not required. Agreement on a joint open box propagates along all
positive chambers and then to the field by integral translations.
-/
noncomputable section
namespace GoncharovDilogr
open Box
variable {F V I : Type} [Field F] [NumberField F] [Fintype I] [Nonempty I]
    [AddCommGroup V] [Module ℚ V] {f : F → V}

theorem FiveRelation.real_rigidity (h : FiveRelation f) (ρ : I → F →+* ℝ)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (r : ℝ) (hr : 0 < r) (hz : ∀ x : F, (∀ i, |ρ i x-1/2| < r) → f x = 0)
    (x : F) : f x = 0 := by
  have hbox : ∀ y : F, (∀ i, 0 < ρ i y ∧ ρ i y < 1) → f y = 0 := by
    apply box_interval f ρ _ r hr hz
    intro p hp hu hv
    obtain ⟨ε,hε,he⟩ := Box.uniform p hp hu (Nice p) (box_limit p hp hu)
    exact ⟨ε,hε,fun a b ha hab =>
      Box.transfer h ρ p hv a b (fun i => he (ρ i a) (ρ i b) (ha i) (hab i))⟩
  apply h.zero_of_positive ρ h₀ h₁ _ x
  intro z hpos
  by_cases he : z = 1
  · exact he.symm ▸ h₁
  exact h.positive ρ hbox z hpos he

end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.real_rigidity
