import Window

/-!
# Exact integral localization in weight two

For any totally imaginary field we replace each column by a representative
of the same pre-Bloch class. There is no rescaling of the determinant.
The third cyclotomic field has an unconditional nonempty determinant.
-/
noncomputable section
namespace ZagierBridge.Bloch
open TauCeti NumberField Eisenstein
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

theorem localize [IsTotallyComplex F] {η : ℝ} (hη : 0 < η)
    (w : Place F 2 → FormalZ F) (hw : ∀ j, exteriorCycle (w j)) :
    ∃ u : Place F 2 → FormalZ F, (∀ j, exteriorCycle (u j)) ∧
      (∀ j a, a ∈ (u j).support → region F η a.val) ∧
      (∀ j, classOf F (u j) = classOf F (w j)) ∧
      determinant F 2 u = determinant F 2 w := by
  choose u h₁ h₂ h₃ h₄ using fun j => local_cycle F hη (w j) (hw j)
  refine ⟨u,h₁,h₂,h₃,?_⟩
  unfold determinant
  rw [show (fun j => column F 2 (u j)) = (fun j => column F 2 (w j)) from funext h₄]

theorem localized_eisenstein [IsCyclotomicExtension {3} ℚ F] {η : ℝ} (hη : 0 < η) :
    ∃ u : Place F 2 → FormalZ F, (∀ j, exteriorCycle (u j)) ∧
      (∀ j a, a ∈ (u j).support → region F η a.val) ∧
      determinant F 2 u ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F 2 =
        (((q:ℝ) * scale F 2 * determinant F 2 u : ℝ) : ℂ) := by
  have : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp
    (IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 3) F (by decide))
  obtain ⟨w,_,hw,hd,hq⟩ := all_weights F (n := 2) le_rfl
  obtain ⟨u,hu,hs,_,he⟩ := localize F hη w (fun j => (hw j).1)
  refine ⟨u,hu,hs,?_⟩
  rw [he]
  exact ⟨hd,by simpa only [Nat.cast_ofNat] using hq⟩

end ZagierBridge.Bloch
#print axioms ZagierBridge.Bloch.localize
#print axioms ZagierBridge.Bloch.localized_eisenstein
