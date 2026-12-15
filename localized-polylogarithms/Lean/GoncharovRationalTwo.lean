import GoncharovSpreadInterval
import GoncharovSpreadLimit
import GoncharovSymmetryFormal

/-!
# Unconditional localized depth at weight two over the rational field

The quotient by the proposed localized span is an additive target for
the five-term equation. Propagation inside the rational interval and the
inversion and reflection laws kill that quotient.
-/
noncomputable section
open scoped Classical
namespace GoncharovDilogr
variable {V : Type} [AddCommGroup V] [Module ℚ V] {f : ℚ → V}

theorem FiveRelation.local_vanishing (h : FiveRelation f)
    (r : ℝ) (hr : 0 < r) (hz : ∀ q : ℚ, |(q:ℝ)-1/2| < r → f q = 0) :
    ∀ q : ℚ, 0 < q → q < 1 → f q = 0 :=
  h.interval h.extend r hr hz

theorem FiveRelation.localized_span (h : FiveRelation f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (r : ℝ) (hr : 0 < r) :
    Submodule.span ℚ (f '' {q : ℚ | |(q:ℝ)-1/2| < r}) =
      Submodule.span ℚ (Set.range f) := by
  let S := Submodule.span ℚ (f '' {q : ℚ | |(q:ℝ)-1/2| < r})
  let g : ℚ → V ⧸ S := S.mkQ ∘ f
  have hg : FiveRelation g := by
    intro x y hx hx' hy hy' hxy
    simpa only [g,Function.comp_apply,map_add,map_sub,map_zero] using
      congrArg S.mkQ (h x y hx hx' hy hy' hxy)
  have hz (q : ℚ) (hq : |(q:ℝ)-1/2| < r) : g q = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨q,hq,rfl⟩)
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
  rw [h.span_range h₀ h₁]
  apply Submodule.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp (hg.local_vanishing r hr hz q hq.1 hq.2)

end GoncharovDilogr

namespace GoncharovCut.Presentation.Spec

theorem rational_weight_two (η : ℝ) (hη : 0 < η) : Claim ℚ 0 η :=
  weight_two_claim_of_interval η hη (fun _ _ _ _ h => h.local_vanishing)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovDilogr.FiveRelation.local_vanishing
#print axioms GoncharovDilogr.FiveRelation.localized_span
#print axioms GoncharovCut.Presentation.Spec.rational_weight_two
