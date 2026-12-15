import ZagierPublishedIntegral
import GoncharovEdgeComparisonWindow

/-!
# Joint arithmetic comparison for a number field

The family of rational spaces and its rank are shared. The comparison
on integral cycles uses the complex regulator on every embedding.
The period assertion on the formal Lie coalgebra is local at the
midpoint. There is no compatibility assumption between the cycle
map and a chosen primitive splitting.

The canonical continuation is defined by the convergent series and
inversion. No additional family of functions needs to be supplied.
-/
noncomputable section
open scoped Classical TensorProduct
open BBDR.Published GoncharovCut.Presentation.Spec
open NumberField PeriodCriterion
namespace NumberFieldReview

variable (F : Type) [Field F] [NumberField F]
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (hb : ∀ j, Borel F j (ρ j))

include hb in
theorem shared_rank : EdgeRealization.BorelRank F K :=
  EdgeRealization.borelRank_of_volume F K (fun j => selected F j (ρ j))
    (fun j => borelLaw F j (ρ j) (hb j))

variable (R : EdgeRealization F K) (a : ℕ → ℝ)
    (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ)
    (hw : ∀ i, ∃ ε, 0 < ε ∧ EdgeRealization.Window F K R a H i ε)

include hb hw in
theorem depth (η : ℝ) (hη : 0 < η) : DepthAtAllWeights F η :=
  EdgeRealization.shrinking_window F K R (shared_rank F K ρ hb) a H hw η hη

/- The named maps are parameters. They are the same maps for every
radius in the conclusion. Finite generation is unnecessary here. -/
include hb hw in
theorem both (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hg : ∀ j, Diagram F standard j (ρ j) (ψ j)) :
    ∀ η : ℝ, 0 < η →
      (∀ j, Result F standard j (ψ j) η) ∧ DepthAtAllWeights F η := by
  intro η hη
  exact ⟨fun j => BBDR.Published.zagier_all_weights F standard K ρ ψ hb hg j η hη,
    depth F K ρ hb R a H hw η hη⟩

/- If only the existence of the maps is given, choose them once.
Injectivity and equality of ranks are conclusions. -/
include hb hw in
theorem from_existence (hc : ∀ j, ComparisonExists F standard j (ρ j)) :
    ∃ ψ : ∀ j, NativeQuot F standard j →+ K (j+2),
      (∀ j, Function.Injective (ψ j) ∧ (ψ j).range.FG ∧ Diagram F standard j (ρ j) (ψ j)) ∧
      ∀ η : ℝ, 0 < η →
        (∀ j, Result F standard j (ψ j) η) ∧ DepthAtAllWeights F η := by
  choose ψ hfg hg using hc
  exact ⟨ψ,fun j => ⟨diagram_injective F standard j (ρ j) (ψ j) (hg j),hfg j,hg j⟩,
    both F K ρ hb R a H hw ψ hg⟩

section Integral
variable (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)
    (G : EdgeRealization F (fun n => ℚ ⊗[ℤ] A n))
    (T : ∀ j, Place F (j+2) → G.C →ₗ[ℚ] ℝ)

/-- Common arithmetic groups and the covolume of the actual integral
regulator image. Only the last two factors of the proof concern
the conjectures, all choices are independent of the radius. -/
theorem integral_both
    (b : ∀ j, IntegralBorel F j (r j))
    (ψ : ∀ j, NativeQuot F standard j →+ (ℚ ⊗[ℤ] A (j+2)))
    (c : ∀ j, Diagram F standard j (rationalRegulator F j (r j)) (ψ j))
    (w : ∀ i, ∃ ε, 0 < ε ∧
      EdgeRealization.Window F (fun n => ℚ ⊗[ℤ] A n) G a T i ε) :
    ∀ η : ℝ, 0 < η →
      (∀ j, Result F standard j (ψ j) η) ∧ DepthAtAllWeights F η :=
  both F (fun n => ℚ ⊗[ℤ] A n) (fun j => rationalRegulator F j (r j))
    (fun j => integral_borel F j _ (b j)) G a T w ψ c

end Integral
end NumberFieldReview
#print axioms NumberFieldReview.integral_both
#print axioms NumberFieldReview.shared_rank
#print axioms NumberFieldReview.depth
#print axioms NumberFieldReview.both
#print axioms NumberFieldReview.from_existence
