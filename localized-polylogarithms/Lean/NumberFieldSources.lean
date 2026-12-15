import NumberFieldReview
import GoncharovEdgeComparisonPullback
import ZagierPublishedNormalization

/-!
# Source statements sufficient for the two number-field conclusions

The arithmetic spaces in this statement are rationalizations of the
same family of abelian groups. Borel's volume uses the integral image.
The cycle diagram uses the Beilinson normalization. At the Hodge input
the map acts on the classical correlator in the Hodge target. Its
value is needed only locally and from weight four on.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec.EdgeRealization
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3900

namespace NumberFieldReview
variable (F : Type) [Field F] [NumberField F]
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (G : EdgeRealization F K) (D : CorrelatorRealization F K G)
    (a : ℕ → ℝ)

/-- One radius per weight is enough. No period hypothesis in weights
two and three, and no formula on a boundary circle. -/
def LocalPeriods : Prop :=
  ∀ j : ℕ, 4 ≤ j+2 → a (j+2) ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, ‖z - 1/2‖ < min δ (1/4) →
      CorrelatorRealization.evaluation F K G D a j z

theorem compatible_windows (h : LocalPeriods F K G D a) (i : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ Window F K G a (CorrelatorRealization.functionals F K G D) i ε := by
  have step (j : ℕ) : ∃ δ : ℝ, 0 < δ ∧ (4 ≤ j+2 → a (j+2) ≠ 0 ∧
      ∀ z : ℂ, ‖z-1/2‖ < min δ (1/4) →
        CorrelatorRealization.evaluation F K G D a j z) := by
    by_cases hj : 4 ≤ j+2
    · obtain ⟨ha,δ,hd,hv⟩ := h j hj
      exact ⟨δ,hd,fun _ => ⟨ha,hv⟩⟩
    · exact ⟨1,one_pos,fun hv => (hj hv).elim⟩
  choose δ hδ hv using step
  have joint (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ j, j ≤ m → ε ≤ δ j := by
    induction m with
    | zero =>
      exact ⟨δ 0,hδ 0,fun j hj => by simp [show j = 0 by omega]⟩
    | succ m ih =>
      obtain ⟨ε,he,hb⟩ := ih
      refine ⟨min ε (δ (m+1)),lt_min he (hδ _),fun j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl|hl
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb _ (by omega))
  obtain ⟨ε,hε,hb⟩ := joint i
  refine ⟨ε,hε,fun j hn hj => ⟨(hv j hn).1,fun x σ => ?_⟩⟩
  rw [CorrelatorRealization.pullback_word]
  exact (hv j hn).2 _ ((x.property σ.val).trans_le (min_le_min (hb j hj) le_rfl))

variable (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (β ρ : ∀ j, A (j+2) →+ target F j)
    (R : EdgeRealization F (fun n => ℚ ⊗[ℤ] A n))
    (T : CorrelatorRealization F (fun n => ℚ ⊗[ℤ] A n) R)

/-- The diagram is assumed only on cycles in the integral quotient.
The image rank is a conclusion for that very map. Neither finite
generation of the image nor regulator proportionality on the edge
is needed for this version. -/
theorem from_sources
    (hb : ∀ j, IntegralBorel F j (β j))
    (hr : ∀ j x, β j x = (2:ℕ) • ρ j x)
    (ψ : ∀ j, NativeQuot F standard j →+ (ℚ ⊗[ℤ] A (j+2)))
    (hc : ∀ j, Diagram F standard j (rationalRegulator F j (ρ j)) (ψ j))
    (hp : LocalPeriods F (fun n => ℚ ⊗[ℤ] A n) R T a) :
    ∀ η : ℝ, 0 < η →
      (∀ j, Result F standard j (ψ j) η) ∧ DepthAtAllWeights F η :=
  both F (fun n => ℚ ⊗[ℤ] A n) (fun j => rationalRegulator F j (ρ j))
    (fun j => borel_to_beilinson F j (β j) (ρ j) (hb j) (hr j))
    R a (CorrelatorRealization.functionals F _ R T)
    (compatible_windows F _ R T a hp) ψ hc

end NumberFieldReview
#print axioms NumberFieldReview.compatible_windows
#print axioms NumberFieldReview.from_sources
