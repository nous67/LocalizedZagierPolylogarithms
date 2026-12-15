import GoncharovPeriodDepth
import GoncharovFullTail
import GoncharovThreeBottom
import GoncharovSpecFinal

/-!
# Depth for the formal specialization quotient over a number field

The external input is a family of period maps in the classical degrees.
It must evaluate on classical symbols as specified and have nonzero
determinant on a rational basis of the full primitives. Neither injectivity
on the truncated primitive space nor a formula for an iterated row is
assumed. No hypothesis concerns the depth filtration or its dimensions.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod Goncharov
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)

abbrev fullCut := Full.descend (W F) (fullCompatible F)

abbrev Periods := ∀ m : ℕ, ↥((formal F).K (m+2)) →ₗ[ℚ]
      (PeriodCriterion.Place F (m+2) → ℝ)

/-- Only periods through weight i+2 enter the hypothesis. -/
structure PeriodInput (p : Periods F) : Prop where
  determinant : ∀ m, m ≤ i → Det ((fullCut F).comp ((formal F).K (m+2)).subtype) (p m)
  symbol : ∀ m, m ≤ i → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (m+2)),
    p m ((formal F).letter (m+2) (by omega) (asUnit x)) σ =
      normalized (m+2) (σ.val.embedding x.val)

/-- The simultaneous span and the depth statement in every weight
2 through i+2 of the recursively defined quotient. -/
def Claim : Prop :=
  Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤ ∧
  (formal F).depthResult i (asUnit (F:=F) (η:=η)) (independent F) (anti F) (jacobi F)

theorem depth_from_periods (hη : 0 < η) (p : Periods F) (h : PeriodInput F i η p) :
    Claim F i η := by
  let R := Full.rationalData (W F) (Arel_le_W F) (compatible F) (fullCut F) p
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  have he : R.Determinants i :=
    (Full.rationalData_determinants_iff (W F) (Arel_le_W F) (compatible F)
      (fullCut F) hd p i).mpr h.determinant
  have hs : R.TailWedge := Full.tailWedge (W F) (Arel_le_W F) (compatible F) (fullCut F) hd p
  have hw : R.BottomWedge := Full.bottomWedge (W F) (Arel_le_W F) (compatible F) (fullCut F) hd p
  have hf : R.Formulas i η :=
    Full.rationalData_formulas (W F) (Arel_le_W F) (compatible F) (fullCut F) hd p i η h.symbol
  exact R.depth i hη he hs hw hf (independent F) (anti F) (jacobi F)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.depth_from_periods
