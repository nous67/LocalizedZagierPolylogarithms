import GoncharovKRSExpansion
import ZagierExternal

/-!
# Restricting the global triangular period formula to the local symbols

On the closed unit disc all positive logarithmic corrections can be
read from the same series as the leading period. The change of index
from logarithmic power k to lower weight j-k+2 preserves parity.
-/
noncomputable section
open scoped Classical
open Goncharov GoncharovPeriod Finset
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

/-- A normalized identity on every nondegenerate argument in the field. -/
def GlobalValues (p : Periods F) : Prop :=
  ∀ j, j ≤ i → ∀ (a : ZagierIntegral.Args F) (σ : PeriodCriterion.Place F (j+2)),
    p j ((formal F).letter (j+2) (by omega) (Units.mk0 a.val a.property.1)) σ =
      ZagierIntegral.globalPeriod (j+2) (σ.val.embedding a.val) +
        BBDR.lowerLogSum j (BBDR.krsCoeff (j+2)) (σ.val.embedding a.val)

theorem global_normalized (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ZagierIntegral.globalPeriod (j+2) z + BBDR.lowerLogSum j (BBDR.krsCoeff (j+2)) z =
      normalized (j+2) z := by
  rw [normalized, ZagierIntegral.globalPeriod_closed _ hz, BBDR.lowerLogSum,
    sum_filter, Nat.add_sub_cancel]
  apply congrArg (PeriodCriterion.zagier (j+2) z + ·)
  refine sum_bij (fun k _ => j-k) ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_range.mpr (show j-k < j by omega)
  · intro k hk l hl hkl
    have hk' := mem_Icc.mp hk
    have hl' := mem_Icc.mp hl
    change j-k = j-l at hkl
    omega
  · intro l hl
    have := mem_range.mp hl
    exact ⟨j-l, mem_Icc.mpr (by constructor <;> omega), show j-(j-l) = l by omega⟩
  · intro k hk
    have := mem_Icc.mp hk
    rw [show j+2-(j-k+2) = k by omega, show j-k+2 = j+2-k by omega,
      ZagierIntegral.globalPeriod_closed _ hz]
    by_cases he : Even k
    · rw [if_pos he, if_pos he, BBDR.krsCoeff, GoncharovTensor.krsFactor]
      ring
    · rw [if_neg he, if_neg he]

theorem global_local (η : ℝ) (p : Periods F) (h : GlobalValues F i p) :
    SymbolValues F i η p := by
  intro j hj x σ
  let a : ZagierIntegral.Args F := ⟨x.val, ZagierSpan.excludes F x.property⟩
  refine (h j hj a σ).trans (global_normalized j (σ.val.embedding x.val) ?_)
  have hp := (abs_lt.mp (lt_of_le_of_lt
    (abs_norm_sub_norm_le (σ.val.embedding x.val) (1/2 : ℂ)) (x.property σ.val))).2
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hp
  linarith [min_le_right η (1/4)]

end GoncharovCut.Presentation.Spec

#print axioms GoncharovCut.Presentation.Spec.global_normalized
#print axioms GoncharovCut.Presentation.Spec.global_local
