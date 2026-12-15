import GoncharovZagierTransfer
import ZagierLocalData

/-!
# Periods of cycles supported in the local region

The period on a formal letter is prescribed only in the region. Evaluate
the corrected columns there, then use the integral cycle condition to
cancel the lower logarithmic terms in their sum.
-/
noncomputable section
open scoped Classical
open GoncharovPeriod ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 830
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (p : Periods F)

theorem local_cycle_value (h : SymbolValues F i η p) (z : FormalZ F)
    (hl : Supported F η z) (hz : sumBoundary F (globalValues F) i z = 0) :
    p i (toFormal F i z) = sumPeriods F (globalValues F) i z := by
  let col : Args F → Reg F i := fun a σ =>
    globalPeriod (i+2) (σ.val.embedding a.val) +
      BBDR.lowerLogSum i (BBDR.krsCoeff (i+2)) (σ.val.embedding a.val)
  have hc (a : Args F) (ha : a ∈ z.support) : p i (integralSymbol F i a) = col a := by
    funext σ
    refine (h i le_rfl ⟨a.val,hl a ha⟩ σ).trans (global_normalized i (σ.val.embedding a.val) ?_).symm
    have hp := (abs_lt.mp (lt_of_le_of_lt
      (abs_norm_sub_norm_le (σ.val.embedding a.val) (1/2 : ℂ)) (hl a ha σ.val))).2
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hp
    linarith [min_le_right η (1/4)]
  let A := (Finsupp.linearCombination ℤ col).toAddMonoidHom
  refine Eq.trans ?_ (BBDR.krs_cycles F i A ?_ z hz)
  · simp only [toFormal,A,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,map_zsmul]
    exact Finset.sum_congr rfl fun a ha => by rw [hc a ha]
  · intro a σ
    simp only [A,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single,one_smul]
    rfl

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.local_cycle_value
