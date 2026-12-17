import ProjectDefs
import Rank

/-!
# Apply the assembled rank estimate to the project's own comparison

All definitions of periods, cycles and the comparison interface come from
the main Lean development. The existence of a realization containing those
periods is a hypothesis. The numerical bound is a theorem of this build.
-/
noncomputable section
namespace ZagierRank
open NumberField BBDR BBDR.PeriodDescent ZagierIntegral
open scoped Classical

variable (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (i : ℕ)

theorem project_upper : UpperRank.Upper F i (E := WeightSpace F i) :=
  upper F i

def toCover (ρ : WeightSpace F i →ₗ[ℚ] Reg F i) (h : ContainsPeriods F i ρ) :
    Cover F i where
  E := WeightSpace F i
  ρ := ρ
  upper := project_upper F i
  contains := h

theorem comparison_suffices (k : ℕ)
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L], ∀ j < k,
      ∃ ρ : WeightSpace L j →ₗ[ℚ] Reg L j, ContainsPeriods L j ρ) :
    Below k := by
  intro L _ _ _ j hj
  obtain ⟨ρ,hρ⟩ := h L j hj
  exact ⟨toCover L j ρ hρ⟩

end ZagierRank
#print axioms ZagierRank.project_upper
#print axioms ZagierRank.comparison_suffices
