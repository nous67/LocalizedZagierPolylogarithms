import GoncharovTriDeriv
import GoncharovBWEvalPeriod

/-! # Continuity of the trilogarithm on rational families, including poles -/
noncomputable section
open Bornology Filter ZagierIntegral
open scoped Topology
namespace GoncharovBW

theorem T_at_infty :
    Tendsto (globalPeriod 3) (cobounded ℂ) (𝓝 (globalPeriod 3 0)) :=
  ((continuous_T.tendsto 0).comp tendsto_inv₀_cobounded).congr (fun z => T_inv z)

theorem T_comp_ev {F : Type} [Field F] (σ : F →+* ℂ) (x : RatFunc F) :
    Continuous (fun z => globalPeriod 3 (ev σ x z)) :=
  continuous_comp_ev σ (globalPeriod 3) continuous_T T_at_infty x

end GoncharovBW
#print axioms GoncharovBW.T_at_infty
#print axioms GoncharovBW.T_comp_ev
