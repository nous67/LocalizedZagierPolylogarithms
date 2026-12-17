import SymbolRank

/-!
# A kernel criterion for constructing the algebraic comparison

Only the image of stabilization is used. Neither a splitting nor a
surjectivity assertion for stabilization is needed. The two hypotheses
about the bar map are displayed explicitly in the final statement.
-/
noncomputable section
namespace ZagierRank
open NumberField ZagierSymbols BBDR
open scoped Classical

variable (F : Type) [Field F] [NumberField F]
    {H : Type} [AddCommGroup H] [Module ℚ H]
    (stabilize : H →ₗ[ℚ] WeightSpace F 0) (bar : H →ₗ[ℚ] Ambient F)

omit [NumberField F] in
/-- A compatible map on the image of stabilization exists if the bar map
kills every class lost under stabilization. -/
theorem comparison_of_kernel
    (hk : LinearMap.ker stabilize ≤ LinearMap.ker bar)
    (hit : ∀ z : Cycle F 0, ∃ c, bar c = symbol F z) : SymbolComparison F := by
  let e := LinearMap.quotKerEquivRange stabilize
  let lift := (LinearMap.ker stabilize).liftQ bar hk
  refine ⟨LinearMap.range stabilize,lift.comp e.symm.toLinearMap,?_⟩
  intro z
  obtain ⟨c,hc⟩ := hit z
  refine ⟨e ((LinearMap.ker stabilize).mkQ c),?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact hc

theorem rank_of_kernel [IsTotallyComplex F]
    (hk : LinearMap.ker stabilize ≤ LinearMap.ker bar)
    (hit : ∀ z : Cycle F 0, ∃ c, bar c = symbol F z) : RankBound F :=
  symbol_upper F (comparison_of_kernel F stabilize bar hk hit)

end ZagierRank
#print axioms ZagierRank.comparison_of_kernel
#print axioms ZagierRank.rank_of_kernel
