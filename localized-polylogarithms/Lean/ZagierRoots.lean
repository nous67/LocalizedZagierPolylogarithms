import ZagierRegulator
import GoncharovPowers

/-!
# A direct integral witness at a root of unity

The last multiplicative slot has finite order. Multiplying the symbol
by that order kills the ordinary integral boundary even in weight two.
The witness at -1 is independent of every regulator comparison.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical TensorProduct
namespace ZagierRoots
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4200

variable {F : Type} [Field F]
theorem torsion (v : Values F) (i : ℕ) (a : Args F) (t : ℕ) (h : a.val ^ t = 1) :
    sumBoundary F v i (Finsupp.single a (t:ℤ)) = 0 := by
  have hz : (t:ℤ) • logZ F a.val = 0 := by
    rw [natCast_zsmul,logZ,← DirectSymbol.log_pow,h,DirectSymbol.log_one]
  simp only [sumBoundary,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single]
  cases i with
  | zero =>
    change (t:ℤ) • (exteriorPower.ιMulti ℤ 2) ![logZ F (1-a.val),logZ F a.val] = 0
    let w := ![logZ F (1-a.val),logZ F a.val]
    have hh := (exteriorPower.ιMulti ℤ 2).map_update_smul w 1 (t:ℤ) (w 1)
    rw [Function.update_eq_self] at hh
    refine hh.symm.trans ((exteriorPower.ιMulti ℤ 2).map_coord_zero 1 ?_)
    rw [Function.update_self]
    exact hz
  | succ j =>
    change (t:ℤ) • (s F v j a.val ⊗ₜ[ℤ] logZ F a.val) = 0
    rw [← TensorProduct.tmul_smul, hz, TensorProduct.tmul_zero]

def minus : Args ℚ := ⟨-1,by norm_num⟩
def witness : FormalZ ℚ := Finsupp.single minus 2

theorem cycle (i : ℕ) : sumBoundary ℚ (globalValues ℚ) i witness = 0 := by
  exact torsion (globalValues ℚ) i minus 2 (by norm_num [minus])

theorem column (i : ℕ) (p : Place ℚ (i+2)) :
    classicalColumn ℚ i witness p = 2 * globalPeriod (i+2) (-1) := by
  rw [globalPeriod_closed _ (by norm_num : ‖(-1:ℂ)‖ ≤ 1)]
  rw [classicalColumn,witness,Finsupp.support_single_ne_zero _ (by norm_num : (2:ℤ) ≠ 0),Finset.sum_singleton,Finsupp.single_eq_same]
  change ((2:ℤ) • period ℚ (i+2) p minus.val) = _
  simp [minus,period,two_mul]

theorem det (i : ℕ) (hc : Fintype.card (Place ℚ (i+2)) = 1) :
    (basis ℚ i).det (fun _ => classicalColumn ℚ i witness) =
      2 * globalPeriod (i+2) (-1) := by
  obtain ⟨p,_⟩ := Fintype.card_eq_one_iff.mp hc
  rw [Module.Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hc p,
    Module.Basis.toMatrix_apply]
  simpa only [basis,Pi.basisFun_repr] using column i p

end ZagierRoots
#print axioms ZagierRoots.torsion
#print axioms ZagierRoots.cycle
#print axioms ZagierRoots.det
