import ZagierIntegral
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Inversion of integral symbols in weight two

The usual period inversion does not give an integral symbol relation
for the ordinary exterior square over ℤ. The example is x = 2 in ℚ.
-/
noncomputable section
open ZagierIntegral
namespace ZagierInversion
set_option maxHeartbeats 1600000

def signBit : Additive ℚˣ →+ ZMod 2 where
  toFun x := if x.toMul.val < 0 then 1 else 0
  map_zero' := by change (if (1 : ℚ) < 0 then 1 else 0) = (0 : ZMod 2); norm_num
  map_add' x y := by
    change (if x.toMul.val * y.toMul.val < 0 then 1 else 0) = _
    rcases lt_or_gt_of_ne x.toMul.ne_zero with hx|hx <;>
      rcases lt_or_gt_of_ne y.toMul.ne_zero with hy|hy
    · rw [if_neg (mul_pos_of_neg_of_neg hx hy).not_gt, if_pos hx, if_pos hy]
      decide
    · rw [if_pos (mul_neg_of_neg_of_pos hx hy), if_pos hx, if_neg hy.not_gt, add_zero]
    · rw [if_pos (mul_neg_of_pos_of_neg hx hy), if_neg hx.not_gt, if_pos hy, zero_add]
    · rw [if_neg (mul_pos hx hy).not_gt, if_neg hx.not_gt, if_neg hy.not_gt, zero_add]

def valBit : Additive ℚˣ →+ ZMod 2 where
  toFun x := (padicValRat 2 x.toMul.val : ZMod 2)
  map_zero' := by change (padicValRat 2 1 : ZMod 2) = 0; simp
  map_add' x y := by
    change (padicValRat 2 (x.toMul.val * y.toMul.val) : ZMod 2) = _
    rw [padicValRat.mul x.toMul.ne_zero y.toMul.ne_zero, Int.cast_add]

def pair : Additive ℚˣ [⋀^Fin 2]→ₗ[ℤ] ZMod 2 where
  toFun v := signBit (v 0) * valBit (v 1) - signBit (v 1) * valBit (v 0)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update, map_zsmul, zsmul_eq_mul] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem bot_two_ne_zero : bot ℚ 2 ≠ 0 := by
  intro h
  have hp := congrArg (exteriorPower.alternatingMapLinearEquiv pair) h
  rw [bot, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at hp
  change signBit (logZ ℚ (1-2)) * valBit (logZ ℚ 2) -
    signBit (logZ ℚ 2) * valBit (logZ ℚ (1-2)) = 0 at hp
  have h₂ : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  norm_num [signBit, valBit, logZ, DirectSymbol.logValue, h₂] at hp

theorem bot_half_zero : bot ℚ (1/2) = 0 := by
  rw [bot,show (1 - 1/2 : ℚ) = 1/2 by norm_num]
  exact (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

theorem boundary_ne_zero : bot ℚ 2 + bot ℚ (1/2) ≠ 0 := by
  rw [bot_half_zero, add_zero]
  exact bot_two_ne_zero

theorem symbols_ne_zero (v : Values ℚ) : s ℚ v 0 2 + s ℚ v 0 (1/2) ≠ 0 := by
  intro h
  have he := congrArg (δ ℚ v 0) h
  rw [map_add,δ_two ℚ v 2 (by norm_num),δ_two ℚ v (1/2) (by norm_num),map_zero] at he
  exact boundary_ne_zero he

theorem twice_boundary_zero : (2:ℤ) • (bot ℚ 2 + bot ℚ (1/2)) = 0 := by
  rw [bot_half_zero, add_zero, two_smul, bot, show (1-2:ℚ) = -1 by norm_num]
  let v := ![logZ ℚ (-1), logZ ℚ 2]
  have h := (exteriorPower.ιMulti ℤ 2).map_update_add v 0 (v 0) (v 0)
  rw [Function.update_eq_self] at h
  refine h.symm.trans ((exteriorPower.ιMulti ℤ 2).map_coord_zero 0 ?_)
  rw [Function.update_self]
  change logZ ℚ (-1) + logZ ℚ (-1) = 0
  unfold logZ
  rw [← DirectSymbol.log_mul _ (by norm_num) (by norm_num), neg_one_mul, neg_neg,
    DirectSymbol.log_one]

theorem twice_symbols_zero (v : Values ℚ) :
    (2:ℤ) • (s ℚ v 0 2 + s ℚ v 0 (1/2)) = 0 := by
  apply ZagierIntegral.inj ℚ v 0
  · rw [map_zsmul, map_add, δ_two ℚ v 2 (by norm_num), δ_two ℚ v (1/2) (by norm_num)]
    exact twice_boundary_zero
  · funext p
    exact False.elim ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (p.property (by norm_num))) (NumberField.IsTotallyReal.isReal p.val))

end ZagierInversion

#print axioms ZagierInversion.boundary_ne_zero
#print axioms ZagierInversion.symbols_ne_zero
#print axioms ZagierInversion.twice_boundary_zero
#print axioms ZagierInversion.twice_symbols_zero

