import Mathlib
import ZagierGlobalValues

/-!
# The Gaussian character and the Bloch–Wigner value at i

The imaginary part of each power of i is the integral character of
conductor four. Matching the absolutely convergent series on the unit
circle identifies the period with the Dirichlet L-value. Nonvanishing
follows in the half-plane of absolute convergence.
-/
open ZagierIntegral PeriodCriterion
namespace ZagierGaussian
set_option maxHeartbeats 1600000

theorem character_im (n : ℕ) : (Complex.I ^ n).im = (ZMod.χ₄ n : ℝ) := by
  rw [Complex.I_pow_eq_pow_mod,ZMod.χ₄_nat_mod_four]
  have hn := Nat.mod_lt n (by decide : 0 < 4)
  generalize n % 4 = m at *
  rw [ZMod.χ₄_nat_eq_if_mod_four m]
  interval_cases m <;> norm_num [Complex.I_pow_three,Complex.I_sq]

private theorem term_match (n : ℕ) :
    LSeries.term (fun k : ℕ => (ZMod.χ₄ k : ℂ)) 2 (n+1) =
      ((component 2 (term 2 Complex.I n) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _),Complex.cpow_two,
    component,if_pos (by decide : Even 2),term]
  have he : ((n+1:ℕ) : ℂ)^2 = ((((n+1:ℕ) : ℝ)^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.div_ofReal_im,character_im,Complex.ofReal_div,Complex.ofReal_intCast]

theorem character_value :
    LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) 2 = (globalPeriod 2 Complex.I : ℂ) := by
  have hs := globalPeriod_unit_series (by decide : 1 < 2) Complex.norm_I
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,LSeries.term_zero,sub_zero]
  simp_rw [term_match]
  exact Complex.hasSum_ofReal.mpr hs

theorem I_ne : globalPeriod 2 Complex.I ≠ 0 := by
  have hn : LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) 2 ≠ 0 :=
    DirichletCharacter.LSeries_ne_zero_of_one_lt_re
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (s := 2) (by norm_num)
  rw [character_value] at hn
  exact fun h => hn (by rw [h,Complex.ofReal_zero])

end ZagierGaussian
#print axioms ZagierGaussian.character_im
#print axioms ZagierGaussian.character_value
#print axioms ZagierGaussian.I_ne
