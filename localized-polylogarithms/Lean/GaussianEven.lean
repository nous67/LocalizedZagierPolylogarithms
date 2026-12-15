import GaussianCharacter

/-!
# Gaussian character values in every even weight

On the unit circle only the uncorrected top series contributes.
In even weight its imaginary part has coefficients χ₄.
-/
open ZagierIntegral PeriodCriterion
namespace ZagierGaussian

private theorem term_even (m : ℕ) (he : Even m) (n : ℕ) :
    LSeries.term (fun k : ℕ => (ZMod.χ₄ k : ℂ)) m (n+1) =
      ((component m (term m Complex.I n) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _),Complex.cpow_natCast,
    component,if_pos he,term]
  have hd : ((n+1:ℕ) : ℂ)^m = ((((n+1:ℕ) : ℝ)^m : ℝ) : ℂ) := by push_cast; rfl
  rw [hd,Complex.div_ofReal_im,character_im,Complex.ofReal_div,Complex.ofReal_intCast]

theorem character_even (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) m = (globalPeriod m Complex.I : ℂ) := by
  have hs := globalPeriod_unit_series (show 1 < m by omega) Complex.norm_I
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,LSeries.term_zero,sub_zero]
  simp_rw [term_even m he]
  exact Complex.hasSum_ofReal.mpr hs

theorem even_ne (m : ℕ) (hm : 2 ≤ m) (he : Even m) : globalPeriod m Complex.I ≠ 0 := by
  have hs : 1 < (m : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < m by omega)
  have hn : LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) m ≠ 0 :=
    DirichletCharacter.LSeries_ne_zero_of_one_lt_re
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) hs
  rw [character_even m hm he] at hn
  exact fun h => hn (by rw [h,Complex.ofReal_zero])

end ZagierGaussian
#print axioms ZagierGaussian.character_even
#print axioms ZagierGaussian.even_ne
