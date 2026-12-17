import RelativeVolume
import Eisenstein

/-!
# Every imaginary quadratic field in every odd weight at least three

The determinant uses the integral cycle 6[-1]. Its scalar is obtained
by relative leading coefficients, with no evaluation of a Gauss sum.
-/
noncomputable section
namespace ZagierBridge
open NumberField Module Eisenstein TauCeti.LFunctions TauCeti.Polylog
open scoped Classical

variable {n : ℕ}

theorem rational_odd_volume (hn : 2 ≤ n) (ho : Odd n) :
    ZetaVolume ℚ n (6 * D n (-1)) := by
  obtain ⟨q,he⟩ := odd_zeta hn
  have hz : dedekindZeta ℚ n = riemannZeta n :=
    dedekindZeta_rat_eq_riemannZeta (by rw [Complex.natCast_re]; exact_mod_cast hn)
  have hq : q ≠ 0 := by
    intro h
    apply TauCeti.dedekindZeta_ne_zero_of_one_lt_re (K := ℚ) (s := (n:ℂ))
      (by rw [Complex.natCast_re]; exact_mod_cast hn)
    rw [hz,he,h]
    simp
  refine ⟨q/6,div_ne_zero hq (by norm_num),?_⟩
  rw [rational_odd_places ho,Rat.numberField_discr,hz,he,D,
    ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  norm_num
  ring

variable (F : Type) [Field F] [NumberField F]

theorem minus_one_cycle (hn : 2 ≤ n) (h : places F n = 1) :
    ∃ w : Place F n → FormalZ F, closedSupport F n w ∧ (∀ j, Cycle (w j)) ∧
      determinant F n w = 6 * D n (-1) := by
  let a : Arg F := ⟨-1,by norm_num,by norm_num⟩
  refine ⟨fun _ => Finsupp.single a 6,?_,fun _ => six_cycle a (by norm_num [a]),?_⟩
  · intro _ b hb v
    have hba : b = a := by simpa using hb
    simp [hba,a]
  have hc : Fintype.card (Place F n) = 1 := h
  obtain ⟨v,_⟩ := Fintype.card_eq_one_iff.mp hc
  rw [determinant,Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hc v,Basis.toMatrix_apply]
  change column F n (Finsupp.single a (6:ℤ)) v = _
  rw [column,Finsupp.support_single _ (by norm_num : (6:ℤ) ≠ 0),
    Finset.sum_singleton,Finsupp.single_eq_same,show v.val.embedding a.val = -1 by simp [a],
    corrected_unit hn (by simp),zsmul_eq_mul]
  norm_num

theorem from_volume (hn : 2 ≤ n) {V : ℝ} (hv : ZetaVolume F n V) :
    V ≠ 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F n =
      (((q:ℝ) * scale F n * V : ℝ) : ℂ) := by
  obtain ⟨q,hq,he⟩ := hv
  have hs : (Real.sqrt |(discr F : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).ne'
  have hz : dedekindZeta F n ≠ 0 := TauCeti.dedekindZeta_ne_zero_of_one_lt_re
    (by rw [Complex.natCast_re]; exact_mod_cast hn)
  refine ⟨fun h => mul_ne_zero hz hs (by rw [he,h]; simp),q,hq,?_⟩
  rw [scale,← mul_div_assoc,div_mul_eq_mul_div,Complex.ofReal_div,eq_div_iff hs,he]

theorem imaginary_quadratic_odd [IsTotallyComplex F] (hF : finrank ℚ F = 2)
    (hn : 2 ≤ n) (ho : Odd n) :
    ∃ w : Place F n → FormalZ F, closedSupport F n w ∧ (∀ j, Cycle (w j)) ∧ determinant F n w ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F n =
        (((q:ℝ) * scale F n * determinant F n w : ℝ) : ℂ) := by
  obtain ⟨w,hs,hw,hd⟩ := minus_one_cycle F hn (imaginary_places F hF n)
  refine ⟨w,hs,hw,?_⟩
  rw [hd]
  exact from_volume F hn ((imaginary_odd_transfer F hF hn ho _).mpr (rational_odd_volume hn ho))

end ZagierBridge
#print axioms ZagierBridge.rational_odd_volume
#print axioms ZagierBridge.imaginary_quadratic_odd
