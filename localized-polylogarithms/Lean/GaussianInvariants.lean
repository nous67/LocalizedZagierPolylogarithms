import GaussianField
import ZagierIntegral

/-! # The place, period scale, and a fourth root for every weight -/

noncomputable section
open NumberField
open scoped Classical
namespace ZagierGaussian
variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem card_all (m : ℕ) : Fintype.card (PeriodCriterion.Place K m) = 1 := by
  rw [PeriodCriterion.card_places,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) K (by decide),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K,zero_add,ite_self]
  decide

theorem scale_all (m : ℕ) : PeriodCriterion.scale K m = Real.pi ^ m / 2 := by
  rw [PeriodCriterion.scale,degree,card_all,field_discr]
  norm_num

theorem fourth (m : ℕ) : ∃ a : ZagierIntegral.Args K, a.val^4 = 1 ∧
    ∀ v : PeriodCriterion.Place K m, v.val.embedding a.val = Complex.I := by
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp (card_all K m)
  let i := IsCyclotomicExtension.zeta 4 ℚ K
  have hi : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hi2 : i^2 = -1 :=
    (hi.pow (by decide) (show 4 = 2 * 2 by decide)).eq_neg_one_of_two_right
  have hs : (v.val.embedding i)^2 = Complex.I^2 := by
    rw [← map_pow,hi2,map_neg,map_one,Complex.I_sq]
  obtain ⟨x,hx,he⟩ : ∃ x : K, x^2 = -1 ∧ v.val.embedding x = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨i,hi2,h⟩
    · exact ⟨-i,by rw [neg_sq,hi2],by rw [map_neg,h,neg_neg]⟩
  have hx0 : x ≠ 0 := by intro hz; rw [hz] at hx; norm_num at hx
  have hx1 : x ≠ 1 := by intro hz; rw [hz] at hx; norm_num at hx
  refine ⟨⟨x,hx0,hx1⟩,?_,fun w => ?_⟩
  · change x^4 = 1
    rw [show 4 = 2 * 2 by decide,pow_mul,hx]
    norm_num
  · rw [hv w]
    exact he

end ZagierGaussian
#print axioms ZagierGaussian.card_all
#print axioms ZagierGaussian.scale_all
#print axioms ZagierGaussian.fourth
