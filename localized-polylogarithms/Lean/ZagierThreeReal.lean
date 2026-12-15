import ZagierThreeEquation
import ZagierThreeUnit

/-!
# Real three-term relation without interval restrictions

Inversion leaves the corrected trilogarithm invariant. Thus reflection
interchanges the first two terms, and the substitution x ↦ -x/(1-x)
interchanges the outer terms. These two operations reduce any argument
to the interval from zero to one half.
-/
namespace ZagierThree

/-- At x = 1 the fraction is zero under the field convention 1/0 = 0.
Its trilogarithm is also the limiting value there by inversion. -/
theorem three_identity_real (x : ℝ) :
    D x + D (1-x) + D (-x/(1-x)) = D 1 := by
  let H := fun t : ℝ => D t + D (1-t) + D (-t/(1-t))
  have hr (t : ℝ) : H (1-t) = H t := by
    unfold H
    rw [sub_sub_cancel,add_comm (D (1-t)) (D t),
      show -(1-t)/t = (-t/(1-t))⁻¹ by rw [inv_div,div_neg,neg_div],D_inv]
  have hu (t : ℝ) (hp : 0 ≤ t) (hb : t ≤ 1) : H t = D 1 := by
    rcases le_total t (1/2) with ht|ht
    · exact three_identity t hp ht
    · rw [← hr t]
      exact three_identity (1-t) (by linarith) (by linarith)
  have hl (t : ℝ) (hb : t ≤ 1) : H t = D 1 := by
    rcases le_or_gt 0 t with ht|ht
    · exact hu t ht hb
    have hd : 0 < 1-t := by linarith
    have h1 : 1 - -t/(1-t) = (1-t)⁻¹ := by field_simp; ring
    have h2 : -(-t/(1-t))/(1 - -t/(1-t)) = t := by
      rw [h1,div_inv_eq_mul,neg_mul,div_mul_cancel₀ _ hd.ne',neg_neg]
    have he := hu (-t/(1-t)) (div_nonneg (neg_nonneg.mpr ht.le) hd.le)
      ((div_le_iff₀ hd).mpr (by linarith))
    unfold H at he ⊢
    rw [h2,h1,D_inv] at he
    exact (show _ = D (-t/(1-t)) + D (1-t) + D t by abel).trans he
  rcases le_total x 1 with hx|hx
  · exact hl x hx
  · exact (hr x).symm.trans (hl (1-x) (by linarith))

end ZagierThree
#print axioms ZagierThree.three_identity_real
