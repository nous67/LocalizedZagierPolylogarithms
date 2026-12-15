import GoncharovSymmetry

/-!
# Propagating a zero region for a rational five-term function

A pair of zeros gives an additive identity on two nearby ratios. The
five pairs below eliminate the auxiliary ratios by two factorizations
of the same products.
-/

namespace GoncharovDilogr
set_option maxHeartbeats 2400000

variable {V : Type*} [AddCommGroup V]

def Good (f : ℚ → V) (d P Q : ℚ) : Prop :=
  0 < P ∧ 0 < Q ∧ f (Q / (P + Q + d*P*Q)) = 0 ∧
    f ((1+d*P) * (Q / (P+Q+d*P*Q))) = 0

namespace FiveRelation
variable {f : ℚ → V}

theorem add_of_good (h : FiveRelation f) {d P Q : ℚ} (hd : 0 < d) (hg : Good f d P Q) :
    f (1+d*P) + f (1+d*Q) = f ((1+d*P) * (1+d*Q)) := by
  obtain ⟨hP,hQ,h₁,h₂⟩ := hg
  let E := P+Q+d*P*Q
  let a := Q/E
  let b := (1+d*P)*a
  have hE : 0 < E := by unfold E; positivity
  have ha : 0 < a := div_pos hQ hE
  have hab : a < b := lt_mul_of_one_lt_left ha (lt_add_of_pos_right _ (mul_pos hd hP))
  have hb : b < 1 := by
    dsimp only [b,a]
    rw [← mul_div_assoc,div_lt_one hE]
    unfold E
    linarith
  have hba : b/a = 1+d*P := mul_div_cancel_right₀ _ ha.ne'
  have hratio : (1-a)/(1-b) = 1+d*Q := by
    apply (div_eq_iff (sub_ne_zero.mpr hb.ne')).mpr
    dsimp only [b,a]
    field_simp
    unfold E
    ring
  have ht := h a b ha.ne' (hab.trans hb).ne (ha.trans hab).ne' hb.ne hab.ne
  change f a = 0 at h₁
  change f b = 0 at h₂
  rw [h₁,h₂,hba,hratio,sub_zero,zero_add] at ht
  apply sub_eq_zero.mp
  convert ht using 1
  abel

private theorem factor (d P Q T : ℚ) (ht : 1 + d*T ≠ 0) :
    (1+d*P) * (1+d*Q) = (1+d*T) * (1+d*((P+Q-T+d*P*Q)/(1+d*T))) := by
  field_simp
  ring

private theorem add_five (h : FiveRelation f) {d A B C T S D : ℚ} (hd : 0 < d)
    (hS : S = (A+B-T+d*A*B)/(1+d*T)) (hD : D = (A+C-T+d*A*C)/(1+d*T))
    (hAC : Good f d A C) (hTD : Good f d T D) (hBD : Good f d B D)
    (hSC : Good f d S C) (hTS : Good f d T S) :
    f (1+d*A) + f (1+d*B) = f ((1+d*A) * (1+d*B)) := by
  have ht : 1+d*T ≠ 0 := (add_pos one_pos (mul_pos hd hTD.1)).ne'
  have eAC : (1+d*A) * (1+d*C) = (1+d*T) * (1+d*D) := by
    rw [hD]; exact factor d A C T ht
  have eAB : (1+d*A) * (1+d*B) = (1+d*T) * (1+d*S) := by
    rw [hS]; exact factor d A B T ht
  have eBD : (1+d*B) * (1+d*D) = (1+d*S) * (1+d*C) := by
    apply mul_left_cancel₀ ht
    linear_combination -(1+d*B) * eAC + (1+d*C) * eAB
  have a := h.add_of_good hd hAC
  have b := h.add_of_good hd hBD
  rw [eAC,← h.add_of_good hd hTD] at a
  rw [eBD,← h.add_of_good hd hSC] at b
  rw [eAB,← h.add_of_good hd hTS]
  calc
    _ = (f (1+d*A) + f (1+d*C)) + (f (1+d*B) + f (1+d*D)) -
        (f (1+d*C) + f (1+d*D)) := by abel
    _ = _ := by rw [a,b]; abel

theorem spread (h : FiveRelation f) (x y : ℚ) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hgood :
      let d := y-x
      let A := 1/x
      let B := 1/(1-y)
      let C := (A+B)/2
      let T := (2*A+B)/3
      let S := (A+B-T+d*A*B)/(1+d*T)
      let D := (A+C-T+d*A*C)/(1+d*T)
      Good f d A C ∧ Good f d T D ∧ Good f d B D ∧ Good f d S C ∧ Good f d T S) :
    f x = f y := by
  obtain ⟨hAC,hTD,hBD,hSC,hTS⟩ := hgood
  have e := add_five h (sub_pos.mpr hxy) rfl rfl hAC hTD hBD hSC hTS
  have e₁ : 1+(y-x)*(1/x) = y/x := by field_simp; ring
  have e₂ : 1+(y-x)*(1/(1-y)) = (1-x)/(1-y) := by
    have hn := sub_ne_zero.mpr hy.ne'
    field_simp
    ring
  rw [e₁,e₂] at e
  have h₀ := h x y hx.ne' (hxy.trans hy).ne (hx.trans hxy).ne' hy.ne hxy.ne
  rw [← e] at h₀
  apply sub_eq_zero.mp
  convert h₀ using 1
  abel

end FiveRelation
end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.add_of_good
#print axioms GoncharovDilogr.FiveRelation.spread
