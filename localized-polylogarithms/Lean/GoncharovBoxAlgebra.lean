import GoncharovSymmetry

/-!
# Propagating a zero region for a five-term function over a field

A pair of zeros gives an additive identity on two nearby ratios. The
five pairs below eliminate the auxiliary ratios by two factorizations
of the same products.
-/

namespace GoncharovDilogr.Box
set_option maxHeartbeats 2400000

variable {F V : Type*} [Field F] [AddCommGroup V]

def Good (f : F → V) (d P Q : F) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ 1+d*P ≠ 0 ∧ 1+d*Q ≠ 0 ∧ P+Q+d*P*Q ≠ 0 ∧ f (Q / (P + Q + d*P*Q)) = 0 ∧
    f ((1+d*P) * (Q / (P+Q+d*P*Q))) = 0

variable {f : F → V}

theorem add_of_good (h : FiveRelation f) {d P Q : F} (hd : d ≠ 0) (hg : Good f d P Q) :
    f (1+d*P) + f (1+d*Q) = f ((1+d*P) * (1+d*Q)) := by
  obtain ⟨hP,hQ,hU,hV,hE,h₁,h₂⟩ := hg
  let E := P+Q+d*P*Q
  let a := Q/E
  let b := (1+d*P)*a
  change E ≠ 0 at hE
  have ha : a ≠ 0 := div_ne_zero hQ hE
  have hb : b ≠ 0 := mul_ne_zero hU ha
  have ha' : a ≠ 1 := by
    intro e
    have e' : Q = E := (div_eq_one_iff_eq hE).mp e
    apply mul_ne_zero hP hV
    unfold E at e'
    linear_combination -e'
  have hb' : b ≠ 1 := by
    intro e
    dsimp only [b,a] at e
    rw [← mul_div_assoc,div_eq_one_iff_eq hE] at e
    apply hP
    unfold E at e
    linear_combination -e
  have hba : b/a = 1+d*P := mul_div_cancel_right₀ _ ha
  have hab : a ≠ b := by
    intro e
    rw [← e,div_self ha] at hba
    exact mul_ne_zero hd hP (by linear_combination -hba)
  have hratio : (1-a)/(1-b) = 1+d*Q := by
    apply (div_eq_iff (sub_ne_zero.mpr hb'.symm)).mpr
    dsimp only [b,a]
    field_simp
    unfold E
    ring
  have ht := h a b ha ha' hb hb' hab
  change f a = 0 at h₁
  change f b = 0 at h₂
  rw [h₁,h₂,hba,hratio,sub_zero,zero_add] at ht
  apply sub_eq_zero.mp
  convert ht using 1
  abel

private theorem factor (d P Q T : F) (ht : 1 + d*T ≠ 0) :
    (1+d*P) * (1+d*Q) = (1+d*T) * (1+d*((P+Q-T+d*P*Q)/(1+d*T))) := by
  field_simp
  ring

private theorem add_five (h : FiveRelation f) {d A B C T S D : F} (hd : d ≠ 0)
    (hS : S = (A+B-T+d*A*B)/(1+d*T)) (hD : D = (A+C-T+d*A*C)/(1+d*T))
    (hAC : Good f d A C) (hTD : Good f d T D) (hBD : Good f d B D)
    (hSC : Good f d S C) (hTS : Good f d T S) :
    f (1+d*A) + f (1+d*B) = f ((1+d*A) * (1+d*B)) := by
  have ht : 1+d*T ≠ 0 := hTD.2.2.1
  have eAC : (1+d*A) * (1+d*C) = (1+d*T) * (1+d*D) := by
    rw [hD]; exact factor d A C T ht
  have eAB : (1+d*A) * (1+d*B) = (1+d*T) * (1+d*S) := by
    rw [hS]; exact factor d A B T ht
  have eBD : (1+d*B) * (1+d*D) = (1+d*S) * (1+d*C) := by
    apply mul_left_cancel₀ ht
    linear_combination -(1+d*B) * eAC + (1+d*C) * eAB
  have a := add_of_good h hd hAC
  have b := add_of_good h hd hBD
  rw [eAC,← add_of_good h hd hTD] at a
  rw [eBD,← add_of_good h hd hSC] at b
  rw [eAB,← add_of_good h hd hTS]
  calc
    _ = (f (1+d*A) + f (1+d*C)) + (f (1+d*B) + f (1+d*D)) -
        (f (1+d*C) + f (1+d*D)) := by abel
    _ = _ := by rw [a,b]; abel

theorem spread (h : FiveRelation f) (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hxy : x ≠ y)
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
  have e := add_five h (sub_ne_zero.mpr hxy.symm) rfl rfl hAC hTD hBD hSC hTS
  have e₁ : 1+(y-x)*(1/x) = y/x := by field_simp; ring
  have e₂ : 1+(y-x)*(1/(1-y)) = (1-x)/(1-y) := by
    have hn := sub_ne_zero.mpr hy'.symm
    field_simp
    ring
  rw [e₁,e₂] at e
  have h₀ := h x y hx hx' hy hy' hxy
  rw [← e] at h₀
  apply sub_eq_zero.mp
  convert h₀ using 1
  abel

end GoncharovDilogr.Box
#print axioms GoncharovDilogr.Box.add_of_good
#print axioms GoncharovDilogr.Box.spread
