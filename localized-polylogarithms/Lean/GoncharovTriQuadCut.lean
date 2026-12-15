import GoncharovQuadReduce

/-!
# The full cut of a corrected quadrilateral with repeated vertices

A triangle with two equal vertices is zero by translation and sparsity.
Consequently the alternating face sum is still the dilogarithm of the
totalized cross ratio. An adjacent collision gives argument zero and a
lone opposite collision gives argument one. All cut formulas therefore
extend to arbitrary quadruples, including singular specializations.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 4600

variable (F : Type) [Field F] [Infinite F]

omit [Infinite F] in
private theorem tri_cyclic_aux (a b c : F) :
    cor (W F) [b,c,a] = cor (W F) [a,b,c] := by
  have ht := cyclic (W F) ((basic_le_Arel F).trans (Arel_le_W F)) [a,b,c] 1
  rw [List.rotate_cons_succ,List.rotate_zero] at ht
  exact ht

theorem tri_norm_all (a b c : F) :
    cor (W F) [a,b,c] = -(formal F).poly 2 ((c-b)/(a-b)) := by
  rcases eq_or_ne a b with rfl|h
  · rw [sub_self,div_zero,formal_poly_zero,neg_zero,
      ← translate (W F) (Arel_le_W F) (-a) [a,a,c]]
    simp only [List.map_cons,List.map_nil,← sub_eq_add_neg,sub_self]
    by_cases e : c-a = 0
    · rw [e]
      exact (formal F).sparse (fun _ => 1) [none,none,none] (by decide)
    · exact (formal F).sparse (fun _ => Units.mk0 (c-a) e) [none,none,some 0] (by decide)
  · exact tri_norm a b c h

theorem tri_swap_all (a b c : F) :
    cor (W F) [b,a,c] = -cor (W F) [a,b,c] := by
  rcases eq_or_ne a b with rfl|h
  · simp [tri_norm_all,formal_poly_zero]
  rw [tri_norm_all,tri_standard a b c h]

private theorem tri_aa (a c : F) : cor (W F) [a,a,c] = 0 := by
  simp [tri_norm_all,formal_poly_zero]

private theorem tri_ab (a b : F) : cor (W F) [a,b,b] = 0 := by
  simp [tri_norm_all,formal_poly_zero]

private theorem tri_aba (a b : F) : cor (W F) [a,b,a] = 0 := by
  rw [tri_cyclic_aux F a a b,tri_aa]

theorem quad_cross_all (a b c d : F) :
    cor (W F) [b,c,d] - cor (W F) [a,c,d] +
      cor (W F) [a,b,d] - cor (W F) [a,b,c] =
        (formal F).poly 2 (((d-a)*(c-b))/((b-a)*(c-d))) := by
  rcases eq_or_ne a b with rfl|hab
  · simp [tri_aa,formal_poly_zero]
  rcases eq_or_ne b c with rfl|hbc
  · simp [tri_aa,tri_ab,formal_poly_zero]
  rcases eq_or_ne c d with rfl|hcd
  · simp [tri_ab,formal_poly_zero]
  rcases eq_or_ne a d with rfl|had
  · rw [tri_cyclic_aux F a b c]
    simp [tri_aba,formal_poly_zero]
  rcases eq_or_ne a c with rfl|hac
  · have hr : ((d-a)*(a-b))/((b-a)*(a-d)) = 1 := by
      apply (div_eq_one_iff_eq (mul_ne_zero (sub_ne_zero.mpr hab.symm)
        (sub_ne_zero.mpr had))).mpr
      ring
    rw [hr,formal_poly_one,tri_aa,tri_aba,tri_swap_all F a b d]
    abel
  rcases eq_or_ne b d with rfl|hbd
  · have hr : ((b-a)*(c-b))/((b-a)*(c-b)) = 1 :=
      div_self (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd))
    rw [hr,formal_poly_one,tri_aba,tri_ab,← tri_cyclic_aux F a c b,
      tri_swap_all F b c a,tri_cyclic_aux F a b c]
    abel
  exact quad_cross a b c d hab hac had hbc hbd hcd

omit [Infinite F] in
private theorem w_zero_aux (L : Full.G F) : w F L 0 = 0 := by
  simpa only [sub_self] using w_sub_right F L 0 0

theorem triple_cut_all (a b c : F) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly 3 ((c-b)/(a-b))) =
      w F (Full.log (c-b)-Full.log (b-a)) (cor (W F) [a,b,c]) := by
  rcases eq_or_ne a b with rfl|hab
  · rw [sub_self,div_zero,formal_three_zero,map_zero,tri_aa,w_zero_aux]
  rcases eq_or_ne b c with rfl|hbc
  · rw [sub_self,zero_div,formal_three_zero,map_zero,tri_ab,w_zero_aux]
  exact triple_cut F a b c hab hbc

private theorem cross_cut_all (a b c d : F) :
    Full.descend (W F) (fullCompatible F)
      ((formal F).poly 3 (((d-a)*(c-b))/((b-a)*(c-d)))) =
    -w F (Full.log (d-a)+Full.log (c-b)-(Full.log (b-a)+Full.log (c-d)))
      (cor (W F) [b,c,d] - cor (W F) [a,c,d] +
        cor (W F) [a,b,d] - cor (W F) [a,b,c]) := by
  rw [quad_cross_all]
  by_cases he : ((d-a)*(c-b))/((b-a)*(c-d)) = 0
  · rw [he,formal_three_zero,formal_poly_zero,map_zero,w_zero_aux,neg_zero]
  have hn : (d-a)*(c-b) ≠ 0 := fun h => he (by rw [h,zero_div])
  have hd : (b-a)*(c-d) ≠ 0 := fun h => he (by rw [h,div_zero])
  rw [fullCut_poly_three F _ he,Full.log_div hn hd,
    Full.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Full.log_mul (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)]

omit [Infinite F] in
private theorem cancel_all (a b c d : Full.G F) (P Q R S : Space (W F)) :
    w F (d-a) P + w F (a-b) Q + w F (b-c) R + w F (c-d) S +
      -w F (d+b-(a+c)) (P-Q+R-S) -
      (w F (b-a) S + w F (c-b) P + w F (d-c) Q + w F (a-d) R) = 0 := by
  have wl (A B : Full.G F) (T : Space (W F)) :
      w F (A+B) T = w F A T + w F B T := by
    rw [← sub_eq_iff_eq_add,← w_sub,add_sub_cancel_right]
  have wr (A : Full.G F) (T U : Space (W F)) :
      w F A (T+U) = w F A T + w F A U := by
    rw [← sub_eq_iff_eq_add,← w_sub_right,add_sub_cancel_right]
  simp only [w_sub,w_sub_right,wl,wr]
  abel

theorem flatten_cut_all (a b c d : F) :
    Full.descend (W F) (fullCompatible F) (bar F (flatten3 a b c d)) = 0 := by
  simp only [flatten3,correction3,map_add,map_sub,bar_cor,bar_poly_three]
  rw [quad_cut,cross_cut_all,triple_cut_all F a b c,triple_cut_all F b c d,
    triple_cut_all F c d a,triple_cut_all F d a b,tri_cyclic_aux F a c d,
    ← tri_cyclic_aux F d a b,Full.log_symm a d,Full.log_symm c d,← add_sub_assoc]
  exact cancel_all F _ _ _ _ _ _ _ _

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms tri_norm_all
#print axioms tri_swap_all
#print axioms quad_cross_all
#print axioms triple_cut_all
#print axioms flatten_cut_all
