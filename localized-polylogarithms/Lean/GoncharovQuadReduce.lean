import GoncharovQuadCut
import GoncharovQuadCross
import GoncharovQuadSpecialize

/-!
# Removing the full cobracket of a quadrilateral

The four triangular faces have one alternating sum, the dilogarithm
of the cross ratio. Subtract the four classical trilogarithms given by
the successive triples and add one at that cross ratio. Each logarithm
then has zero coefficient in the full cut. The identity is used on a
generic family, so the four vertices here may be taken pairwise distinct.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 4200
variable (F : Type) [Field F]

private theorem w_add_left (A B : Full.G F) (T : Space (W F)) :
    w F (A+B) T = w F A T + w F B T := by
  rw [← sub_eq_iff_eq_add,← w_sub,add_sub_cancel_right]

private theorem w_add_right (A : Full.G F) (T U : Space (W F)) :
    w F A (T+U) = w F A T + w F A U := by
  rw [← sub_eq_iff_eq_add,← w_sub_right,add_sub_cancel_right]

private theorem cancel_four (a b c d : Full.G F) (P Q R S : Space (W F)) :
    w F (d-a) P + w F (a-b) Q + w F (b-c) R + w F (c-d) S +
      -w F (d+b-(a+c)) (P-Q+R-S) -
      (w F (b-a) S + w F (c-b) P + w F (d-c) Q + w F (a-d) R) = 0 := by
  simp only [w_sub,w_sub_right,w_add_left,w_add_right]
  abel

private theorem turn_three (a b c : F) : cor (W F) [b,c,a] = cor (W F) [a,b,c] := by
  have h := cyclic (W F) ((basic_le_Arel F).trans (Arel_le_W F)) [a,b,c] 1
  rw [List.rotate_cons_succ,List.rotate_zero] at h
  exact h

variable [Infinite F]

theorem triple_cut (a b c : F) (hab : a ≠ b) (hbc : b ≠ c) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly 3 ((c-b)/(a-b))) =
      w F (Full.log (c-b)-Full.log (b-a)) (cor (W F) [a,b,c]) := by
  have h₀ := sub_ne_zero.mpr hbc.symm
  have h₁ := sub_ne_zero.mpr hab
  rw [fullCut_poly_three F _ (div_ne_zero h₀ h₁),Full.log_div h₀ h₁,
      Full.log_symm a b,tri_norm a b c hab]
  generalize Full.log (c-b)-Full.log (b-a) = L
  generalize (formal F).poly 2 ((c-b)/(a-b)) = T
  have en : ((-T,0) : Full.V (W F)) = -(T,0) := Prod.ext rfl neg_zero.symm
  simp only [w,en,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  abel

variable {F}

def correction3 (a b c d : F) : A F :=
  (affine F).poly 3 (((d-a)*(c-b))/((b-a)*(c-d))) -
    ((affine F).poly 3 ((c-b)/(a-b)) + (affine F).poly 3 ((d-c)/(b-c)) +
      (affine F).poly 3 ((a-d)/(c-d)) + (affine F).poly 3 ((b-a)/(d-a)))

def flatten3 (a b c d : F) : A F := cor (Arel F) [a,b,c,d] + correction3 a b c d

omit [Infinite F] in
theorem flatten_weight (a b c d : F) : flatten3 a b c d ∈ (affine F).weights 3 := by
  let U := (affine F).weights 3
  have h (x) := (affine F).poly_mem_weights 3 x (by decide)
  exact U.add_mem ((affine F).cor_mem_weights (L:=[a,b,c,d]) rfl)
    (U.sub_mem (h _) (U.add_mem (U.add_mem (U.add_mem (h _) (h _)) (h _)) (h _)))

theorem flatten_cut (a b c d : F) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Full.descend (W F) (fullCompatible F) (bar F (flatten3 a b c d)) = 0 := by
  have h₁ := sub_ne_zero.mpr had.symm
  have h₂ := sub_ne_zero.mpr hbc.symm
  have h₃ := sub_ne_zero.mpr hab.symm
  have h₄ := sub_ne_zero.mpr hcd
  have hn := mul_ne_zero h₁ h₂
  have hr := mul_ne_zero h₃ h₄
  simp only [flatten3,correction3,map_add,map_sub,bar_cor,bar_poly_three]
  rw [quad_cut,fullCut_poly_three F _ (div_ne_zero hn hr),
    ← quad_cross a b c d hab hac had hbc hbd hcd,
    Full.log_div hn hr,Full.log_mul h₁ h₂,Full.log_mul h₃ h₄,
    triple_cut F a b c hab hbc,triple_cut F b c d hbc hcd,
    triple_cut F c d a hcd had.symm,triple_cut F d a b had.symm hab,
    turn_three F a c d,← turn_three F d a b,Full.log_symm a d,Full.log_symm c d,
    ← add_sub_assoc]
  exact cancel_four F _ _ _ _ _ _ _ _

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms triple_cut
#print axioms flatten_weight
#print axioms flatten_cut
