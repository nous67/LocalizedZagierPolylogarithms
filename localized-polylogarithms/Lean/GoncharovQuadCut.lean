import GoncharovFormalDepth

/-!
# Full cobrackets of a quadrilateral and a classical trilogarithm

Every cyclic pivot contributes a pair of cuts. Rotating the triangular
factors groups these eight terms by the four omitted vertices. Coincident
vertices are allowed, with logarithm zero for a vanishing difference.
-/
noncomputable section
open Finset
open scoped TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3200

section General
variable (F : Type*) [Field F]

def w (L : Full.G F) (T : Space (W F)) : Full.Square (W F) :=
  Full.wedge (0,L) (T,0)

theorem w_sub (L K : Full.G F) (T : Space (W F)) :
    w F (L-K) T = w F L T - w F K T := by
  have e : ((0,L-K) : Full.V (W F)) = (0,L) - (0,K) := Prod.ext (sub_zero _).symm rfl
  simp only [w,e,Full.wedge,TensorProduct.sub_tmul,TensorProduct.tmul_sub]
  abel

theorem w_sub_right (L : Full.G F) (T U : Space (W F)) :
    w F L (T-U) = w F L T - w F L U := by
  have e : ((T-U,0) : Full.V (W F)) = (T,0) - (U,0) := Prod.ext rfl (sub_zero _).symm
  simp only [w,e,Full.wedge,TensorProduct.sub_tmul,TensorProduct.tmul_sub]
  abel

private theorem row_quad (a b c d : F) :
    Full.row (W F) [a,b,c,d] =
    w F (Full.log (b-a)) (cor (W F) [a,c,d]) -
    w F (Full.log (d-a)) (cor (W F) [a,b,c]) := by
  change (∑ i ∈ Icc 1 2, Full.term (W F) [a,b,c,d] i) = _
  rw [show Icc 1 (2:ℕ) = {1,2} by decide,sum_insert (by decide),sum_singleton]
  change Full.wedge (Full.fullCor (W F) [a,b]) (Full.fullCor (W F) [a,c,d]) +
    Full.wedge (Full.fullCor (W F) [a,b,c]) (Full.fullCor (W F) [a,d]) = _
  rw [Full.fullCor_pair _ (Arel_le_W F),Full.fullCor_pair _ (Arel_le_W F)]
  change Full.wedge (0,Full.log (b-a)) (cor (W F) [a,c,d],0) +
    Full.wedge (cor (W F) [a,b,c],0) (0,Full.log (d-a)) = _
  simp only [w,Full.wedge]
  abel

private theorem tri_rotate (a b c : F) :
    cor (W F) [b,c,a] = cor (W F) [a,b,c] := by
  have h := cyclic (W F) ((basic_le_Arel F).trans (Arel_le_W F)) [a,b,c] 1
  rw [List.rotate_cons_succ,List.rotate_zero] at h
  exact h

variable [Infinite F]

theorem quad_cut (a b c d : F) :
    Full.descend (W F) (fullCompatible F) (cor (W F) [a,b,c,d]) =
    w F (Full.log (a-d) - Full.log (b-a)) (cor (W F) [b,c,d]) +
    w F (Full.log (b-a) - Full.log (c-b)) (cor (W F) [a,c,d]) +
    w F (Full.log (c-b) - Full.log (d-c)) (cor (W F) [a,b,d]) +
    w F (Full.log (d-c) - Full.log (d-a)) (cor (W F) [a,b,c]) := by
  rw [Full.descend_cor]
  change (∑ j ∈ range 4, Full.row (W F) ([a,b,c,d].rotate j)) = _
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
  simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append]
  simp only [row_quad,w_sub]
  rw [tri_rotate F a b d,← tri_rotate F c a b,tri_rotate F a c d,
    ← tri_rotate F d b c,← tri_rotate F d a b,
    Full.log_symm a b,Full.log_symm b c,Full.log_symm c d]
  abel

theorem fullCut_poly_three (x : F) (hx : x ≠ 0) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly 3 x) =
      - w F (Full.log x) ((formal F).poly 2 x) := by
  change Full.descend (W F) (fullCompatible F) (-cor (W F) [1,0,0,x]) =
    -w F (Full.log x) (-cor (W F) [1,0,x])
  rw [map_neg,Full.descend_cor]
  have he := Full.cut_step (W F) (Arel_le_W F) 0 (Units.mk0 x hx)
  change Full.cut (W F) [1,0,0,x] =
    Full.wedge (cor (W F) [1,0,x],0) (0,Full.log x) at he
  have en : ((-cor (W F) [1,0,x],0) : Full.V (W F)) = -(cor (W F) [1,0,x],0) :=
    Prod.ext rfl neg_zero.symm
  simp only [he,w,en,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  abel

end General

variable (F : Type) [Field F] [NumberField F]

theorem fullCut_quad (a b c d : F) :
    fullCut F (cor (W F) [a,b,c,d]) =
    w F (Full.log (a-d) - Full.log (b-a)) (cor (W F) [b,c,d]) +
    w F (Full.log (b-a) - Full.log (c-b)) (cor (W F) [a,c,d]) +
    w F (Full.log (c-b) - Full.log (d-c)) (cor (W F) [a,b,d]) +
    w F (Full.log (d-c) - Full.log (d-a)) (cor (W F) [a,b,c]) :=
  quad_cut F a b c d

theorem fullCut_three (x : F) (hx : x ≠ 0) :
    fullCut F ((formal F).poly 3 x) = -w F (Full.log x) ((formal F).poly 2 x) :=
  fullCut_poly_three F x hx

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.quad_cut
#print axioms GoncharovCut.Presentation.Spec.fullCut_poly_three
#print axioms GoncharovCut.Presentation.Spec.fullCut_quad
#print axioms GoncharovCut.Presentation.Spec.fullCut_three
