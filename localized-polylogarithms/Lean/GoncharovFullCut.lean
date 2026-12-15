import GoncharovFullBasic

/-!
# The full antisymmetric cyclic cut

A pivot cuts a cyclically ordered list into two words sharing that pivot.
Terms with either child of length two are included. In weight two the
triangle formula treats coincident vertices separately from the general
case, where the three logarithms all shift by the same constant.
-/
noncomputable section
open Finset
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

def wedge {U : Type*} [AddCommGroup U] [Module ℚ U] (a b : U) : U ⊗[ℚ] U :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

variable {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

abbrev Square := V W ⊗[ℚ] V W

def term (L : List F) (a : ℕ) : Square W :=
  wedge (fullCor W (L.take (a+1))) (fullCor W (L.take 1 ++ L.drop (a+1)))

def row (L : List F) : Square W :=
  ∑ a ∈ Icc 1 (L.length-2), term W L a

def cut (L : List F) : Square W :=
  ∑ j ∈ range L.length, row W (L.rotate j)

theorem cut_eq (L : List F) :
    cut W L = ∑ j ∈ range L.length, ∑ a ∈ Icc 1 (L.length-2),
      wedge (fullCor W (first L j a)) (fullCor W (second L j a)) := by
  simp only [cut,row,term,List.length_rotate,first,second]

theorem cut_low (L : List F) (h : L.length ≤ 2) : cut W L = 0 := by
  rw [cut_eq]
  have h0 : Icc 1 (L.length-2) = ∅ := Icc_eq_empty_of_lt (by omega)
  simp [h0]

omit [Field F] in
theorem rotate_shift {U : Type*} [AddCommGroup U] (L : List F) (f : List F → U) :
    (∑ j ∈ range L.length, f ((L.rotate j).rotate 1)) =
      ∑ j ∈ range L.length, f (L.rotate j) := by
  let g := fun j => f (L.rotate j)
  simp only [List.rotate_rotate]
  change (∑ j ∈ range L.length, g (j+1)) = _
  have h : g L.length = g 0 := by simp [g]
  refine add_right_cancel (b := g 0) ?_
  rw [← sum_range_succ',sum_range_succ,h]

theorem cut_rotate (L : List F) (j : ℕ) : cut W (L.rotate j) = cut W L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih =>
    rw [← List.rotate_rotate]
    refine Eq.trans ?_ ih
    simpa only [cut,List.length_rotate,List.rotate_rotate,Nat.add_assoc,Nat.add_comm 1] using
      rotate_shift (L.rotate j) (row W)

include ha in
theorem cut_translate (t : F) (L : List F) :
    cut W (L.map (fun x => x+t)) = cut W L := by
  rw [cut_eq,cut_eq,List.length_map]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  rw [first_map,second_map,fullCor_shift W ha,fullCor_shift W ha]
  rfl

theorem row_three (x y z : F) :
    row W [x,y,z] = wedge (fullCor W [x,y]) (fullCor W [x,z]) := by
  change (∑ a ∈ Icc 1 1, term W [x,y,z] a) = _
  rw [Icc_self,sum_singleton]
  rfl

include ha in
theorem triangle (x y z : F) :
    cut W [x,y,z] =
      wedge (fullCor W [x,y]) (fullCor W [x,z]) +
      wedge (fullCor W [y,z]) (fullCor W [x,y]) +
      wedge (fullCor W [x,z]) (fullCor W [y,z]) := by
  change (∑ j ∈ range 3, row W ([x,y,z].rotate j)) = _
  rw [sum_range_succ,sum_range_succ,sum_range_one,List.rotate_zero,
    List.rotate_cons_succ,List.rotate_zero,List.rotate_cons_succ]
  change row W [x,y,z] + row W [y,z,x] + row W ([y,z,x].rotate 1) = _
  rw [List.rotate_cons_succ,List.rotate_zero]
  change row W [x,y,z] + row W [y,z,x] + row W [z,x,y] = _
  rw [row_three,row_three,row_three,fullCor_symm W ha y x,
    fullCor_symm W ha z x,fullCor_symm W ha z y]

include ha in
theorem triangle_repeat (x y z : F) (h : x = y ∨ x = z ∨ y = z) :
    cut W [x,y,z] = 0 := by
  rw [triangle W ha]
  rcases h with rfl|rfl|rfl
  · simp [wedge]
  · rw [fullCor_symm W ha y x]
    simp [wedge]
  · simp [wedge]

include ha in
theorem triangle_scale (c : Fˣ) (x y z : F) :
    cut W [(c:F)*x,(c:F)*y,(c:F)*z] = cut W [x,y,z] := by
  by_cases h : x = y ∨ x = z ∨ y = z
  · rw [triangle_repeat W ha x y z h]
    apply triangle_repeat W ha
    rcases h with rfl|rfl|rfl <;> simp
  push Not at h
  rw [triangle W ha,triangle W ha,
    fullCor_scale_pair W ha c _ _ h.1,fullCor_scale_pair W ha c _ _ h.2.1,
    fullCor_scale_pair W ha c _ _ h.2.2]
  simp only [wedge,TensorProduct.add_tmul,TensorProduct.tmul_add]
  abel

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.cut_eq
#print axioms GoncharovCut.Presentation.Full.cut_rotate
#print axioms GoncharovCut.Presentation.Full.triangle_scale
