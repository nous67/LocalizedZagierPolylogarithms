import GoncharovFullCut

/-!
# Cancellation of the new logarithms under scaling

Pair the first cut at a vertex with the last cut at the next vertex.
When the two vertices agree their omitted lists are cyclically equivalent,
so the edge term vanishes. Otherwise the new logarithm multiplies the
difference of the two omissions. Summing around the circle telescopes.
-/
noncomputable section
open Finset
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

variable {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

def middle (L : List F) : Square W := ∑ a ∈ Icc 2 (L.length-3), term W L a
def lastTerm (L : List F) : Square W := term W L (L.length-2)
def edge (L : List F) : Square W := term W L 1 + lastTerm W (L.rotate 1)

theorem row_split (L : List F) (h : 4 ≤ L.length) :
    row W L = middle W L + (term W L 1 + lastTerm W L) := by
  have e : Icc 1 (L.length-2) =
      insert 1 (insert (L.length-2) (Icc 2 (L.length-3))) := by
    ext a
    simp only [mem_Icc,mem_insert]
    omega
  rw [row,e,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega),middle,lastTerm]
  abel

theorem cut_decompose (L : List F) (h : 4 ≤ L.length) :
    cut W L = ∑ j ∈ range L.length, (middle W (L.rotate j) + edge W (L.rotate j)) := by
  refine Eq.trans (sum_congr rfl (fun j _ => row_split W (L.rotate j)
    (by rwa [List.length_rotate]))) ?_
  simp only [edge,sum_add_distrib]
  rw [rotate_shift L (lastTerm W)]

include ha in
theorem middle_scale (c : Fˣ) (L : List F) :
    middle W (L.map (fun x => (c:F)*x)) = middle W L := by
  rw [middle,middle,List.length_map]
  refine sum_congr rfl fun a ha' => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha'
  have hl : 3 ≤ (L.take (a+1)).length := by rw [List.length_take]; omega
  have hr : 3 ≤ (L.take 1 ++ L.drop (a+1)).length := by
    rw [List.length_append,List.length_take,List.length_drop]
    omega
  rw [term,term,← List.map_take,← List.map_take,← List.map_drop,← List.map_append,
    fullCor_scale W ha c _ hl,fullCor_scale W ha c _ hr]

theorem last_rotated (x y : F) (L : List F) :
    lastTerm W ((x::y::L).rotate 1) =
      wedge (fullCor W (y::L)) (fullCor W [y,x]) := by
  rw [List.rotate_cons_succ,List.rotate_zero,lastTerm,term]
  have he : ((y::L) ++ [x]).length - 2 + 1 = (y::L).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rw [he,List.take_left,List.drop_left]
  rfl

include ha in
theorem edge_eq (x y : F) (L : List F) :
    edge W (x::y::L) =
      wedge (fullCor W [x,y]) (fullCor W (x::L) - fullCor W (y::L)) := by
  rw [edge,last_rotated,fullCor_symm W ha y x]
  change wedge (fullCor W [x,y]) (fullCor W (x::L)) + _ = _
  simp only [wedge,TensorProduct.tmul_sub,TensorProduct.sub_tmul]
  abel

def correction (c : Fˣ) (L : List F) : Square W :=
  wedge (0,log (c:F)) (fullCor W L.tail)

include ha in
theorem edge_scale (c : Fˣ) (L : List F) (h : 4 ≤ L.length) :
    edge W (L.map (fun x => (c:F)*x)) =
      edge W L + (correction W c (L.rotate 1) - correction W c L) := by
  match L with
  | [] | [_] => simp at h
  | x::y::T =>
    have hx : 3 ≤ (x::T).length := by simp only [List.length_cons] at h ⊢; omega
    have hy : 3 ≤ (y::T).length := by simp only [List.length_cons] at h ⊢; omega
    have rot : fullCor W ((x::y::T).rotate 1).tail = fullCor W (x::T) := by
      simpa only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.tail_cons] using
        fullCor_rotate W ha (x::T) 1
    have he (z : F) (hz : 3 ≤ (z::T).length) :
        fullCor W ((c:F)*z :: T.map (fun u => (c:F)*u)) = fullCor W (z::T) :=
      fullCor_scale W ha c _ hz
    rw [List.map_cons,List.map_cons,edge_eq W ha,edge_eq W ha,
      he x hx,he y hy,correction,correction,rot,List.tail_cons]
    by_cases hxy : x = y
    · subst y
      simp [wedge]
    · rw [fullCor_scale_pair W ha c x y hxy]
      simp only [wedge,TensorProduct.tmul_sub,TensorProduct.sub_tmul,
        TensorProduct.tmul_add,TensorProduct.add_tmul]
      abel

include ha in
theorem cut_scale_long (c : Fˣ) (L : List F) (h : 4 ≤ L.length) :
    cut W (L.map (fun x => (c:F)*x)) = cut W L := by
  rw [cut_decompose W _ (by rwa [List.length_map]),cut_decompose W L h,List.length_map]
  have he (j : ℕ) :
      middle W ((L.map (fun x => (c:F)*x)).rotate j) +
        edge W ((L.map (fun x => (c:F)*x)).rotate j) =
      middle W (L.rotate j) + (edge W (L.rotate j) +
        (correction W c ((L.rotate j).rotate 1) - correction W c (L.rotate j))) := by
    rw [← List.map_rotate,middle_scale W ha,edge_scale W ha _ _ (by rwa [List.length_rotate])]
  simp only [he,sum_add_distrib,sum_sub_distrib,rotate_shift L (correction W c),
    sub_self,add_zero]

include ha in
theorem cut_scale (c : Fˣ) (L : List F) :
    cut W (L.map (fun x => (c:F)*x)) = cut W L := by
  by_cases h : L.length ≤ 2
  · rw [cut_low W _ (by rwa [List.length_map]),cut_low W L h]
  by_cases hl : 4 ≤ L.length
  · exact cut_scale_long W ha c L hl
  match L with
  | [x,y,z] => exact triangle_scale W ha c x y z
  | [] | [_] | [_,_] | _::_::_::_::_ => simp only [List.length_cons,List.length_nil] at *; omega

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.cut_decompose
#print axioms GoncharovCut.Presentation.Full.edge_eq
#print axioms GoncharovCut.Presentation.Full.edge_scale
#print axioms GoncharovCut.Presentation.Full.cut_scale
