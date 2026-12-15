import GoncharovFullCut
import GoncharovCutRotate

/-!
# The full cyclic cut of the classical symbol

A length-two child can contribute with just one marked vertex. Longer
children require two. For a classical word of weight at least three this
leaves two possible cuts, one of which contains the vanishing pair [1,0].
The remaining pair reads the logarithm of x. Weight two is the triangle.
-/
noncomputable section
open Finset
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

variable {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

include ha in
theorem cut_two (x : F) :
    cut W [1,0,x] = wedge (0,log (1-x)) (0,log x) := by
  rw [triangle W ha,fullCor_pair W ha,fullCor_pair W ha,fullCor_pair W ha,
    log_symm x 1]
  simp [wedge,show ((0,0) : V W) = 0 from rfl]

include ha in
private theorem marked (e : ℕ → Fˣ) (L : List Vertex) (h : fullCor W (readList e L) ≠ 0) :
    1 ≤ nz L ∧ (3 ≤ L.length → 2 ≤ nz L) := by
  by_cases hn : 2 ≤ nz L
  · omega
  have hc := sparse W ((basic_le_Arel F).trans ha) e L (by omega)
  have hl : line (readList e L) ≠ 0 := by
    intro hz
    exact h (Prod.ext hc hz)
  have he : L.length = 2 := by
    by_contra hne
    exact hl (line_ne _ (by simpa only [readList,List.length_map] using hne))
  refine ⟨?_,by omega⟩
  match L with
  | [] | [_] | _::_::_::_ => simp at he
  | [a,b] =>
    cases a <;> cases b <;> simp [nz,readList,line,label] at hl ⊢

private def entry (e : ℕ → Fˣ) (m j a : ℕ) : Square W :=
  wedge (fullCor W (readList e (left (block 0 1 (m+3)) j a)))
    (fullCor W (readList e (right (block 0 1 (m+3)) j a)))

include ha in
private theorem entry_support (e : ℕ → Fˣ) (m j a : ℕ) (hj : j < m+4)
    (ha' : a ∈ Icc 1 (m+2)) (hh : entry W e m j a ≠ 0) :
    (j = 0 ∧ a = m+2) ∨ (j = 1 ∧ a = 1) := by
  have hl := marked W ha e (left (block 0 1 (m+3)) j a)
    (fun h => hh (by simp [entry,h,wedge]))
  have hr := marked W ha e (right (block 0 1 (m+3)) j a)
    (fun h => hh (by simp [entry,h,wedge]))
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha'
  have hs := nz_total (block 0 1 (m+3)) j a
  rw [nz_block] at hs
  have hl' : (left (block 0 1 (m+3)) j a).length = a+1 := by
    rw [left,List.length_take,List.length_rotate,block_length _ _ _ (by omega)]
    omega
  have hr' : (right (block 0 1 (m+3)) j a).length = m+4-a := by
    rw [right,List.length_append,List.length_take,List.length_drop,List.length_rotate,
      block_length _ _ _ (by omega)]
    omega
  by_cases h : a = 1
  · subst a
    exact Or.inr ⟨surviving_of_lt 0 0 1 1 (m+2) j (by omega) (by omega) (by omega)
      (by rw [show 1+(m+2) = m+3 by omega]; exact hl.1)
      (by rw [show 1+(m+2) = m+3 by omega]; exact hr.2 (by omega)),rfl⟩
  · have he : a = m+2 := by omega
    subst a
    exact Or.inl ⟨surviving_of_lt 0 1 0 (m+2) 1 j (by omega) (by omega) (by omega)
      (hl.2 (by omega)) hr.1,rfl⟩

private def edges (x : Fˣ) : ℕ → Fˣ
  | 0 => x
  | _+1 => 1

private theorem classical_block (x : Fˣ) (m : ℕ) :
    readList (edges x) (block 0 1 (m+1)) = (x:F) :: 1 :: List.replicate m 0 := by
  simp [readList,block,List.range_succ,label,edges]

include ha in
private theorem entry_last (m : ℕ) (x : Fˣ) :
    entry W (edges x) m 0 (m+2) =
      wedge (cor W (1 :: (List.replicate (m+1) 0 ++ [(x:F)])),0) (0,log (x:F)) := by
  have hR := right_block 0 1 (m+3) 0 (m+2) (by omega) (by omega) (by omega) (by omega)
  have hC := fullCor_rotate W ha
    (readList (edges x) (right (block 0 1 (m+3)) 0 (m+2))) (m+3-(m+2)-0+1)
  rw [readList,← List.map_rotate,hR,show m+3-(m+2) = 1 by omega] at hC
  change fullCor W [(x:F),0] = _ at hC
  rw [fullCor_pair W ha,zero_sub,log_neg] at hC
  change (0,log (x:F)) = fullCor W
    (readList (edges x) (right (block 0 1 (m+3)) 0 (m+2))) at hC
  have hL := left_block 0 1 (m+3) 0 (m+2) (by omega) (by omega) (by omega) (by omega)
  rw [entry,hL,← hC,classical_block x (m+1)]
  have hrot := fullCor_rotate W ha ((x:F) :: 1 :: List.replicate (m+1) 0) 1
  rw [List.rotate_cons_succ,List.rotate_zero,List.cons_append] at hrot
  rw [← hrot]
  congr 1
  exact Prod.ext rfl (line_ne _ (by simp))

include ha in
private theorem entry_unit (m : ℕ) (x : Fˣ) : entry W (edges x) m 1 1 = 0 := by
  rw [entry,left_block _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have h : readList (edges x) (block (0+1) (1-1) 1) = [1,0] := rfl
  rw [h,fullCor_pair W ha]
  simp [wedge,show ((0,0) : V W) = 0 from rfl]

include ha in
theorem cut_step (m : ℕ) (x : Fˣ) :
    cut W (1 :: (List.replicate (m+2) 0 ++ [(x:F)])) =
      wedge (cor W (1 :: (List.replicate (m+1) 0 ++ [(x:F)])),0) (0,log (x:F)) := by
  have hrot := cut_rotate W ((x:F) :: 1 :: List.replicate (m+2) 0) 1
  rw [List.rotate_cons_succ,List.rotate_zero,List.cons_append] at hrot
  rw [hrot,← classical_block,cut_eq]
  simp only [readList,List.length_map,block_length 0 1 (m+3) (by omega),first_map,second_map]
  change (∑ j ∈ range (m+4), ∑ a ∈ Icc 1 (m+2), entry W (edges x) m j a) = _
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (m+2) (mem_Icc.mpr (by omega))]
    · exact entry_last W ha m x
    · intro a ha' hne
      by_contra h
      have hs := entry_support W ha (edges x) m 0 a (by omega) ha' h
      omega
  · intro j hj hne
    refine sum_eq_zero fun a ha' => ?_
    by_contra h
    rcases entry_support W ha (edges x) m j a (mem_range.mp hj) ha' h with h₀|⟨rfl,rfl⟩
    · exact hne h₀.1
    · exact h (entry_unit W ha m x)

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.cut_two
#print axioms GoncharovCut.Presentation.Full.cut_step
