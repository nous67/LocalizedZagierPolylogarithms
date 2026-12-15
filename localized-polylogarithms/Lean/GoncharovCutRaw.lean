import GoncharovCutTree
import GoncharovCutCount
import GoncharovCutRotate

/-!
# Evaluating homogeneous bracket tests by all cyclic cuts

The algorithm sums over every base position and every split with both
weights at least two. The depth bound and the fact that only one cut
per orientation can survive on a block will be theorems, not pruning
assumptions. At leaves we use the vanishing with fewer than two nonzero
positions and homogeneous projection.
-/
noncomputable section
open Finset
namespace GoncharovCut
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {I A : Type*}
abbrev Score := List Vertex → ℚ

def oriented (f g : Score) (L : List Vertex) : ℚ :=
  ∑ j ∈ range L.length, ∑ a ∈ Icc 2 (L.length-3),
    f (left L j a) * g (right L j a)

theorem oriented_rotate_one (f g : Score) (L : List Vertex) :
    oriented f g (L.rotate 1) = oriented f g L := by
  let h : ℕ → ℚ := fun j => ∑ a ∈ Icc 2 (L.length-3),
    f (left L j a) * g (right L j a)
  have h0 : h L.length = h 0 := by simp only [h,left,right,List.rotate_length,List.rotate_zero]
  have he : (∑ j ∈ range L.length, h (j+1)) = ∑ j ∈ range L.length, h j := by
    refine add_right_cancel (b := h 0) ?_
    calc
      _ = ∑ j ∈ range (L.length+1), h j := (sum_range_succ' _ _).symm
      _ = _ := by rw [sum_range_succ,h0]
  simpa only [oriented,h,left,right,List.length_rotate,List.rotate_rotate, Nat.add_comm 1] using he

theorem oriented_rotate (f g : Score) (L : List Vertex) (j : ℕ) :
    oriented f g (L.rotate j) = oriented f g L := by
  induction j with
  | zero => simp
  | succ j ih => rw [← List.rotate_rotate,oriented_rotate_one,ih]

variable (wt : I → ℕ) (D : I → A → Score)

/-- Here C is the pairing on Cor itself. W in the manuscript is minus Cor. -/
def C : Tree I A → Score
  | .leaf i a => fun L => if L.length = wt i+1 ∧ 2 ≤ nz L then D i a L else 0
  | .node l r => fun L =>
    oriented (C l) (C r) L - oriented (C r) (C l) L

theorem C_rotate (hc : ∀ i a L j, D i a (L.rotate j) = D i a L)
    (t : Tree I A) (L : List Vertex) (j : ℕ) :
    C wt D t (L.rotate j) = C wt D t L := by
  cases t with
  | leaf i a =>
    have hn : nz (L.rotate j) = nz L := ((L.rotate_perm j).filter Option.isSome).length_eq
    simp only [C,List.length_rotate,hn,hc]
  | node l r => simp only [C,oriented_rotate]

def Homogeneous (f : Score) (p a : ℕ) : Prop :=
  ∀ L, f L ≠ 0 → L.length = a+1 ∧ p+1 ≤ nz L

theorem left_length (L : List Vertex) (j a : ℕ) (h : a+1 ≤ L.length) :
    (left L j a).length = a+1 := by
  rw [left,List.length_take,List.length_rotate,min_eq_left h]

theorem right_length (L : List Vertex) (j a : ℕ) (h : a+1 ≤ L.length) :
    (right L j a).length = L.length - a := by
  rw [right,List.length_append,List.length_take,List.length_drop,List.length_rotate]
  omega

theorem oriented_homogeneous {f g : Score} {p q a b : ℕ}
    (hf : Homogeneous f p a) (hg : Homogeneous g q b) :
    Homogeneous (oriented f g) (p+q) (a+b) := by
  intro L h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i,hi,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have h₁ := hf _ (left_ne_zero_of_mul hm)
  have h₂ := hg _ (right_ne_zero_of_mul hm)
  have hn := nz_total L j i
  have hi' := Finset.mem_Icc.mp hi
  have hi'' : i+1 ≤ L.length := by omega
  rw [left_length L j i hi''] at h₁
  rw [right_length L j i hi''] at h₂
  constructor <;> omega

theorem homogeneous (t : Tree I A) : Homogeneous (C wt D t) t.size (t.mass wt) := by
  induction t with
  | leaf i a =>
    intro L h
    simp only [C] at h
    by_cases hh : L.length = wt i+1 ∧ 2 ≤ nz L
    · exact hh
    · simp [hh] at h
  | node l r hl hr =>
    intro L h
    simp only [C,Tree.size,Tree.mass] at h ⊢
    by_cases hh : oriented (C wt D l) (C wt D r) L = 0
    · rw [Nat.add_comm l.size,Nat.add_comm (l.mass wt)]
      exact oriented_homogeneous hr hl L (fun hh' => h (by rw [hh,hh',sub_zero]))
    · exact oriented_homogeneous hl hr L hh

theorem depth_zero (t : Tree I A) (L : List Vertex) (h : nz L ≤ t.size) : C wt D t L = 0 := by
  by_contra hn
  have hz := (homogeneous wt D t L hn).2
  omega

end GoncharovCut
#print axioms GoncharovCut.C_rotate
#print axioms GoncharovCut.homogeneous
#print axioms GoncharovCut.depth_zero
