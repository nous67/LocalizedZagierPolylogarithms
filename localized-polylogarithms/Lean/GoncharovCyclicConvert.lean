import GoncharovCyclic
import GoncharovCutJacobi

/-! # Equivalence of the two enumerations of oriented cuts

An indexed root is counted once at each labelled position, even when
several rotations of the input word agree. At a given root the recursive
splits include both endpoints. The short-word hypotheses remove precisely
the terms excluded by the bounds in the presentation. -/

namespace CyclicSum
open Finset GoncharovCut.Presentation
variable {X : Type*}

theorem split_range (L : List X) (f : List X → List X → ℚ) :
    split L f = ∑ r ∈ range (L.length+1), f (L.take r) (L.drop r) := by
  induction L generalizing f with
  | nil => simp [split]
  | cons x xs ih =>
    rw [split, List.length_cons, sum_range_succ', ih, add_comm]
    simp

/-- The auxiliary suffix records the prefix already visited by the recursion. -/
theorem mark_rotate (L A : List X) (g : List X → ℚ) :
    mark L (fun a x b => g (x :: (b ++ A ++ a))) =
      ∑ j ∈ range L.length, g ((L ++ A).rotate j) := by
  induction L generalizing A with
  | nil => simp [mark]
  | cons x xs ih =>
    rw [mark, List.length_cons, sum_range_succ', add_comm]
    simpa only [List.cons_append, List.rotate_cons_succ, List.rotate_zero,
      List.append_nil, List.append_assoc, List.singleton_append] using
        congrArg (fun y => y + g (x :: (xs ++ A))) (ih (A ++ [x]))

private def indexed (f : List X → List X → ℚ) (w : List X) : ℚ :=
  ∑ r ∈ range w.length, f (w.take (r+1)) (w.take 1 ++ w.drop (r+1))

private theorem indexed_cons (f : List X → List X → ℚ) (x : X) (w : List X) :
    indexed f (x::w) = split w (fun a b => f (x::a) (x::b)) := by
  rw [indexed, split_range]
  simp

theorem part_range (L : List X) (f : List X → List X → ℚ) :
    part L f =
      ∑ j ∈ range L.length, ∑ r ∈ range L.length, f (first L j r) (second L j r) := by
  have h := mark_rotate L [] (indexed f)
  simp only [List.append_nil, indexed_cons] at h
  rw [part, root, h]
  simp only [indexed, first, second, List.length_rotate]

theorem convertBracket (a b : List X → ℚ)
    (za : ∀ L, L.length < 3 → a L = 0) (zb : ∀ L, L.length < 3 → b L = 0)
    (L : List X) :
    cutBracket a b L = part L (fun c d => a c * b d - a d * b c) := by
  rw [cutBracket, part_range]
  refine sum_congr rfl fun j _ => sum_subset ?_ ?_
  · intro r hr
    rw [mem_Icc] at hr
    rw [mem_range]
    omega
  · intro r hr hn
    rw [mem_range] at hr
    rw [mem_Icc] at hn
    by_cases hs : r < 2
    · have h : (first L j r).length < 3 := by
        simp only [first, List.length_take, List.length_rotate]
        omega
      rw [za _ h, zb _ h, zero_mul, mul_zero, sub_zero]
    · have h : (second L j r).length < 3 := by
        simp only [second, List.length_append, List.length_take, List.length_drop,
          List.length_rotate]
        omega
      rw [za _ h, zb _ h, zero_mul, mul_zero, sub_zero]

end CyclicSum
#print axioms CyclicSum.part_range
#print axioms CyclicSum.convertBracket
