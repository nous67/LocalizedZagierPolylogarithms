import GoncharovCyclic
import GoncharovCyclicLinear

/-!
# Reindexing ordered arcs
Every occurrence of a repeated vertex is counted at its own position.
The split points may be at either end of the list.
-/
namespace CyclicSum
variable {X : Type*}

theorem split_assoc (L : List X) (f : List X → List X → List X → ℚ) :
    split L (fun u v => split u (fun a b => f a b v)) =
    split L (fun a w => split w (fun b v => f a b v)) := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    simp only [split]
    rw [split_add, ih (fun a b v => f (x::a) b v), add_assoc]

theorem split_mark (L : List X) (f : List X → X → List X → List X → ℚ) :
    split L (fun u v => mark u (fun a y b => f a y b v)) =
    mark L (fun a y w => split w (fun b v => f a y b v)) := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    simp only [split, mark, zero_add]
    rw [split_add, ih (fun a y b v => f (x::a) y b v)]

theorem mark_split (L : List X) (f : List X → List X → X → List X → ℚ) :
    split L (fun u v => mark v (fun a y b => f u a y b)) =
    mark L (fun w y b => split w (fun u a => f u a y b)) := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    simp only [split, mark]
    rw [mark_add, ih (fun u a y b => f (x::u) a y b), add_assoc]

theorem split_middle (A B : List X) (x : X) (f : List X → List X → ℚ) :
    split (A ++ x::B) f =
    split A (fun a b => f a (b ++ x::B)) + split B (fun c d => f (A ++ x::c) d) := by
  induction A generalizing f with
  | nil => rfl
  | cons y A ih =>
    simp only [List.cons_append, split]
    rw [ih (fun a b => f (y::a) b), add_assoc]

end CyclicSum

#print axioms CyclicSum.split_assoc
#print axioms CyclicSum.split_mark
#print axioms CyclicSum.mark_split
#print axioms CyclicSum.split_middle
