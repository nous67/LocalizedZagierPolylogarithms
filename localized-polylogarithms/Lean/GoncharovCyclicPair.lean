import GoncharovCyclic
import GoncharovCyclicLinear

/-!
# Exchange the two marked positions in a cyclic sum

The two positions are distinct, but their labels may coincide. In the
underlying linear order either position can come first. Interchanging the
two orders exchanges the two complementary intervening lists as well.
-/
namespace CyclicSum
variable {X : Type*}

theorem mark_append (L M : List X) (f : List X → X → List X → ℚ) :
    mark (L++M) f = mark L (fun a y b => f a y (b++M)) +
      mark M (fun a y b => f (L++a) y b) := by
  induction L generalizing f with
  | nil => simp [mark]
  | cons x L ih =>
    simp only [List.cons_append,mark,ih,add_assoc]

theorem mark_mark (L : List X) (H : List X → X → List X → X → List X → ℚ) :
    mark L (fun U x V => mark U (fun A y B => H A y B x V)) =
      mark L (fun A y W => mark W (fun B x V => H A y B x V)) := by
  induction L generalizing H with
  | nil => rfl
  | cons z L ih =>
    simp only [mark,zero_add]
    rw [mark_add]
    exact congrArg (mark L (fun B x V => H [] z B x V) + ·)
      (ih (fun A y B x V => H (z::A) y B x V))

theorem root_pair_decomp (L : List X) (f : X → List X → X → List X → ℚ) :
    root L (fun x w => mark w (fun a y b => f x a y b)) =
      mark L (fun U x V => mark V (fun a y b => f x a y (b++U))) +
      mark L (fun U x V => mark V (fun a y b => f y (b++U) x a)) := by
  simp only [root,mark_append]
  rw [mark_add]
  exact congrArg (mark L (fun U x V => mark V (fun a y b => f x a y (b++U))) + ·)
    (mark_mark L (fun A y B x V => f x (V++A) y B))

theorem root_pair (L : List X) (f : X → List X → X → List X → ℚ) :
    root L (fun x w => mark w (fun a y b => f x a y b)) =
      root L (fun x w => mark w (fun a y b => f y b x a)) := by
  rw [root_pair_decomp L f,root_pair_decomp L (fun x a y b => f y b x a),add_comm]

end CyclicSum

#print axioms CyclicSum.mark_append
#print axioms CyclicSum.mark_mark
#print axioms CyclicSum.root_pair
