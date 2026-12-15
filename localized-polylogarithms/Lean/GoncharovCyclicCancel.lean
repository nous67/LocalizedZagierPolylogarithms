import GoncharovCyclicArcs
import GoncharovCyclicPair
import GoncharovCyclicBracket

/-!
# Cancellation of all two-cut terms

When the two cuts have the same pivot, associativity of splitting and
cyclic permutation of the three outputs cancel both orders. Distinct
pivots give four kinds of terms. Swapping the two pivots pairs the first
kind with the fourth, and reverses the sign of the other two kinds.
All indices are occurrences, so repeated vertex values are allowed.
-/
namespace CyclicSum
set_option maxHeartbeats 2300000
set_option maxRecDepth 2300
variable {X : Type*} (T : Tri X) (h : Alt T)

theorem split_neg (L : List X) (f : List X → List X → ℚ) :
    split L (fun a b => -f a b) = -split L f := by
  simpa using split_mul L f (-1)

theorem mark_neg (L : List X) (f : List X → X → List X → ℚ) :
    mark L (fun a x b => -f a x b) = -mark L f := by
  simpa using mark_mul L f (-1)

theorem root_neg (L : List X) (f : X → List X → ℚ) :
    root L (fun x a => -f x a) = -root L f := by
  simpa using root_mul L f (-1)

theorem split_comm (A B : List X) (f : List X → List X → List X → List X → ℚ) :
    split A (fun a b => split B (fun c d => f a b c d)) =
      split B (fun c d => split A (fun a b => f a b c d)) := by
  induction A generalizing f with
  | nil => rfl
  | cons x A ih =>
    simp only [split]
    rw [split_add,ih (fun a b c d => f (x::a) b c d)]

def once (x : X) (a : List X) (y : X) (b v : List X) : ℚ :=
  split (b ++ x::a) (fun c d => T (y::c) (y::d) (x::v))

def across (x : X) (A : List X) (y : X) (B : List X) : ℚ :=
  split B (fun b v => once T x A y b v) - split A (fun u a => once T x a y B u)

theorem first_cut (x : X) (u v : List X) :
    part (x::u) (fun c d => T c d (x::v)) =
      split u (fun a b => T (x::a) (x::b) (x::v)) +
      mark u (fun a y b => once T x a y b v) := by
  simp only [part,root,mark,List.append_nil,once]

include h in
theorem same (x : X) (L : List X) :
    split L (fun u v => split u (fun a b => T (x::a) (x::b) (x::v))) =
      split L (fun u v => split v (fun a b => T (x::a) (x::b) (x::u))) := by
  rw [split_assoc L (fun a b v => T (x::a) (x::b) (x::v))]
  congr 1
  funext a w
  congr 1
  funext b v
  exact h.cycle _ _ _

include h in
theorem at_pivot (x : X) (L : List X) :
    split L (fun u v => part (x::u) (fun c d => T c d (x::v)) -
        part (x::v) (fun c d => T c d (x::u))) =
      mark L (fun a y b => across T x a y b) := by
  simp only [first_cut,split_sub,split_add,across,mark_sub]
  rw [same T h x L, split_mark L (fun a y b v => once T x a y b v),
    mark_split L (fun u a y b => once T x a y b u)]
  ring

def outer (x : X) (A : List X) (y : X) (B : List X) :=
  split B (fun d w => split w (fun e v => T (y::d) (y::(e++x::A)) (x::v)))

def inner (x : X) (A : List X) (y : X) (B : List X) :=
  split A (fun u w => split w (fun p q => T (y::(B++x::p)) (y::q) (x::u)))

def parallelArc (x : X) (A : List X) (y : X) (B : List X) :=
  split B (fun b v => split A (fun p q => T (y::(b++x::p)) (y::q) (x::v)))

def crossing (x : X) (A : List X) (y : X) (B : List X) :=
  split A (fun u a => split B (fun b v => T (y::b) (y::(v++x::a)) (x::u)))

theorem decompose (x : X) (A : List X) (y : X) (B : List X) :
    across T x A y B =
      (outer T x A y B + parallelArc T x A y B) - (crossing T x A y B + inner T x A y B) := by
  simp only [across,once,split_middle,split_add,outer,parallelArc,crossing,inner]
  rw [split_assoc B (fun d e v => T (y::d) (y::(e++x::A)) (x::v))]

include h

theorem turn (x : X) (a : List X) (y : X) (b c d : List X) :
    T (x::(a++y::b)) c d = T (y::(b++x::a)) c d :=
  h.rot (x::a) (y::b) c d

theorem opposite (x : X) (A : List X) (y : X) (B : List X) :
    outer T x A y B = inner T y B x A := by
  unfold outer inner
  congr 1
  funext d w
  congr 1
  funext e v
  rw [h.cycle (y::d),turn T h y e x A]

theorem flip_parallel (x : X) (A : List X) (y : X) (B : List X) :
    parallelArc T x A y B = -parallelArc T y B x A := by
  unfold parallelArc
  rw [split_comm B A (fun b v p q => T (y::(b++x::p)) (y::q) (x::v))]
  simp only [← split_neg]
  congr 1
  funext p q
  congr 1
  funext b v
  rw [turn T h y b x p,h.cycle _ (y::q) (x::v),h.swap (y::q) (x::v),
      h.cycle (x::v),h.cycle (y::q)]

theorem flip_crossing (x : X) (A : List X) (y : X) (B : List X) :
    crossing T x A y B = -crossing T y B x A := by
  unfold crossing
  rw [split_comm A B (fun u a b v => T (y::b) (y::(v++x::a)) (x::u))]
  simp only [← split_neg]
  congr 1
  funext b v
  congr 1
  funext u a
  rw [h.cycle (y::b),turn T h y v x a,h.swap _ (x::u)]

theorem across_swap (x : X) (A : List X) (y : X) (B : List X) :
    across T x A y B = -across T y B x A := by
  rw [decompose,decompose,opposite T h x A y B,opposite T h y B x A,
    flip_parallel T h x A y B,flip_crossing T h x A y B]
  ring

omit h in
theorem cancel (L : List X) (U : Tri X) (hu : Alt U) : nest L U = 0 := by
  have he : nest L U = root L (fun x w => mark w (fun a y b => across U x a y b)) := by
    unfold nest
    rw [part]
    exact congrArg (root L) (funext fun x => funext fun w => at_pivot U hu x w)
  have hh : nest L U = -nest L U := by
    rw [he]
    refine (root_pair L (across U)).trans ?_
    simp only [← root_neg,← mark_neg]
    congr 1
    funext x w
    congr 1
    funext a y b
    exact across_swap U hu y b x a
  linarith

end CyclicSum
namespace GoncharovCut.Presentation
theorem jacobi {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (hb : basic F ≤ W)
    (hc : Compatible W) : (coalgebra W hb hc).Jacobi :=
  jacobi_of_cancel W hb hc CyclicSum.cancel
end GoncharovCut.Presentation
#print axioms CyclicSum.cancel
#print axioms GoncharovCut.Presentation.jacobi
