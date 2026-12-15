import Mathlib

/-! Ordered cuts and labelled positions counted with multiplicity. -/
namespace CyclicSum
variable {X : Type*}

def split : List X → (List X → List X → ℚ) → ℚ
  | [], f => f [] []
  | x::xs, f => f [] (x::xs) + split xs (fun a b => f (x::a) b)

def mark : List X → (List X → X → List X → ℚ) → ℚ
  | [], _ => 0
  | x::xs, f => f [] x xs + mark xs (fun a y b => f (x::a) y b)

def root (L : List X) (f : X → List X → ℚ) :=
  mark L (fun a x b => f x (b++a))

def part (L : List X) (f : List X → List X → ℚ) :=
  root L (fun x w => split w (fun a b => f (x::a) (x::b)))

abbrev Tri (X : Type*) := List X → List X → List X → ℚ

def nest (L : List X) (T : Tri X) :=
  part L (fun a b => part a (fun c d => T c d b) - part b (fun c d => T c d a))

structure Alt (T : Tri X) : Prop where
  swap : ∀ a b c, T a b c = -T b a c
  cycle : ∀ a b c, T a b c = T b c a
  rot : ∀ a b c d, T (a++b) c d = T (b++a) c d

end CyclicSum
