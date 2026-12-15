import GoncharovCyclic
namespace CyclicSum
variable {X : Type*}

theorem split_add (L : List X) (f g : List X → List X → ℚ) :
    split L (fun a b => f a b + g a b) = split L f + split L g := by
  induction L generalizing f g with
  | nil => simp [split]
  | cons x l ih =>
    simp only [split]
    rw [ih]
    ring

theorem split_sub (L : List X) (f g : List X → List X → ℚ) :
    split L (fun a b => f a b - g a b) = split L f - split L g := by
  induction L generalizing f g with
  | nil => simp [split]
  | cons x l ih =>
    simp only [split]
    rw [ih]
    ring

theorem split_mul (L : List X) (f : List X → List X → ℚ) (r : ℚ) :
    split L (fun a b => f a b * r) = split L f * r := by
  induction L generalizing f with
  | nil => simp [split]
  | cons x l ih =>
    simp only [split]
    rw [ih]
    ring

theorem mark_add (L : List X) (f g : List X → X → List X → ℚ) :
    mark L (fun a x b => f a x b + g a x b) = mark L f + mark L g := by
  induction L generalizing f g with
  | nil => simp [mark]
  | cons x l ih =>
    simp only [mark]
    rw [ih]
    ring

theorem mark_sub (L : List X) (f g : List X → X → List X → ℚ) :
    mark L (fun a x b => f a x b - g a x b) = mark L f - mark L g := by
  induction L generalizing f g with
  | nil => simp [mark]
  | cons x l ih =>
    simp only [mark]
    rw [ih]
    ring

theorem mark_mul (L : List X) (f : List X → X → List X → ℚ) (r : ℚ) :
    mark L (fun a x b => f a x b * r) = mark L f * r := by
  induction L generalizing f with
  | nil => simp [mark]
  | cons x l ih =>
    simp only [mark]
    rw [ih]
    ring

theorem root_add (L : List X) (f g : X → List X → ℚ) :
    root L (fun x b => f x b + g x b) = root L f + root L g := by
  simp only [root,mark_add]

theorem root_sub (L : List X) (f g : X → List X → ℚ) :
    root L (fun x b => f x b - g x b) = root L f - root L g := by
  simp only [root,mark_sub]

theorem root_mul (L : List X) (f : X → List X → ℚ) (r : ℚ) :
    root L (fun x b => f x b * r) = root L f * r := by
  simp only [root,mark_mul]

theorem part_add (L : List X) (f g : List X → List X → ℚ) :
    part L (fun a b => f a b + g a b) = part L f + part L g := by
  simp only [part,split_add,root_add]

theorem part_sub (L : List X) (f g : List X → List X → ℚ) :
    part L (fun a b => f a b - g a b) = part L f - part L g := by
  simp only [part,split_sub,root_sub]

theorem part_mul (L : List X) (f : List X → List X → ℚ) (r : ℚ) :
    part L (fun a b => f a b * r) = part L f * r := by
  simp only [part,split_mul,root_mul]
end CyclicSum

