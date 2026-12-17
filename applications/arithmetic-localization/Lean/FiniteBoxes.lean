import Mathlib

/-! On a finite support each nonempty box is determined by two
extremal witnesses per coordinate. This includes open and half-open
intervals and imposes no lattice alignment on the endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace ArithmeticLocalization.Assignment
variable {I U : Type} [Fintype I] [Fintype U]

abbrev Rect (I U : Type) := Option ((I → U) × (I → U))

def rectangle (g : U → I → ℝ) (r : Rect I U) : Finset U :=
  match r with
  | none => ∅
  | some (l,u) => univ.filter fun x => ∀ i, g (l i) i ≤ g x i ∧ g x i ≤ g (u i) i

def IsBox (g : U → I → ℝ) (s : Finset U) :=
  ∀ x : U, (∀ i, ∃ y ∈ s, ∃ z ∈ s, g y i ≤ g x i ∧ g x i ≤ g z i) → x ∈ s

theorem encode {g : U → I → ℝ} {s : Finset U} (h : IsBox g s) :
    ∃ r : Rect I U, rectangle g r = s := by
  rcases s.eq_empty_or_nonempty with h₀|hn
  · exact ⟨none,h₀.symm⟩
  choose l hl hmin using fun i => exists_min_image s (fun x => g x i) hn
  choose u hu hmax using fun i => exists_max_image s (fun x => g x i) hn
  refine ⟨some (l,u),?_⟩
  ext x
  simp only [rectangle,mem_filter,mem_univ,true_and]
  exact ⟨fun hx => h x (fun i => ⟨_,hl i,_,hu i,hx i⟩),
    fun hx i => ⟨hmin i _ hx,hmax i _ hx⟩⟩

theorem intervals (g : U → I → ℝ) (A : I → Set ℝ) (h : ∀ i, Set.OrdConnected (A i)) :
    IsBox g (univ.filter fun x => ∀ i, g x i ∈ A i) := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  obtain ⟨y,hy,z,hz,he⟩ := hx i
  exact (h i).out ((mem_filter.mp hy).2 i) ((mem_filter.mp hz).2 i) he

theorem rect_card (I U : Type) [Fintype I] [Fintype U] :
    Fintype.card (Rect I U) = (Fintype.card U ^ Fintype.card I)^2 + 1 := by
  simp only [Rect,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,sq]

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.encode
#print axioms ArithmeticLocalization.Assignment.intervals
#print axioms ArithmeticLocalization.Assignment.rect_card
