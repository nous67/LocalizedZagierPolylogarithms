import ConditionalDraw
import DrawSplit

/-! Independent positions with different finite alphabets.
Conditioning fixes the coordinates in p. The remaining coordinates
are still drawn independently from their original distributions. -/

noncomputable section
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Condition
open Frequency
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

structure System (I F : Type) [Field F] where
  A : I → Type
  [finite : ∀ i, Fintype (A i)]
  ν : ∀ i, A i → ℝ
  pos : ∀ i x, 0 < ν i x
  prob : ∀ i, ∑ x, ν i x = 1
  z : ∀ i, A i → 𝓞 F

attribute [instance] System.finite
namespace System
variable (u : System I F) (p : I → Prop)

abbrev Samples := ∀ i, u.A i
abbrev Free := ∀ i : {j // ¬p j}, u.A i.val

def event (w : u.Samples) : Finset u.Samples :=
  univ.filter (fun x => ∀ i, p i → x i = w i)

def omitFixed (w : u.Samples) : ↥(u.event p w) ≃ u.Free p where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if h : p i then w i else y ⟨i,h⟩, by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i h
    exact dif_pos h⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    by_cases h : p i
    · simpa only [dif_pos h,if_pos h] using ((mem_filter.mp x.property).2 i h).symm
    · exact dif_neg h
  right_inv y := by
    funext i
    exact dif_neg i.property

def mass (x : u.Samples) := ∏ i, u.ν i (x i)

def partialMass (w : u.Samples) := ∏ i : Subtype p, u.ν i.val (w i.val)

def freeMass (x : u.Free p) := ∏ i, u.ν i.val (x i)

variable (w : u.Samples)

omit [NumberField F] in
theorem split {M : Type} [CommMonoid M] (f : ∀ i, u.A i → M) (x : ↥(u.event p w)) :
    (∏ i, f i (x.val i)) = (∏ i : Subtype p, f i.val (w i.val)) *
      ∏ i : {j // ¬p j}, f i.val (u.omitFixed p w x i) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => f i (x.val i))]
  have h₁ : (∏ i : Subtype p, f i.val (x.val i.val)) =
      ∏ i : Subtype p, f i.val (w i.val) :=
    prod_congr rfl (fun i _ => congrArg (f i.val) ((mem_filter.mp x.property).2 i.val i.property))
  rw [h₁]
  rfl

omit [NumberField F] in
theorem event_mass :
    (∑ x ∈ u.event p w, u.mass x) = u.partialMass p w := by
  have hs : (∑ x : u.Free p, u.freeMass p x) = 1 := by
    unfold freeMass
    rw [← Fintype.prod_sum (fun i : {j // ¬p j} => u.ν i.val)]
    simp [u.prob]
  calc
    _ = ∑ x : ↥(u.event p w), u.partialMass p w * u.freeMass p (u.omitFixed p w x) := by
      rw [← sum_coe_sort]
      exact sum_congr rfl fun x _ => u.split p w u.ν x
    _ = _ := by rw [← mul_sum,(u.omitFixed p w).sum_comp,hs,mul_one]

end System
end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.System.event_mass
