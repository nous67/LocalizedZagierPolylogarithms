import Mathlib

/-!
# Three projections of a finite set

Only pairs with matching first projections are counted. If the
second projection of the first entry and third projection of the
second entry determine the pair, two Cauchy--Schwarz inequalities
give constant one, with no dependence on any fiber cardinality.
-/
noncomputable section
open Finset
open scoped Classical
namespace TriangleSum

variable {Ω A B C : Type*} (s : Finset Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C)

def Separates : Prop :=
  ∀ x ∈ s, ∀ x' ∈ s, ∀ y ∈ s, ∀ y' ∈ s, a x = a x' → a y = a y' →
    b x = b y → c x' = c y' → x = y ∧ x' = y'

theorem fibers (h : Separates s a b c) (g : B → ℝ) (k : C → ℝ) :
    (∑ i ∈ s.image a, (∑ x ∈ s with a x = i, g (b x) ^ 2) *
                       ∑ y ∈ s with a y = i, k (c y) ^ 2) ≤
    (∑ y ∈ s.image b, g y ^ 2) * ∑ z ∈ s.image c, k z ^ 2 := by
  let R := (s ×ˢ s).filter fun v => a v.1 = a v.2
  let p := fun v : Ω × Ω => (b v.1, c v.2)
  let w := fun u : B × C => g u.1 ^ 2 * k u.2 ^ 2
  have hp : Set.InjOn p R := by
    rintro ⟨x,x'⟩ hx ⟨y,y'⟩ hy he
    obtain ⟨hm,he₁⟩ := mem_filter.mp hx
    obtain ⟨hn,he₂⟩ := mem_filter.mp hy
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨h3,h4⟩ := mem_product.mp hn
    obtain ⟨h5,h6⟩ := h _ h1 _ h2 _ h3 _ h4 he₁ he₂ (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact Prod.ext h5 h6
  have hsub : R.image p ⊆ (s.image b) ×ˢ (s.image c) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  have hm : ∀ v ∈ R, a v.1 ∈ s.image a := fun v hv =>
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hv).1).1
  calc
    _ = ∑ v ∈ R, w (p v) := by
      rw [← sum_fiberwise_of_maps_to (s := R) (g := fun v : Ω × Ω => a v.1) hm]
      refine sum_congr rfl fun i _ => ?_
      have he : R.filter (fun v => a v.1 = i) =
          (s.filter fun x => a x = i) ×ˢ (s.filter fun y => a y = i) := by
        ext v
        simp only [R,mem_filter,mem_product]
        grind
      rw [he, sum_product, sum_mul_sum]
    _ = ∑ u ∈ R.image p, w u := (sum_image hp).symm
    _ ≤ ∑ u ∈ (s.image b) ×ˢ (s.image c), w u :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

theorem bound (h : Separates s a b c) (f : A → ℝ) (g : B → ℝ) (k : C → ℝ) :
    (∑ x ∈ s, f (a x) * g (b x) * k (c x)) ^ 2 ≤
    (∑ u ∈ s.image a, f u ^ 2) * (∑ y ∈ s.image b, g y ^ 2) * ∑ z ∈ s.image c, k z ^ 2 := by
  let m := fun u => ∑ x ∈ s with a x = u, g (b x) * k (c x)
  have hm : (∑ x ∈ s, f (a x) * g (b x) * k (c x)) = ∑ u ∈ s.image a, f u * m u := by
    rw [← sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun _ h => mem_image_of_mem _ h)]
    refine sum_congr rfl fun u _ => ?_
    unfold m
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, mul_assoc]
  rw [hm, mul_assoc]
  apply (sum_mul_sq_le_sq_mul_sq (s.image a) f m).trans
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (fibers s a b c h g k)) (by positivity)
  exact sum_le_sum fun u _ =>
    sum_mul_sq_le_sq_mul_sq (s.filter fun x => a x = u) (fun x => g (b x)) (fun x => k (c x))

end TriangleSum
#print axioms TriangleSum.fibers
#print axioms TriangleSum.bound
