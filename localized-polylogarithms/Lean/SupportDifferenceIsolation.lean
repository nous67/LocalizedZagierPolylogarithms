import SupportDifference

/-!
# Isolation on the finite set of shifted points

The sum need only vanish at points obtained by taking a sublist of the
selected moves. A competing term disappears if it has vanishing differences
of order d+1 whenever neither endpoint belongs to its support. Terms with
the chosen support may be grouped together.
-/
noncomputable section
open Finset SlicePools DirectLabels
open scoped List
namespace SupportDifference
set_option maxHeartbeats 1800000

variable {E J : Type*} [AddCommGroup E]

theorem vanish (vs : List E) (f : E → ℝ) (x : E)
    (h : ∀ us : List E, us <+ vs → f (x + us.sum) = 0) : product vs f x = 0 := by
  induction vs generalizing x with
  | nil => simpa using h [] (List.Sublist.refl _)
  | cons v vs ih =>
    rw [product_cons,Module.End.mul_apply,delta_apply]
    have h₁ : product vs f (x+v) = 0 := by
      apply ih
      intro us hu
      simpa only [List.sum_cons,add_assoc] using h (v::us) (hu.cons₂ _)
    rw [h₁,ih x (fun us hu => h us (hu.cons _)),sub_zero]

theorem kill_flatMap (xs : List J) (g : J → List E) (f : E → ℝ) {i : J}
    (hi : i ∈ xs) (hz : product (g i) f = 0) : product (xs.flatMap g) f = 0 := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [List.flatMap_cons,product_append]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [(product_commute _ _).eq,Module.End.mul_apply,hz,map_zero]
    · rw [Module.End.mul_apply,ih h,map_zero]

theorem product_sum (vs : List E) (s : Finset J) (f : J → E → ℝ) (x : E) :
    product vs (∑ j ∈ s, f j) x = ∑ j ∈ s, product vs (f j) x := by
  rw [map_sum,Finset.sum_apply]

theorem product_sum_zero (vs : List E) (s : Finset J) (f : J → E → ℝ) (x : E)
    (h : ∀ us : List E, us <+ vs → ∑ j ∈ s, f j (x+us.sum) = 0) :
    ∑ j ∈ s, product vs (f j) x = 0 := by
  rw [← product_sum]
  apply vanish
  intro us hu
  rw [Finset.sum_apply,h us hu]

variable {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [AddCommGroup V]
    (p : Plan G e T) (b : I → V) (d : ℕ)

def OffSupport (b : I → V) (d : ℕ) (U : Finset I) (f : (I → V) → ℝ) : Prop :=
  ∀ i l, i ∉ U → l ∉ U → (delta (difference i l (b i)) ^ (d+1)) f = 0

theorem kill (U : Finset I) (f : (I → V) → ℝ) (hle : U.card ≤ T.card) (hne : U ≠ T)
    (h : OffSupport b d U f) : product (moves p b d) f = 0 := by
  obtain ⟨i,hi,l,hl,hi',hl'⟩ := p.missing U hle hne
  unfold moves
  apply kill_flatMap _ _ _ (mem_toList.mpr hi)
  apply kill_flatMap _ _ _ (mem_toList.mpr hl)
  rw [product_replicate]
  exact h i l hi' hl'

theorem isolate_group (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ j ∈ s, (U j).card ≤ T.card)
    (hkill : ∀ j ∈ s, U j ≠ T → OffSupport b d (U j) (f j))
    (x : I → V)
    (h : ∀ us : List (I → V), us <+ moves p b d → ∑ j ∈ s, f j (x+us.sum) = 0) :
    product (moves p b d) (∑ j ∈ s with U j = T, f j) x = 0 := by
  rw [product_sum]
  refine (sum_filter_of_ne ?_).trans (product_sum_zero _ _ _ x h)
  intro j hj hn
  by_contra hne
  exact hn (congrFun (kill p b d (U j) (f j) (hcard j hj) hne (hkill j hj hne)) x)

theorem isolate (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ k ∈ s, (U k).card ≤ T.card)
    (hkill : ∀ k ∈ s, U k ≠ T → OffSupport b d (U k) (f k))
    {j : J} (hj : j ∈ s) (ht : U j = T) (hu : ∀ k ∈ s, U k = T → k = j)
    (x : I → V)
    (h : ∀ us : List (I → V), us <+ moves p b d → ∑ k ∈ s, f k (x+us.sum) = 0) :
    product (moves p b d) (f j) x = 0 := by
  have he := isolate_group p b d s U f hcard hkill x h
  rw [sum_eq_single_of_mem j (mem_filter.mpr ⟨hj,ht⟩)] at he
  · exact he
  · intro k hk hne
    exact (hne (hu k (mem_filter.mp hk).1 (mem_filter.mp hk).2)).elim

end SupportDifference
#print axioms SupportDifference.vanish
#print axioms SupportDifference.kill
#print axioms SupportDifference.isolate_group
#print axioms SupportDifference.isolate
