import ConditionalDraw

/-! Independent finite laws with a prescribed subset of labels. The
conditional mass is exactly the product over the free positions, even
if the probability of the conditioning event tends to zero. -/
noncomputable section
open Filter Topology NumberField Finset WeightFive.FourierCount MeasureTheory
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

namespace ArithmeticLocalization.Condition
open Frequency
variable {F : Type} [Field F] [NumberField F] {Z : Type*} [TopologicalSpace Z]

namespace Independent
variable {I B : Type} [Fintype I] [Fintype B] (ν : I → B → ℝ)
    (W : Finset I) (w : I → B)

def event : Finset (I → B) := univ.filter (fun x => ∀ i ∈ W, x i = w i)

def weight (x : I → B) := ∏ i, ν i (x i)

theorem event_mass (ht : ∀ i, ∑ b, ν i b = 1) :
    (∑ x ∈ event W w, weight ν x) = ∏ i ∈ W, ν i (w i) := by
  let u (i : I) (b : B) := if i ∈ W then (if b = w i then ν i b else 0) else ν i b
  have hi (i : I) : (∑ b, u i b) = if i ∈ W then ν i (w i) else 1 := by
    by_cases h : i ∈ W <;> simp [u, h, ht]
  calc
    _ = ∑ x : I → B, ∏ i, u i (x i) := by
      rw [event, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · exact prod_congr rfl fun i _ => by
          by_cases hi : i ∈ W <;> simp [u, hi, h]
      · push_neg at h
        obtain ⟨i,hi,hne⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [u,hi,hne])).symm
    _ = ∏ i, ∑ b, u i b := (Fintype.prod_sum u).symm
    _ = _ := by simp_rw [hi]; rw [← prod_filter]; simp

theorem split {A : Type*} [CommMonoid A] (z : I → B → A) (x : ↥(event W w)) :
    (∏ i, z i (x.val i)) = (∏ i ∈ W, z i (w i)) * ∏ i ∈ univ \ W, z i (x.val i) := by
  rw [← prod_sdiff (f := fun i => z i (x.val i)) (subset_univ W), mul_comm]
  congr 1
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp x.property).2 i hi]

def block (ht : ∀ i, ∑ b, ν i b = 1) (hp : ∀ i b, 0 < ν i b)
    (z : I → B → 𝓞 F) : Block F where
  ι := I → B
  prob := weight ν
  nonneg _ := prod_nonneg fun _ _ => (hp _ _).le
  total := by unfold weight; rw [← Fintype.prod_sum ν]; simp [ht]
  event := event W w
  possible := by rw [event_mass ν W w ht]; exact prod_pos fun _ _ => hp _ _
  full x := ∏ i, z i (x i)
  fixed := ∏ i ∈ W, z i (w i)
  free x := ∏ i ∈ univ \ W, z i (x.val i)
  split := split W w z

omit [NumberField F] in
theorem free_probability (ht : ∀ i, ∑ b, ν i b = 1) (hp : ∀ i b, 0 < ν i b)
    (z : I → B → 𝓞 F) (x : ↥(event W w)) :
    (block ν W w ht hp z).cond x = ∏ i ∈ univ \ W, ν i (x.val i) := by
  change weight ν x.val / (∑ y ∈ event W w, weight ν y) = _
  rw [event_mass ν W w ht, weight, split W w ν x, mul_div_cancel_left₀ _
    (prod_pos (fun _ _ => hp _ _)).ne']

end Independent
end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.Independent.free_probability
