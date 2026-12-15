import SupportDifferencePair
import SupportLeading

/-!
# Transfer from the isolated support to a product of pure differences

An external difference moves none of the coordinates of the indicated
support. At the largest support T, each paired shift and its pure partner
differ by such an external vector. This produces a pure difference of
order (|T|+1)(d+1)² in each label using only finitely many translates.
-/
noncomputable section
open Finset SlicePools DirectLabels
open scoped List
namespace SupportDifference
set_option maxHeartbeats 2100000

variable {J : Type*} {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [AddCommGroup V]
    (p : Plan G e T) (b : I → V) (d : ℕ)

/-- Every product of d+1 external differences vanishes. -/
def External (U : Finset I) (d : ℕ) (f : (I → V) → ℝ) : Prop :=
  SupportLeading.Degree (fun v => ∀ j ∈ U, v j = 0) (d+1) f

theorem External.off {U : Finset I} {f : (I → V) → ℝ} (h : External U d f) :
    OffSupport b d U f := by
  intro i l hi hl
  rw [← product_replicate]
  apply h _ (List.length_replicate ..)
  intro u hu j hj
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  have hjl : j ≠ l := fun e => hl (e ▸ hj)
  rw [(List.mem_replicate.mp hu).2]
  simp [difference,hji,hjl]

omit [DecidableEq I] in
theorem external_sum (s : Finset J) (f : J → (I → V) → ℝ)
    (h : ∀ j ∈ s, External T d (f j)) : External T d (∑ j ∈ s, f j) := by
  intro vs hv hu
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j hj => h j hj vs hv hu)

def order (T : Finset I) (d : ℕ) : ℕ := (T.card+1)*(d+1)^2

def Allowed (p : Plan G e T) (b : I → V) (u : I → V) : Prop :=
  (∃ i ∈ T, u = Pi.single i (b i)) ∨
  (∃ i ∈ T, ∃ l ∈ p.pool (e i), u = difference i l (b i))

theorem transfer (f : (I → V) → ℝ) (hf : External T d f) (x : I → V)
    (hz : ∀ ts : List (I → V), ts.length ≤ d * (moves p b d).length →
      (∀ u ∈ ts, Allowed p b u) → product (moves p b d) f (x+ts.sum) = 0) :
    product (pureMoves T b (order T d)) f x = 0 := by
  rw [order,← pure_power]
  apply SupportLeading.transfer (fun v : I → V => ∀ j ∈ T, v j = 0) _ _ (paired_moves p b d) d f hf x
  intro ts ht hu
  apply hz ts (by rwa [← (paired_moves p b d).length_eq])
  intro u hv
  exact (hu u hv).imp (mem_pure b) (mem_moves p b d)

theorem length_bound :
    d * (moves p b d).length + (moves p b d).length = T.card * order T d := by
  rw [moves_length,order]
  ring

theorem pure_group (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ j ∈ s, (U j).card ≤ T.card)
    (hdegree : ∀ j ∈ s, External (U j) d (f j))
    (x : I → V)
    (h : ∀ ts : List (I → V), ts.length ≤ T.card * order T d →
      (∀ u ∈ ts, Allowed p b u) → ∑ j ∈ s, f j (x + ts.sum) = 0) :
    product (pureMoves T b (order T d)) (∑ j ∈ s with U j = T, f j) x = 0 := by
  apply transfer p b d
  · apply external_sum
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact he ▸ hdegree j hj
  intro ts ht hu
  apply isolate_group p b d s U f hcard (fun j hj _ => (hdegree j hj).off b d)
  intro us hv
  rw [add_assoc,← List.sum_append]
  apply h (ts ++ us)
  · rw [List.length_append,← length_bound p b d]
    exact Nat.add_le_add ht hv.length_le
  intro u hm
  rcases List.mem_append.mp hm with h'|h'
  · exact hu u h'
  · exact Or.inr (mem_moves p b d (hv.subset h'))

theorem pure_term (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ k ∈ s, (U k).card ≤ T.card)
    (hdegree : ∀ k ∈ s, External (U k) d (f k))
    {j : J} (hj : j ∈ s) (ht : U j = T) (hu : ∀ k ∈ s, U k = T → k = j)
    (x : I → V)
    (h : ∀ ts : List (I → V), ts.length ≤ T.card * order T d →
      (∀ u ∈ ts, Allowed p b u) → ∑ k ∈ s, f k (x + ts.sum) = 0) :
    product (pureMoves T b (order T d)) (f j) x = 0 := by
  have he := pure_group p b d s U f hcard hdegree x h
  rw [sum_eq_single_of_mem j (mem_filter.mpr ⟨hj,ht⟩)] at he
  · exact he
  · intro k hk hne
    exact (hne (hu k (mem_filter.mp hk).1 (mem_filter.mp hk).2)).elim

end SupportDifference
#print axioms SupportDifference.External.off
#print axioms SupportDifference.transfer
#print axioms SupportDifference.pure_group
#print axioms SupportDifference.pure_term
