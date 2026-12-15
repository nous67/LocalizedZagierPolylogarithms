import SupportDifferenceTransfer

/-!
# Replacing a pool shift by a shift against the reserve

Both the principal and auxiliary operators move mass within a single
block. They therefore keep all three totals fixed, including at every
point used to transfer the vanishing identity.
-/
noncomputable section
open Finset SlicePools DirectLabels
namespace SupportDifference
set_option maxHeartbeats 2100000

variable {J : Type*} {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [AddCommGroup V]
    (p : Plan G e T) (b : I → V) (d : ℕ)

def reserveMoves (p : Plan G e T) (b : I → V) (n : ℕ) : List (I → V) :=
  T.toList.flatMap fun i => List.replicate n (difference i (p.reserve (e i)) (b i))

def Permitted (p : Plan G e T) (b : I → V) (u : I → V) : Prop :=
  ∃ i ∈ T, ∃ l ∈ insert (p.reserve (e i)) (p.pool (e i)), u = difference i l (b i)

theorem reserve_formula (n : ℕ) :
    product (reserveMoves p b n) =
      (T.toList.map fun i => delta (difference i (p.reserve (e i)) (b i)) ^ n).prod := by
  simp only [reserveMoves,product_flatMap,product_replicate]

theorem reserve_power_mul (n m : ℕ) :
    product (reserveMoves p b n) ^ m = product (reserveMoves p b (n*m)) := by
  rw [reserve_formula,reserve_formula,SliceDifferentiation.product_power _ _
    (fun i j => ((delta_commute _ _).pow_left _).pow_right _)]
  simp only [pow_mul]

theorem reserve_power :
    product (reserveMoves p b ((T.card+1)*(d+1))) ^ (d+1) =
      product (reserveMoves p b (order T d)) := by
  rw [reserve_power_mul,Nat.mul_assoc,order,sq]

theorem paired_reserve :
    List.Forall₂ (fun u v : I → V => ∀ j ∈ T, (u-v) j = 0)
      (reserveMoves p b ((T.card+1)*(d+1))) (moves p b d) := by
  unfold reserveMoves moves
  apply pair_flatMap
  intro i hi
  have hs : (p.pool (e i)).toList.length = T.card + 1 := by rw [length_toList,p.size]
  rw [← hs,← replicate_flatMap]
  apply pair_flatMap
  intro l hl
  apply pair_replicate
  intro j hj
  have hout := (p.partner (mem_toList.mp hi) (mem_toList.mp hl)).2.1
  have hres := (p.inside (e i) _ (mem_insert_self _ _)).2
  have hn : j ≠ l := fun h => hout (h ▸ hj)
  have hr : j ≠ p.reserve (e i) := fun h => hres (h ▸ hj)
  simp [difference,hn,hr]

theorem reserve_length (n : ℕ) : (reserveMoves p b n).length = T.card * n := by
  simp [reserveMoves,List.length_flatMap]

theorem permit_reserve {u : I → V} {n : ℕ} (hu : u ∈ reserveMoves p b n) :
    Permitted p b u := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hu
  exact ⟨i,mem_toList.mp hi,_,mem_insert_self _ _,(List.mem_replicate.mp he).2⟩

theorem permit_pool {u : I → V} (hu : u ∈ moves p b d) : Permitted p b u := by
  obtain ⟨i,hi,l,hl,he⟩ := mem_moves p b d hu
  exact ⟨i,hi,l,mem_insert_of_mem hl,he⟩

theorem reserve_transfer (f : (I → V) → ℝ) (hf : External T d f) (x : I → V)
    (hz : ∀ ts : List (I → V), ts.length ≤ d * (moves p b d).length →
      (∀ u ∈ ts, Permitted p b u) → product (moves p b d) f (x+ts.sum) = 0) :
    product (reserveMoves p b (order T d)) f x = 0 := by
  rw [← reserve_power]
  apply SupportLeading.transfer (fun v : I → V => ∀ j ∈ T, v j = 0)
    _ _ (paired_reserve p b d) d f hf x
  intro ts ht hu
  apply hz ts (by rwa [← (paired_reserve p b d).length_eq])
  intro u hv
  exact (hu u hv).elim (permit_reserve p b) (permit_pool p b d)

theorem reserve_group (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ j ∈ s, (U j).card ≤ T.card)
    (hdegree : ∀ j ∈ s, External (U j) d (f j))
    (x : I → V)
    (h : ∀ ts : List (I → V), ts.length ≤ T.card * order T d →
      (∀ u ∈ ts, Permitted p b u) → ∑ j ∈ s, f j (x + ts.sum) = 0) :
    product (reserveMoves p b (order T d)) (∑ j ∈ s with U j = T, f j) x = 0 := by
  apply reserve_transfer p b d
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
  · exact permit_pool p b d (hv.subset h')

variable [Fintype I]

theorem permitted_total {u : I → V} (h : Permitted p b u) (a : C) :
    ∑ j ∈ univ.filter (fun j => e j ∈ block G a), u j = 0 := by
  obtain ⟨i,_,l,hl,rfl⟩ := h
  have eq := block_same G (p.inside _ _ hl).1
  have he : e l ∈ block G a ↔ e i ∈ block G a := by
    constructor
    · intro h
      rw [← block_same G h,eq]
      exact block_self G _
    · intro h
      rw [← block_same G h,← eq]
      exact block_self G _
  simp only [difference,sum_sub_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,he,sub_self]

theorem shifted_total (x : I → V) (ts : List (I → V)) (ht : ∀ u ∈ ts, Permitted p b u) (a : C) :
    (∑ j ∈ univ.filter (fun j => e j ∈ block G a), (x+ts.sum) j) =
      ∑ j ∈ univ.filter (fun j => e j ∈ block G a), x j := by
  induction ts with
  | nil => simp
  | cons u ts ih =>
    rw [List.sum_cons,add_comm u,← add_assoc]
    simp only [Pi.add_apply,Finset.sum_add_distrib,permitted_total p b (ht u (by simp)) a,add_zero]
    simpa only [Pi.add_apply,Finset.sum_add_distrib] using
      ih (fun v hv => ht v (List.mem_cons_of_mem _ hv))

end SupportDifference
#print axioms SupportDifference.reserve_power
#print axioms SupportDifference.paired_reserve
#print axioms SupportDifference.reserve_transfer
#print axioms SupportDifference.reserve_group
#print axioms SupportDifference.shifted_total
