import SupportDifferenceIsolation

/-!
# Matching paired differences with their principal label shifts

The lists have the same length, in the same order. The difference between
each pair of vectors is supported away from T. Collecting equal commuting
factors gives the exact exponent of every pure difference.
-/
noncomputable section
open Finset SlicePools DirectLabels
namespace SupportDifference
set_option maxHeartbeats 2000000

variable {E J : Type*}

theorem product_flatMap [AddCommGroup E] (xs : List J) (g : J → List E) :
    product (xs.flatMap g) = (xs.map fun i => product (g i)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,product_append,ih,List.map_cons,List.prod_cons]

theorem pair_append {R : E → E → Prop} {xs ys us vs : List E}
    (h : List.Forall₂ R xs ys) (g : List.Forall₂ R us vs) :
    List.Forall₂ R (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem pair_flatMap {R : E → E → Prop} (xs : List J) (f g : J → List E)
    (h : ∀ i ∈ xs, List.Forall₂ R (f i) (g i)) :
    List.Forall₂ R (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact pair_append (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem pair_replicate {R : E → E → Prop} {u v : E} (h : R u v) (n : ℕ) :
    List.Forall₂ R (List.replicate n u) (List.replicate n v) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons h ih

theorem replicate_flatMap (xs : List J) (n : ℕ) (u : E) :
    (xs.flatMap fun _ => List.replicate n u) = List.replicate (xs.length*n) u := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.flatMap_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm,List.replicate_add]

variable {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [AddCommGroup V]
    (p : Plan G e T) (b : I → V) (d : ℕ)

theorem pure_formula (T : Finset I) (b : I → V) (n : ℕ) :
    product (pureMoves T b n) =
      (T.toList.map fun i => delta (Pi.single i (b i)) ^ n).prod := by
  simp only [pureMoves,product_flatMap,product_replicate]

theorem pure_power_mul (T : Finset I) (b : I → V) (n m : ℕ) :
    product (pureMoves T b n) ^ m = product (pureMoves T b (n*m)) := by
  rw [pure_formula,pure_formula,SliceDifferentiation.product_power _ _
    (fun i j => ((delta_commute _ _).pow_left _).pow_right _)]
  simp only [pow_mul]

theorem pure_power (T : Finset I) (b : I → V) (d : ℕ) :
    product (pureMoves T b ((T.card+1)*(d+1))) ^ (d+1) =
      product (pureMoves T b ((T.card+1)*(d+1)^2)) := by
  rw [pure_power_mul,Nat.mul_assoc,sq]

theorem paired_moves :
    List.Forall₂ (fun u v : I → V => ∀ j ∈ T, (u-v) j = 0)
      (pureMoves T b ((T.card+1)*(d+1))) (moves p b d) := by
  unfold pureMoves moves
  apply pair_flatMap
  intro i hi
  have hs : (p.pool (e i)).toList.length = T.card + 1 := by rw [length_toList,p.size]
  rw [← hs,← replicate_flatMap]
  apply pair_flatMap
  intro l hl
  apply pair_replicate
  intro j hj
  have hout := (p.partner (mem_toList.mp hi) (mem_toList.mp hl)).2.1
  have hn : j ≠ l := fun h => hout (h ▸ hj)
  by_cases hji : j = i
  · simp [difference,hji,show i ≠ l from hji ▸ hn]
  · simp [difference,hn,hji]

theorem pure_length (T : Finset I) (b : I → V) (n : ℕ) :
    (pureMoves T b n).length = T.card * n := by
  simp [pureMoves,List.length_flatMap]

theorem moves_length : (moves p b d).length = T.card * ((T.card + 1) * (d+1)) := by
  rw [← (paired_moves p b d).length_eq,pure_length]

theorem mem_pure {u : I → V} {n : ℕ} (hu : u ∈ pureMoves T b n) :
    ∃ i ∈ T, u = Pi.single i (b i) := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hu
  exact ⟨i,mem_toList.mp hi,(List.mem_replicate.mp he).2⟩

theorem mem_moves {u : I → V} (hu : u ∈ moves p b d) :
    ∃ i ∈ T, ∃ l ∈ p.pool (e i), u = difference i l (b i) := by
  obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp hu
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp hl
  exact ⟨i,mem_toList.mp hi,l,mem_toList.mp hl,(List.mem_replicate.mp he).2⟩

end SupportDifference
#print axioms SupportDifference.pure_power
#print axioms SupportDifference.paired_moves
#print axioms SupportDifference.pure_length
#print axioms SupportDifference.moves_length
#print axioms SupportDifference.mem_moves
