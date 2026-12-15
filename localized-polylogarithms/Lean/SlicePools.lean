import DirectLabels
import FiniteANOVAFrozen

/-!
# Reserve labels and difference directions on a frozen slice

The injection e names the surviving labels. Given a largest support T,
choose one reserve per group and a disjoint pool of |T|+1 free labels
outside T. Every competing support of cardinality at most |T| omits
both ends of some difference from the resulting list.
-/
noncomputable section
open Finset DirectLabels
open scoped Classical
namespace SlicePools
set_option maxHeartbeats 2300000

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
    {n r : ℕ} (G : Groups C r) (e : I ↪ C) (T : Finset I)

def block (i : C) := if i ∈ G.a then G.a else if i ∈ G.b then G.b else G.c

theorem block_a {i : C} (hi : i ∈ G.a) : block G i = G.a := if_pos hi

theorem block_b {i : C} (hi : i ∈ G.b) : block G i = G.b := by
  simp only [block, if_neg (disjoint_right.mp G.ab hi), if_pos hi]

theorem block_c {i : C} (hi : i ∈ G.c) : block G i = G.c := by
  simp only [block, if_neg (disjoint_right.mp G.ac hi), if_neg (disjoint_right.mp G.bc hi)]

theorem block_self (i : C) : i ∈ block G i := by
  have h (A : Finset C) (ha : A = univ) : i ∈ A := by rw [ha]; exact mem_univ _
  have hi := h _ G.cover
  simp only [mem_union] at hi
  rcases hi with (ha|hb)|hc
  · rwa [block_a G ha]
  · rwa [block_b G hb]
  · rwa [block_c G hc]

theorem block_card (i : C) : (block G i).card = r := by
  unfold block
  split
  · exact G.ca
  split
  · exact G.cb
  · exact G.cc

theorem block_same {i j : C} (h : j ∈ block G i) : block G j = block G i := by
  unfold block at h ⊢
  split_ifs at h ⊢ <;> first | rfl | contradiction |
    exact (disjoint_left.mp G.ab (by assumption) (by assumption)).elim |
    exact (disjoint_left.mp G.ac (by assumption) (by assumption)).elim |
    exact (disjoint_left.mp G.bc (by assumption) (by assumption)).elim

/-- All entries are already indexed by the free coordinates. -/
structure Selection (A : Finset C) where
  reserve : I
  pool : Finset I
  size : pool.card = T.card + 1
  apart : reserve ∉ pool
  inside : ∀ j ∈ insert reserve pool, e j ∈ A ∧ j ∉ T

theorem select (A : Finset C) (h : (univ \ univ.map e).card + 2*T.card + 2 ≤ A.card) :
    Nonempty (Selection e T A) := by
  let U := univ.filter (fun i => e i ∈ A)
  have hm : U.map e = A \ (univ \ univ.map e) := by
    ext i
    simp only [U,mem_map,mem_filter,mem_univ,true_and,mem_sdiff,not_not]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,j,rfl⟩
    · rintro ⟨hi,j,rfl⟩
      exact ⟨j,hi,rfl⟩
  have hcard := congrArg Finset.card hm
  rw [card_map] at hcard
  have h₁ := card_sdiff_add_card_inter A (univ \ univ.map e)
  have h₂ := card_le_card (show A ∩ (univ \ univ.map e) ⊆ (univ \ univ.map e) from inter_subset_right)
  have h₃ := card_sdiff_add_card_inter U T
  have h₄ := card_le_card (show U ∩ T ⊆ T from inter_subset_right)
  obtain ⟨V,hV,hsize⟩ := exists_subset_card_eq (show T.card + 2 ≤ (U \ T).card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  refine ⟨a,V.erase a,by rw [card_erase_of_mem ha,hsize]; omega,notMem_erase _ _,?_⟩
  intro j hj
  rw [insert_erase ha] at hj
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp (hV hj)
  exact ⟨(mem_filter.mp hj₁).2,hj₂⟩

structure Plan where
  reserve : C → I
  pool : C → Finset I
  size : ∀ i, (pool i).card = T.card + 1
  apart : ∀ i, reserve i ∉ pool i
  inside : ∀ i, ∀ j ∈ insert (reserve i) (pool i), e j ∈ block G i ∧ j ∉ T
  same : ∀ i j, block G i = block G j → reserve i = reserve j ∧ pool i = pool j

theorem plan (h : (univ \ univ.map e).card + 2*T.card + 2 ≤ r) : Nonempty (Plan G e T) := by
  let choose (A : Finset C) (hA : A.card = r) := Classical.choice (select e T A (h.trans_eq hA.symm))
  let q := fun i => choose (block G i) (block_card G i)
  refine ⟨fun i => (q i).reserve,fun i => (q i).pool,fun i => (q i).size,
    fun i => (q i).apart,fun i => (q i).inside,?_⟩
  intro i j hij
  have he : (⟨block G i,block_card G i⟩ : {A : Finset C // A.card = r}) =
      ⟨block G j,block_card G j⟩ := Subtype.ext hij
  exact ⟨congrArg (fun A => (choose A.val A.property).reserve) he,
    congrArg (fun A => (choose A.val A.property).pool) he⟩

namespace Plan

variable {G e T} (p : Plan G e T)

omit [Fintype I] in
theorem missing (U : Finset I) (hle : U.card ≤ T.card) (hne : U ≠ T) :
    ∃ i ∈ T, ∃ l ∈ p.pool (e i), i ∉ U ∧ l ∉ U := by
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp
    (show ¬ T ⊆ U from fun hs => hne (eq_of_subset_of_card_le hs hle).symm)
  obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (p.pool (e i)).card by rw [p.size]; omega)
  exact ⟨i,hi,l,hl,hi',hl'⟩

omit [Fintype I] in
theorem partner {i l : I} (hi : i ∈ T) (hl : l ∈ p.pool (e i)) :
    l ≠ i ∧ l ∉ T ∧ block G (e l) = block G (e i) ∧ p.reserve (e l) = p.reserve (e i) := by
  obtain ⟨hm,hn⟩ := p.inside _ _ (mem_insert_of_mem hl)
  have he := block_same G hm
  exact ⟨fun h => hn (h.symm ▸ hi),hn,he,(p.same _ _ he).1⟩

end Plan

theorem frozen {k m : ℕ} (G : Groups (Fin m) (4*n+2)) (e : Fin k ↪ Fin m)
    (T : Finset (Fin k)) (hs : (FiniteANOVA.fixedSet e).card ≤ n)
    (ht : T.card ≤ n - (FiniteANOVA.fixedSet e).card) : Nonempty (Plan G e T) := by
  apply plan
  change (FiniteANOVA.fixedSet e).card + 2*T.card + 2 ≤ 4*n+2
  omega

end SlicePools
#print axioms SlicePools.frozen
#print axioms SlicePools.Plan.missing
#print axioms SlicePools.Plan.partner
