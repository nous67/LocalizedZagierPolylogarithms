import DirectLabels

/-!
# The three consecutive blocks of individual labels

The explicit enumeration uses `Fin 3 × Fin r`, so the three blocks
partition the same index type as the continuous restriction argument.
-/
open Finset
namespace DirectLabels

def slot (r : ℕ) (j : Fin 3) : Fin r ↪ Fin (3*r) where
  toFun a := finProdFinEquiv (j,a)
  inj' := fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

def block (r : ℕ) (j : Fin 3) := univ.map (slot r j)

theorem block_card (r : ℕ) (j : Fin 3) : (block r j).card = r := by
  rw [block,card_map,card_univ,Fintype.card_fin]

theorem block_disjoint (r : ℕ) {j k : Fin 3} (h : j ≠ k) :
    Disjoint (block r j) (block r k) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,_,ha⟩ := mem_map.mp hx
  obtain ⟨b,_,hb⟩ := mem_map.mp hy
  exact h (congrArg Prod.fst (finProdFinEquiv.injective (ha.trans hb.symm)))

theorem blocks_cover (r : ℕ) : block r 0 ∪ block r 1 ∪ block r 2 = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  have h : finProdFinEquiv (j,a) ∈ block r j := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  fin_cases j
  · exact mem_union_left _ (mem_union_left _ h)
  · exact mem_union_left _ (mem_union_right _ h)
  · exact mem_union_right _ h

def blocks (r : ℕ) : Groups (Fin (3*r)) r where
  a := block r 0
  b := block r 1
  c := block r 2
  ab := block_disjoint r (by decide)
  ac := block_disjoint r (by decide)
  bc := block_disjoint r (by decide)
  cover := by
    have h : (fun a b : Fin (3*r) => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin (3*r))) := Subsingleton.elim _ _
    rw [h]
    exact blocks_cover r
  ca := block_card r _
  cb := block_card r _
  cc := block_card r _

end DirectLabels

#print axioms DirectLabels.blocks
