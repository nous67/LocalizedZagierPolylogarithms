import PairedPrescriptionLaws
import DirectBlocks

/-!
# Pairing the three actual blocks of elementary labels

Each of the three blocks has two rows. The j-th product uses the
j-th factor in each row, with every elementary factor used once.
The two enumerations are the same finite types as DirectLabels.blocks.
-/

noncomputable section
open Finset NumberField WeightFive.FourierCount Filter Real
open scoped Classical
namespace PairedPrescription
open PairCondition GlobalSieve TileScales
open DirectLabels (slot block)
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 190000

abbrev Pairs (R : ℕ) := Fin (3*R)
abbrev Factors (R : ℕ) := Fin (3*(2*R))

theorem partition (R : ℕ) :
    PairedCount.Groups (block R 0) (block R 1) (block R 2) R :=
  ⟨DirectLabels.block_disjoint R (by decide),DirectLabels.block_disjoint R (by decide),
    DirectLabels.block_disjoint R (by decide),DirectLabels.blocks_cover R,
    DirectLabels.block_card R _,DirectLabels.block_card R _,DirectLabels.block_card R _⟩

def unpack (R : ℕ) : Factors R ≃ Fin 3 × Fin 2 × Fin R :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

def row (R : ℕ) (k : Fin 2) : Pairs R ↪ Factors R where
  toFun v := (unpack R).symm ((finProdFinEquiv.symm v).1,k,(finProdFinEquiv.symm v).2)
  inj' := by
    intro x y h
    apply finProdFinEquiv.symm.injective
    have ht := (unpack R).symm.injective h
    exact congrArg (fun z : Fin 3 × Fin 2 × Fin R => (z.1,z.2.2)) ht

def frame (R : ℕ) : Frame (Pairs R) (Factors R) where
  left := row R 0
  right := row R 1
  apart := by
    intro i j h
    have ht := (unpack R).symm.injective h
    exact (show (0:Fin 2) ≠ 1 by decide) (congrArg (fun z => z.2.1) ht)

theorem row_slot (R : ℕ) (j : Fin 3) (k : Fin 2) (a : Fin R) :
    row R k (slot R j a) = slot (2*R) j (finProdFinEquiv (k,a)) := by
  change (unpack R).symm ((finProdFinEquiv.symm (finProdFinEquiv (j,a))).1,k,
    (finProdFinEquiv.symm (finProdFinEquiv (j,a))).2) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem classical_eq (R : ℕ) :
    (fun a b : Factors R => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Factors R)) := Subsingleton.elim _ _

theorem labels_block (R : ℕ) (j : Fin 3) :
    (frame R).labels (block R j) = block (2*R) j := by
  rw [Frame.labels,classical_eq R]
  ext z
  have h (k : Fin 2) (a : Fin R) :
      row R k (slot R j a) ∈ block (2*R) j := by
    rw [row_slot]
    exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
  constructor
  · intro hz
    rcases mem_union.mp hz with ha|ha
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact h 0 a
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact h 1 a
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    obtain ⟨⟨k,a⟩,rfl⟩ := finProdFinEquiv.surjective i
    have ha : slot R j a ∈ block R j := mem_map.mpr ⟨a,mem_univ _,rfl⟩
    fin_cases k
    · exact mem_union_left _ (mem_map.mpr ⟨_,ha,row_slot R j 0 a⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨_,ha,row_slot R j 1 a⟩)

theorem no_unused (R : ℕ) : (frame R).labels univ = univ := by
  apply eq_univ_of_card
  rw [Frame.card,Fintype.card_fin]
  change 2 * (univ : Finset (Fin (3*R))).card = _
  rw [card_univ,Fintype.card_fin]
  omega

theorem block_budget (N R : ℕ) :
    (∀ T : Finset (Pairs R), T.card ≤ 2*N →
      slotBudget (block (2*R) 0) (block (2*R) 1) (block (2*R) 2)
        ((frame R).labels T) (2*R)) ↔ length N ≤ R := by
  have hh := manuscript_budget (partition R) (frame R) N
  rw [classical_eq R] at hh
  simpa only [labels_block] using hh

def pairTuple {M : Type*} [CommMonoid M] {R : ℕ} (x : Factors R → M) (i : Pairs R) : M :=
  x ((frame R).left i) * x ((frame R).right i)

theorem pair_product {M : Type*} [CommMonoid M] {R : ℕ} (x : Factors R → M) (j : Fin 3) :
    (∏ i ∈ block R j, pairTuple x i) = ∏ i ∈ block (2*R) j, x i := by
  rw [← labels_block,Frame.labels,classical_eq R,
    prod_union ((frame R).separate _ _),prod_map,prod_map,← prod_mul_distrib]
  rfl

theorem equation {M : Type*} [CommRing M] {R : ℕ} (x : Factors R → M) (a b c : M) :
    (a*(∏ i ∈ block R 0, pairTuple x i) + b*(∏ i ∈ block R 1, pairTuple x i) +
     (-c)*(∏ i ∈ block R 2, pairTuple x i) = 0) ↔
    (a*(∏ i ∈ block (2*R) 0, x i) + b*(∏ i ∈ block (2*R) 1, x i) =
     c*(∏ i ∈ block (2*R) 2, x i)) := by
  rw [pair_product,pair_product,pair_product,neg_mul,← sub_eq_add_neg,sub_eq_zero]

end PairedPrescription

#print axioms PairedPrescription.partition
#print axioms PairedPrescription.frame
#print axioms PairedPrescription.row_slot
#print axioms PairedPrescription.labels_block
#print axioms PairedPrescription.no_unused
#print axioms PairedPrescription.block_budget
#print axioms PairedPrescription.pair_product
#print axioms PairedPrescription.equation
