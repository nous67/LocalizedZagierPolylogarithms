import FiniteANOVATransfer

/-!
# Orthogonality of the finite centered components

Resampling one coordinate preserves expectation. In a cross term between
distinct supports we can resample a label present in exactly one of them.
Centering then cancels the entire term.
-/
noncomputable section
open Finset Function MarginalControl MeasureTheory CellTransport
namespace FiniteANOVA

variable {I J : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] {n : ℕ}
    (w : ∀ i, α i → ℝ)

def exchange (i : I) : ((∀ i, α i) × α i) ≃ ((∀ i, α i) × α i) where
  toFun y := (update y.1 i y.2, y.1 i)
  invFun y := (update y.1 i y.2, y.1 i)
  left_inv y := by simp
  right_inv y := by simp

omit [∀ i, Fintype (α i)] in
theorem exchange_mass (y : ∀ i, α i) (i : I) (a : α i) :
    (∏ j, w j (update y i a j)) * w i (y i) = (∏ j, w j (y j)) * w i a := by
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => w j (y j)) (mem_univ i),
    update_self, mul_right_comm]
  have eq := prod_congr (s₁ := univ.erase i) (s₂ := univ.erase i) (f := fun j => w j (update y i a j))
    (g := fun j => w j (y j)) rfl (fun j hj => by dsimp only; rw [update_of_ne (mem_erase.mp hj).1])
  rw [eq]

variable (hw : ∀ i, ∑ a, w i a = 1)
include hw

theorem resample (f : (∀ i, α i) → ℝ) (i : I) :
    (∑ y, (∏ j, w j (y j)) * avg w i f y) =
    ∑ y, (∏ j, w j (y j)) * f y := by
  let r := fun y : (∀ i, α i) × α i => (∏ j, w j (y.1 j)) * w i y.2 * f y.1
  have h := (exchange (α := α) i).sum_comp r
  simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk, r, exchange_mass,
    ← sum_mul, ← mul_sum, hw, mul_one] at h
  simpa only [avg, mul_sum, mul_assoc] using h

variable {g : (∀ i, α i) → (J × Supports I n) → ℝ}

theorem cross (hg : Pieces w g) (b d : J × Supports I n) (h : ¬ b.2.val ⊆ d.2.val) :
    (∑ y, (∏ j, w j (y j)) * (g y b * g y d)) = 0 := by
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h
  rw [← resample w hw (fun y => g y b * g y d) i]
  refine sum_eq_zero fun y _ => ?_
  have e (a : α i) : g (update y i a) d = g y d :=
    hg.dep d _ _ (fun j hj => update_of_ne (fun he : j = i => hi' (he ▸ hj)) _ _)
  simp only [avg, e, ← mul_assoc, ← sum_mul, hg.centered b i hi y, zero_mul, mul_zero]

theorem orthogonal (hg : Pieces w g) (b d : J × Supports I n) (h : b.2 ≠ d.2) :
    (∑ y, (∏ j, w j (y j)) * (g y b * g y d)) = 0 := by
  by_cases sub : b.2.val ⊆ d.2.val
  · have h' : ¬ d.2.val ⊆ b.2.val := fun he => h (Subtype.ext (Subset.antisymm sub he))
    simpa only [mul_comm (g _ d)] using cross w hw hg d b h'
  · exact cross w hw hg b d sub

theorem energy_one (hg : Pieces w g) (j : J) :
    (∑ y, (∏ i, w i (y i)) * (∑ s, g y (j,s)) ^ 2) =
      ∑ y, (∏ i, w i (y i)) * (∑ s, g y (j,s)^2) := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun y s => (∏ i, w i (y i)) * (g y (j,s) * g y (j,s)))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_eq_single_of_mem s (mem_univ s) fun t _ ht =>
    orthogonal w hw hg (j,s) (j,t) ht.symm

theorem energy [Fintype J] (hg : Pieces w g) (G : J → SymbolRows.small α n)
    (total : ∀ y j, ∑ s, g y (j,s) = (G j).val y) :
    (∑ y, (∏ i, w i (y i)) * ∑ j, ((G j).val y)^2) =
      ∑ y, (∏ i, w i (y i)) * sizeSq (g y) := by
  simp only [← total, sizeSq, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm, sum_comm (f := fun y j => ∑ s, (∏ i, w i (y i)) * g y (j,s)^2)]
  refine sum_congr rfl fun j _ => ?_
  simpa only [mul_sum] using energy_one w hw hg j

omit hw in
theorem pull_energy [Fintype J] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (m : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (m i)]
    (U : ∀ i, X i → α i) (hU : ∀ i, Measurable (U i))
    (hg : Pieces (weights m U) g) (G : J → SymbolRows.small α n)
    (total : ∀ y j, ∑ s, g y (j,s) = (G j).val y) :
    (∑ y, ((Measure.pi m).map (joint U)).real {y} * ∑ j, ((G j).val y)^2) =
      ∑ y, ((Measure.pi m).map (joint U)).real {y} * sizeSq (g y) := by
  simp_rw [joint_atom m U hU]
  exact energy (weights m U) (weights_total m U hU) hg G total

end FiniteANOVA

#print axioms FiniteANOVA.resample
#print axioms FiniteANOVA.orthogonal
#print axioms FiniteANOVA.energy
#print axioms FiniteANOVA.pull_energy
