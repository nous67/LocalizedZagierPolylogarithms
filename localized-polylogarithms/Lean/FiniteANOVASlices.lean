import FiniteANOVAParseval
import FiniteANOVAFrozen
import ContinuumEquation

/-!
# From injectivity for low-coordinate functions to strict positivity

The solution law lives on the free box but need not be absolutely
continuous there. Its marginal identities and the vanishing implication
on sums of functions of few variables suffice. No centering or
quantitative inequality is assumed in that vanishing implication.
-/
noncomputable section
open Finset MeasureTheory MarginalControl
open scoped Classical
namespace FiniteANOVA
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

variable {m n k : ℕ} {J : Type} [Fintype J]

def remaining (e : Fin k ↪ Fin m) (s : Finset (Fin m)) : Finset (Fin k) :=
  univ.filter (fun i => e i ∈ s)

theorem remaining_card (e : Fin k ↪ Fin m) (b : Supports (Fin m) n)
    (hb : fixedSet e ⊆ b.val) : (remaining e b.val).card ≤ n - (fixedSet e).card := by
  have hsub : (remaining e b.val).map e ⊆ b.val \ fixedSet e := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).2,free_not_fixed e i⟩
  rw [← card_map (f := e)]
  exact (card_le_card hsub).trans (live_size e ((),b) hb)

theorem separated (e : Fin k ↪ Fin m) (s t : Supports (Fin m) n)
    (hs : fixedSet e ⊆ s.val) (ht : fixedSet e ⊆ t.val)
    (he : ∀ i, e i ∈ s.val ↔ e i ∈ t.val) : s = t := by
  apply Subtype.ext
  ext j
  by_cases hj : j ∈ univ.map e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact he i
  · have hj' : j ∈ fixedSet e := mem_sdiff.mpr ⟨mem_univ _,hj⟩
    exact iff_of_true (hs hj') (ht hj')

/-- A literal sum of square-integrable functions using at most p
coordinates per summand. Independence is stated on representatives. -/
def SmallField {Y : Fin k → Type} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) (p : ℕ) (g : (∀ i, Y i) → ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (r : C → (∀ i, Y i) → ℝ),
    (∀ z, g z = ∑ c, r c z) ∧
    ∀ c, MemLp (r c) 2 (Measure.pi ν) ∧
      ∃ t : Finset (Fin k), t.card ≤ p ∧ ∀ i, i ∉ t → ∀ z a, r c (Function.update z i a) = r c z

variable {X : Fin m → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i))
    (K : (∀ i, X i) → Index J m n → Index J m n → ℝ)

omit [Fintype J] in
theorem reconstructed_small (e : Fin k ↪ Fin m)
    {v : (∀ j, X (e j)) → Index J m n → ℝ}
    (hv : Continuum.Centered (fun j => μ (e j)) (fun b => fixedSet e ⊆ b.2.val)
      (fun i b => e i ∈ b.2.val) v) (j : J) :
    SmallField (fun i => μ (e i)) (n - (fixedSet e).card)
      (fun z => reconstruct (fun b => fixedSet e ⊆ b.2.val) v z j) := by
  let r := fun (s : Supports (Fin m) n) (z : ∀ j, X (e j)) =>
    if fixedSet e ⊆ s.val then v z (j,s) else 0
  refine ⟨_,inferInstance,r,fun z => ?_,fun s => ?_⟩
  · unfold reconstruct
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : fixedSet e ⊆ s.val <;> simp [r,hs]
  · by_cases hs : fixedSet e ⊆ s.val
    · have he : r s = fun z => v z (j,s) := by funext z; exact if_pos hs
      rw [he]
      refine ⟨hv.sq _,remaining e s.val, remaining_card e s hs,?_⟩
      intro i hi
      exact hv.free i _ (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    · have he : r s = 0 := by funext z; exact if_neg hs
      rw [he]
      exact ⟨MemLp.zero,∅,by simp,fun _ _ _ _ => rfl⟩

/-- The two geometric inputs on each frozen box are the signed marginal
identity and injectivity on sums of functions of at most n - |T| labels.
The sampled columns for all supports of one test are the same. -/
def EquationSlices : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ n →
  ∀ u : (∀ j, X (e j)) → (∀ j, X j), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) →
    ∃ (ν : Measure (∀ j, X (e j))) (f : (∀ j, X (e j)) → J → ℝ),
      Continuum.Equation (fun i => μ (e i)) (fun b => fixedSet e ⊆ b.2.val)
        (fun i b => e i ∈ b.2.val) (fun z => K (u z)) ν id (fun z b => f z b.1) ∧
      ∀ G : J → (∀ j, X (e j)) → ℝ,
        (∀ j, SmallField (fun i => μ (e i)) (n - (fixedSet e).card) (G j)) →
        (∀ᵐ z ∂ν, ∑ j, f z j * G j z = 0) →
        ∀ᵐ z ∂Measure.pi (fun i => μ (e i)), ∀ j, G j z = 0

variable {μ K} [∀ i, IsProbabilityMeasure (μ i)]

theorem EquationSlices.positive (h : EquationSlices μ K) : PositiveSlices μ K := by
  intro k e he u hu hf v hv hp
  obtain ⟨ν,f,eq,inj⟩ := h e he u hu hf
  refine eq.positive hv (fun hz => ?_) hp
  refine zero_energy (fun _ s t => separated e s t) hv ?_
  refine inj (fun j z => reconstruct (fun b => fixedSet e ⊆ b.2.val) v z j)
    (reconstructed_small μ e hv) ?_
  filter_upwards [hz] with z hz'
  rw [Fintype.sum_prod_type] at hz'
  refine Eq.trans ?_ hz'
  refine sum_congr rfl fun j _ => ?_
  rw [reconstruct, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : fixedSet e ⊆ s.val <;> simp [hs]

end FiniteANOVA
#print axioms FiniteANOVA.remaining_card
#print axioms FiniteANOVA.reconstructed_small
#print axioms FiniteANOVA.EquationSlices.positive
