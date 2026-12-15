import ContinuumL2

/-!
# Orthogonality on the continuous product after freezing

Among the surviving components with the same test index, different
supports differ at a free coordinate. One component has zero mean in
that coordinate and the other is independent of it. This suffices for
the sum of the squares of the reconstructed functions to have integral
equal to the energy of the whole field.
-/
noncomputable section
open Finset MeasureTheory MarginalControl
namespace FiniteANOVA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {J C : Type} [Fintype J] [Fintype C] {live : J × C → Prop}
    {dep : Fin k → J × C → Prop} {v : (∀ j, X j) → J × C → ℝ}

omit [Fintype J] [Fintype C] in
theorem mixed_zero (hv : Continuum.Centered μ live dep v) (a b : J × C)
    (i : Fin k) (ha : dep i a) (hb : ¬dep i b) :
    (∫ z, v z a * v z b ∂Measure.pi μ) = 0 := by
  let r := fun p : (∀ j, X j) × X i => Function.update p.1 i p.2
  let f := fun z => v z a * v z b
  have hp := Continuum.Canonical.replace μ i
  have hi : Integrable f (Measure.pi μ) := (hv.sq a).integrable_mul (hv.sq b)
  have hm : AEStronglyMeasurable f (((Measure.pi μ).prod (μ i)).map r) := by
    rw [show ((Measure.pi μ).prod (μ i)).map r = Measure.pi μ from hp.map_eq]
    exact hi.aestronglyMeasurable
  have eq : (∫ p, f (r p) ∂(Measure.pi μ).prod (μ i)) = ∫ z, f z ∂Measure.pi μ :=
    (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
  change (∫ z, f z ∂Measure.pi μ) = 0
  have hri : Integrable (fun p => f (r p)) ((Measure.pi μ).prod (μ i)) :=
    ((hv.sq a).comp_measurePreserving hp).integrable_mul ((hv.sq b).comp_measurePreserving hp)
  rw [← eq, integral_prod _ hri]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hv.centered i a ha] with z hz
  simp only [r, f, hv.free i b hb, integral_mul_const, hz, zero_mul]

variable (sep : ∀ (j : J) (s t : C), live (j,s) → live (j,t) →
      (∀ i, dep i (j,s) ↔ dep i (j,t)) → s = t)
include sep

omit [Fintype J] [Fintype C] in
theorem off_zero (hv : Continuum.Centered μ live dep v) (j : J) {s t : C} (hst : s ≠ t) :
    (∫ z, v z (j,s) * v z (j,t) ∂Measure.pi μ) = 0 := by
  by_cases hs : live (j,s)
  · by_cases ht : live (j,t)
    · have hn : ¬ ∀ i, dep i (j,s) ↔ dep i (j,t) := fun h => hst (sep j s t hs ht h)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      by_cases ha : dep i (j,s)
      · exact mixed_zero hv _ _ i ha (fun h => hi (iff_of_true ha h))
      · have hb : dep i (j,t) := by by_contra h; exact hi (iff_of_false ha h)
        simpa only [mul_comm (v _ (j,t))] using mixed_zero hv _ _ i hb ha
    · refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hv.pad] with z hz
      simp [hz _ ht]
  · refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hv.pad] with z hz
    simp [hz _ hs]

omit [Fintype J] in
theorem parseval_one (hv : Continuum.Centered μ live dep v) (j : J) :
    (∫ z, (∑ s, v z (j,s)) ^ 2 ∂Measure.pi μ) =
      ∫ z, ∑ s, v z (j,s)^2 ∂Measure.pi μ := by
  have hi (s t : C) : Integrable (fun z => v z (j,s) * v z (j,t)) (Measure.pi μ) :=
    (hv.sq _).integrable_mul (hv.sq _)
  simp only [sq, sum_mul_sum]
  rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ (fun t _ => hi s t)),
    integral_finset_sum _ (fun s _ => hi s s)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun t _ => hi s t)]
  exact sum_eq_single_of_mem s (mem_univ s) fun t _ ht => off_zero sep hv j ht.symm

theorem parseval (hv : Continuum.Centered μ live dep v) :
    (∫ z, ∑ j, (∑ s, v z (j,s)) ^ 2 ∂Measure.pi μ) =
      ∫ z, sizeSq (v z) ∂Measure.pi μ := by
  have hi (j : J) : MemLp (fun z => ∑ s, v z (j,s)) 2 (Measure.pi μ) :=
    memLp_finset_sum _ (fun s _ => hv.sq _)
  simp only [sizeSq, Fintype.sum_prod_type]
  rw [integral_finset_sum _ (fun j _ => (hi j).integrable_sq),
    integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun s _ => (hv.sq (j,s)).integrable_sq))]
  exact sum_congr rfl fun j _ => parseval_one sep hv j

open scoped Classical

omit sep in
def reconstruct (live : J × C → Prop) (v : (∀ j, X j) → J × C → ℝ)
    (z : ∀ j, X j) (j : J) :=
  ∑ s, if live (j,s) then v z (j,s) else 0

theorem zero_energy (hv : Continuum.Centered μ live dep v)
    (hz : ∀ᵐ z ∂Measure.pi μ, ∀ j, reconstruct live v z j = 0) :
    (∫ z, sizeSq (v z) ∂Measure.pi μ) = 0 := by
  rw [← parseval sep hv]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hz, hv.pad] with z h hp
  refine sum_eq_zero fun j _ => ?_
  have he : (∑ s, v z (j,s)) = reconstruct live v z j := by
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : live (j,s)
    · exact (if_pos hs).symm
    · exact (hp _ hs).trans (if_neg hs).symm
  rw [he, h j, sq, zero_mul]

end FiniteANOVA
#print axioms FiniteANOVA.parseval
#print axioms FiniteANOVA.zero_energy
