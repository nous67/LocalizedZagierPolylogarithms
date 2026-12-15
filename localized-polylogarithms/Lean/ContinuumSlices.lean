import ContinuumContinuous
import FiniteANOVACylinders

/-!
# Continuous cylinder tests on frozen coordinates

Finite solution measures with bounded unweighted projections and the
signed identities on continuous tests suffice for the positivity step.
-/
noncomputable section
open Finset MeasureTheory MarginalControl
open scoped Classical
namespace FiniteANOVA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

variable {m n : ℕ} {J : Type} [Fintype J]
    {X : Fin m → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MetricSpace (X i)]
    (μ : ∀ i, Measure (X i))
    (K : (∀ i, X i) → Index J m n → Index J m n → ℝ)

def ContinuousSlices : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ n →
  ∀ u : (∀ j, X (e j)) → (∀ j, X j), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) →
    ∃ (ν : Measure (∀ j, X (e j))) (f : (∀ j, X (e j)) → J → ℝ),
      IsFiniteMeasure ν ∧
      Continuum.ContinuousTests (fun i => μ (e i)) (fun b => fixedSet e ⊆ b.2.val)
        (fun i b => e i ∈ b.2.val) (fun z => K (u z)) ν (fun z b => f z b.1) ∧
      InjectiveOn μ e ν f n

variable {μ K} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, BorelSpace (X i)] [∀ i, CompactSpace (X i)]

theorem ContinuousSlices.bounded (h : ContinuousSlices μ K)
    (hc : ∀ a b, Continuous (fun z => K z a b)) : BoundedSlices μ K := by
  intro k e he u hu hf
  obtain ⟨ν,f,hfinite,eq,inj⟩ := h e he u hu hf
  have hne : ∀ i, Nonempty (X i) := fun i =>
    ⟨Classical.choose ((show ∀ᵐ _ ∂μ i, True from Filter.Eventually.of_forall (fun _ => trivial)).exists)⟩
  let x : ∀ i, X (e i) := fun i => Classical.choice (hne _)
  have hcont := slice_continuous e u hu hf x
  exact ⟨ν,f,eq.cylinders (fun a b => (hc a b).comp hcont),inj⟩

theorem ContinuousSlices.positive (h : ContinuousSlices μ K)
    (hc : ∀ a b, Continuous (fun z => K z a b)) : PositiveSlices μ K :=
  BoundedSlices.positive (h.bounded hc) hc

end FiniteANOVA
#print axioms FiniteANOVA.ContinuousSlices.positive
