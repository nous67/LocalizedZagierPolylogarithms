import FiniteANOVASlices
import FiniteANOVAMap
import ContinuumTruncation

/-!
# Frozen slices via bounded cylinder tests

The signed identities are only needed on bounded tests of the union of
two live supports. All remaining conditions in this module concern
ordinary sums of functions on the free labels.
-/
noncomputable section
open Finset MeasureTheory MarginalControl
open scoped Classical
namespace FiniteANOVA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

variable {m n : ℕ} {J : Type} [Fintype J]
    {X : Fin m → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i))
    (K : (∀ i, X i) → Index J m n → Index J m n → ℝ)

def InjectiveOn {k : ℕ} (e : Fin k ↪ Fin m)
    (ν : Measure (∀ i, X (e i))) (f : (∀ i, X (e i)) → J → ℝ) (n : ℕ) :=
  ∀ G : J → (∀ j, X (e j)) → ℝ,
    (∀ j, SmallField (fun i => μ (e i)) (n - (fixedSet e).card) (G j)) →
    (∀ᵐ z ∂ν, ∑ j, f z j * G j z = 0) →
    ∀ᵐ z ∂Measure.pi (fun i => μ (e i)), ∀ j, G j z = 0

def BoundedSlices : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ n →
  ∀ u : (∀ j, X (e j)) → (∀ j, X j), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) →
    ∃ (ν : Measure (∀ j, X (e j))) (f : (∀ j, X (e j)) → J → ℝ),
      Continuum.CylinderTests (fun i => μ (e i)) (fun b => fixedSet e ⊆ b.2.val)
        (fun i b => e i ∈ b.2.val) (fun z => K (u z)) ν id (fun z b => f z b.1) ∧
      InjectiveOn μ e ν f n

variable {μ K} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]

theorem BoundedSlices.equation (h : BoundedSlices μ K)
    (hc : ∀ a b, Continuous (fun z => K z a b)) : EquationSlices μ K := by
  intro k e he u hu hf
  obtain ⟨ν,f,eq,inj⟩ := h e he u hu hf
  have hne : ∀ i, Nonempty (X i) := fun i =>
    ⟨Classical.choose ((show ∀ᵐ _ ∂μ i, True from Filter.Eventually.of_forall (fun _ => trivial)).exists)⟩
  let x : ∀ i, X (e i) := fun i => Classical.choice (hne _)
  have hcont := slice_continuous e u hu hf x
  exact ⟨ν,f,eq.equation (fun a b => (hc a b).comp hcont),inj⟩

theorem BoundedSlices.positive (h : BoundedSlices μ K)
    (hc : ∀ a b, Continuous (fun z => K z a b)) : PositiveSlices μ K :=
  EquationSlices.positive (h.equation hc)

end FiniteANOVA
#print axioms FiniteANOVA.BoundedSlices.positive
