import FiniteANOVATransfer
import ContinuumCentered

/-!
# From a continuous descent to all finite label sets

A coordinatewise transport takes finite centered components to the
full continuous centered space. Thus the same constant obtained from
the continuous descent applies to every finite alphabet and every
measurable transport. No lower bound on atom masses is needed here.
-/
noncomputable section
open Finset Function MeasureTheory MarginalControl CellTransport
namespace FiniteANOVA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {m n : ℕ} {J : Type} [Fintype J]
    {X : Fin m → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

abbrev Index (J : Type) (m n : ℕ) := J × Supports (Fin m) n

theorem integrable {I E S : Type} [Fintype I]
    {f : E → (∀ i, X i) → I → ℝ}
    {K : S → (∀ i, X i) → I → I → ℝ}
    (tree : Continuum.Descends μ f K) (s : S) (x : E) :
    Integrable (fun z => quadratic (K s z) (f x z)) (Measure.pi μ) := by
  cases tree with
  | leaf d =>
    exact CellCoercivity.continuous_integrable _ _
      (fun a b => (d.cont a b).comp (continuous_const.prodMk continuous_id)) (d.field.sq x)
  | step d _ _ _ _ _ =>
    exact CellCoercivity.continuous_integrable _ _
      (fun a b => (d.cont a b).comp (continuous_const.prodMk continuous_id)) (d.field.sq x)

variable [∀ i, IsProbabilityMeasure (μ i)]
    {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

omit [Fintype J] in
theorem pull (T : ∀ i, X i → α i) (ht : ∀ i, Measurable (T i))
    {g : (∀ i, α i) → Index J m n → ℝ} (hg : Pieces (weights μ T) g) :
    Continuum.Centered μ (fun _ => True) (fun i b => i ∈ b.2.val)
      (fun z => g (joint T z)) := by
  refine ⟨pull_sq μ T ht g, Filter.Eventually.of_forall (fun _ _ h => (h trivial).elim), ?_, ?_⟩
  · intro i b hi z t
    rw [joint_update]
    refine hg.dep b _ _ fun j hj => update_of_ne ?_ _ _
    exact fun h => hi (h ▸ hj)
  · intro i b hi
    exact Filter.Eventually.of_forall (pull_centered μ T ht hg b i hi)

variable {E S : Type} {f : E → (∀ i, X i) → Index J m n → ℝ}
    {K : S → (∀ i, X i) → Index J m n → Index J m n → ℝ}

/-- Precisely the decomposition input of `KernelAssembly.Data`, uniformly
over the finite product and all encodings of frozen coordinates. -/
theorem from_descent (tree : Continuum.Descends μ f K)
    (full : Continuum.Full μ (fun _ => True) (fun i b => i ∈ b.2.val) f) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : S) (β : Fin m → Type*) [∀ i, Fintype (β i)]
      [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
      (U : ∀ i, X i → β i), (∀ i, Measurable (U i)) →
      ∀ {A : Type*} (p : Index J m n → Index J m n → (∀ i, β i) → A),
      (∀ b d, KernelAssembly.Freezes (p b d) (b.2.val ∪ d.2.val)) →
      ∀ G : J → SymbolRows.small β n, ∃ g : (∀ i, β i) → Index J m n → ℝ,
        (∀ y j, ∑ k, g y (j,k) = (G j).val y) ∧
        (∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y)) ∧
        Integrable (fun z => quadratic (K s z) (g (joint U z))) (Measure.pi μ) ∧
        c * (∫ z, sizeSq (g (joint U z)) ∂Measure.pi μ) ≤
          ∫ z, quadratic (K s z) (g (joint U z)) ∂Measure.pi μ := by
  obtain ⟨c,hc,hbound⟩ := Continuum.coercive tree
  refine ⟨c,hc,?_⟩
  intro s β _ _ _ U hu A p hp
  refine assemble (weights μ U) p (Measure.pi μ) (joint U) (K s) c
    (weights_total μ U hu) hp ?_
  intro g hg
  obtain ⟨x,hx⟩ := full.onto _ (pull μ U hu hg)
  have he : (fun z => quadratic (K s z) (f x z)) =ᵐ[Measure.pi μ]
      (fun z => quadratic (K s z) (g (joint U z))) :=
    hx.mono fun z h => congrArg (quadratic (K s z)) h
  refine ⟨(integrable μ tree s x).congr he, ?_⟩
  have hn : (fun z => sizeSq (f x z)) =ᵐ[Measure.pi μ] (fun z => sizeSq (g (joint U z))) :=
    hx.mono fun _ h => congrArg sizeSq h
  rw [← integral_congr_ae hn, ← integral_congr_ae he]
  exact hbound s x

end FiniteANOVA

#print axioms FiniteANOVA.integrable
#print axioms FiniteANOVA.pull
#print axioms FiniteANOVA.from_descent
