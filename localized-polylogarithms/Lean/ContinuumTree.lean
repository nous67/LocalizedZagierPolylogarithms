import ContinuumAverages

/-!
# Uniform coercivity for centered component spaces

At each node one supplies a realization of the full space of centered
components and an injective measurement with the displayed marginal
pairing. A child uses the same kernel, moving one coordinate to the
parameter space. Its live indices are exactly those live indices that
involved this coordinate. Leaves may stop as soon as every remaining
support is empty. All assertions about averaging, residuals, freezing
and finite-dimensionality are consequences.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open Function (update)
namespace Continuum
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

variable {I : Type} [Fintype I] {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {live : I → Prop} {dep : Fin n → I → Prop}
    {v : (∀ j, X j) → I → ℝ} {E : Type} {g : E → (∀ j, X j) → I → ℝ}

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem Centered.constant (h : Centered μ live dep v) (a : I)
    (ha : ∀ i, ¬dep i a) (z w : ∀ j, X j) : v z a = v w a := by
  suffices ∀ s : Finset (Fin n), ∀ y : ∀ j, X j, (∀ j, j ∉ s → y j = w j) → v y a = v w a by
    exact this univ z (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    rw [show y = w from funext fun i => hy i (notMem_empty _)]
  | @insert i s _ ih =>
    intro y hy
    refine (h.free i a (ha i) y (w i)).symm.trans (ih _ ?_)
    intro j hj
    by_cases he : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne he _ _).trans (hy j (by simp [he,hj]))

theorem Full.finite [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Full μ live dep g) (hf : Realization (Measure.pi μ) g)
    (empty : ∀ a, live a → ∀ i, ¬dep i a) : FiniteDimensional ℝ E := by
  classical
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hr : FiniteDimensional ℝ (LinearMap.range P.toLinearMap) := by
    refine CellCoercivity.finite_rank P _ _ hf.energy hf.add hf.smul
      (fun _ => ()) (fun _ => by simp) ?_
    intro x
    obtain ⟨w,hw⟩ := (d.lift x).pad.exists
    refine ⟨fun _ => g x w,?_⟩
    filter_upwards [(d.lift x).pad] with z hz
    funext a
    by_cases ha : live a
    · exact (d.lift x).constant a (empty a ha) z w
    · exact (hz a ha).trans (hw a ha).symm
  exact FiniteDimensional.of_surjective (LinearMap.range P.toLinearMap).subtype
    (fun x => ⟨⟨x, x, rfl⟩,rfl⟩)

/-- A tree of full centered spaces. No numerical bound is supplied, even at leaves. -/
inductive Tree {I : Type} [Fintype I] : {n : ℕ} → {X : Fin n → Type} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    (live : I → Prop) → (dep : Fin n → I → Prop) →
    {E : Type} → (g : E → (∀ j, X j) → I → ℝ) →
    {S : Type} → (K : S → (∀ j, X j) → I → I → ℝ) → Prop where
  | leaf {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
      [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
      {live : I → Prop} {dep : Fin n → I → Prop}
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {g : E → (∀ j, X j) → I → ℝ} {S : Type} [TopologicalSpace S] [CompactSpace S]
      {K : S → (∀ j, X j) → I → I → ℝ}
      (d : Model μ g K) (full : Full μ live dep g) (empty : ∀ a, live a → ∀ i, ¬dep i a) :
        Tree μ live dep g K
  | step {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
      [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
      {live : I → Prop} {dep : Fin (n+1) → I → Prop}
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {g : E → (∀ j, X j) → I → ℝ} {S : Type} [TopologicalSpace S] [CompactSpace S]
      {K : S → (∀ j, X j) → I → I → ℝ}
      (d : Model μ g K) (full : Full μ live dep g)
      {F : Fin (n+1) → Type} (f : ∀ i, F i → Rest X i → I → ℝ)
      (child : ∀ i, Tree (fun j => μ (i.succAbove j))
        (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j)) (f i)
        (fun (p : S × X i) y => K p.1 (insert X i (y,p.2)))) : Tree μ live dep g K

variable {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Tree.full (tree : Tree μ live dep g K) : Full μ live dep g := by
  cases tree with
  | leaf _ h _ => exact h
  | step _ h _ _ => exact h

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Tree.descends (tree : Tree μ live dep g K) : Descends μ g K := by
  induction tree with
  | leaf d h he =>
    haveI := h.finite d.field he
    exact .leaf d
  | step d h f child ih =>
    exact .step d h.supports h.stable f (fun i => h.slice i (child i).full) ih

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Tree.coercive (tree : Tree μ live dep g K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s x,
      γ * (∫ z, sizeSq (g x z) ∂Measure.pi μ) ≤
        ∫ z, quadratic (K s z) (g x z) ∂Measure.pi μ :=
  Continuum.coercive tree.descends

end Continuum
#print axioms Continuum.Full.finite
#print axioms Continuum.Tree.descends
#print axioms Continuum.Tree.coercive
