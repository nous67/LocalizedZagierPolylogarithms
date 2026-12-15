import ContinuumRestriction

/-!
# The downward induction for uniform coercivity

Each child may use a different Hilbert space, with zero components
padding the fixed list of indices. The kernel is restricted by literally
moving one variable into the compact parameter. No numerical estimate
or continuity of the measurement spaces is required of a child.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open scoped InnerProductSpace
namespace Continuum
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

/-- Measured fields for the kernel at one node. -/
structure Model {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    [∀ i, TopologicalSpace (X i)] (μ : ∀ i, Measure (X i))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type} [Fintype I] (g : E → (∀ j, X j) → I → ℝ)
    {S : Type} [TopologicalSpace S] (K : S → (∀ j, X j) → I → I → ℝ) where
  field : Realization (Measure.pi μ) g
  cont : ∀ a b, Continuous (fun p : S × (∀ j, X j) => K p.1 p.2 a b)
  G : S → Type
  [normed : ∀ s, NormedAddCommGroup (G s)]
  [ip : ∀ s, InnerProductSpace ℝ (G s)]
  T : ∀ s, E →L[ℝ] G s
  inj : ∀ s, Function.Injective (T s)
  pair : ∀ s x y, inner ℝ (T s x) (T s y) =
      ∫ z, bilinear (K s z) (g x z) (g y z) ∂Measure.pi μ

attribute [local instance] Model.normed Model.ip

/-- A finite tree of frozen problems. Leaves are finite-dimensional.
The only inter-level condition is that active slices have representatives
in the child domain. The child kernel is determined, not chosen. -/
inductive Descends {I : Type} [Fintype I] : {n : ℕ} → {X : Fin n → Type} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    {E : Type} → (g : E → (∀ j, X j) → I → ℝ) →
    {S : Type} → (K : S → (∀ j, X j) → I → I → ℝ) → Prop where
  | leaf {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
      [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {g : E → (∀ j, X j) → I → ℝ} {S : Type} [TopologicalSpace S] [CompactSpace S]
      {K : S → (∀ j, X j) → I → I → ℝ}
      (d : Model μ g K) : Descends μ g K
  | step {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
      [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {g : E → (∀ j, X j) → I → ℝ} {S : Type} [TopologicalSpace S] [CompactSpace S]
      {K : S → (∀ j, X j) → I → I → ℝ}
      (d : Model μ g K) {active : Fin (n+1) → I → Prop} (hs : Supports active g)
      (stable : ∀ c : ∀ i, Cells (μ i), Stable c g)
      {F : Fin (n+1) → Type} (f : ∀ i, F i → Rest X i → I → ℝ)
      (slice : ∀ i x, ∀ᵐ r ∂μ i,
        (∀ᵐ y ∂others μ i, ∀ a, ¬active i a → g x (insert X i (y,r)) a = 0) →
        ∃ u, ∀ᵐ y ∂others μ i, f i u y = g x (insert X i (y,r)))
      (child : ∀ i, Descends (fun j => μ (i.succAbove j)) (f i)
        (fun (p : S × X i) y => K p.1 (insert X i (y,p.2)))) : Descends μ g K

theorem coercive {I : Type} [Fintype I] {n : ℕ} {X : Fin n → Type}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {E : Type} {g : E → (∀ j, X j) → I → ℝ}
    {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}
    (tree : Descends μ g K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s x,
      γ * (∫ z, sizeSq (g x z) ∂Measure.pi μ) ≤
        ∫ z, quadratic (K s z) (g x z) ∂Measure.pi μ := by
  induction tree with
  | leaf d =>
    simp only [d.field.energy]
    refine CellCoercivity.uniform _ _ d.field.sq d.field.energy _ d.cont
      (fun s x => continuous_integrable _ _
        (fun i j => (d.cont i j).comp (continuous_const.prodMk continuous_id)) (d.field.sq x)) ?_
    intro s
    obtain ⟨γ,hp,hg⟩ := CellCoercivity.base (d.T s) (d.inj s)
    exact ⟨γ,hp,fun x => (hg x).trans_eq
      ((real_inner_self_eq_norm_sq _).symm.trans (d.pair s x x))⟩
  | step d hs stable f slice child ih =>
    simp only [d.field.energy]
    choose b hb hl using ih
    obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
    refine uniform d.field hs stable _ d.cont d.T d.inj d.pair (hb i₀) ?_
    intro s i x
    filter_upwards [slice i x] with r hr ha
    obtain ⟨u,hu⟩ := hr ha
    have he := hl i (s,r) u
    have hn : 0 ≤ ∫ z, sizeSq (f i u z) ∂others ‹_› i := by
      exact integral_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    refine le_trans ?_ (le_trans ((mul_le_mul_of_nonneg_right (hmin i (mem_univ i)) hn).trans he) ?_)
    · apply le_of_eq
      congr 1
      exact integral_congr_ae (hu.mono fun _ h => congrArg sizeSq h.symm)
    · apply le_of_eq
      exact integral_congr_ae (hu.mono fun _ h => congrArg (quadratic _) h)

end Continuum
#print axioms Continuum.coercive
