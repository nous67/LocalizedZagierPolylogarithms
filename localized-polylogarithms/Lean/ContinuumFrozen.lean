import ContinuumForm

/-!
# From pointwise strict positivity to uniform coercivity

For each tuple of frozen coordinates one only needs strict positivity
on the corresponding centered functions of nonzero energy. No lower
constant, Hilbert realization, or restriction operator is an input.
The hypotheses at all nodes use a single symmetric continuous root
kernel. The same positive constant works over the whole parameter space.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
namespace Continuum
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000

variable {I : Type} [Fintype I] {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin n → I → Prop}
    {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}

def Strict (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin n → I → Prop)
    (K : S → (∀ j, X j) → I → I → ℝ) : Prop :=
  ∀ s v, Centered μ live dep v → 0 < (∫ z, sizeSq (v z) ∂Measure.pi μ) →
    0 < ∫ z, quadratic (K s z) (v z) ∂Measure.pi μ

/-- It suffices to check positivity down to nodes whose live supports
are all empty. The parameter space grows by one factor at each step. -/
inductive Frozen {I : Type} [Fintype I] : {n : ℕ} → {X : Fin n → Type} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    (live : I → Prop) → (dep : Fin n → I → Prop) →
    {S : Type} → (K : S → (∀ j, X j) → I → I → ℝ) → Prop where
  | leaf {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin n → I → Prop}
      {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}
      (strict : Strict μ live dep K) (empty : ∀ a, live a → ∀ i, ¬dep i a) :
      Frozen μ live dep K
  | step {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin (n+1) → I → Prop}
      {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}
      (strict : Strict μ live dep K)
      (child : ∀ i, Frozen (fun j => μ (i.succAbove j))
        (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j))
        (fun (p : S × X i) y => K p.1 (insert X i (y,p.2)))) :
      Frozen μ live dep K

end Continuum
#print axioms Continuum.Strict
#print axioms Continuum.Frozen
