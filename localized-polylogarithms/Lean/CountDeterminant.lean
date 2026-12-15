import CountRestriction
import PeriodCriterion

noncomputable section
namespace CountRestriction
open scoped Classical TensorProduct
open Module NumberField MeasureTheory RankTower PeriodCriterion

variable (F : Type*) [Field F] [NumberField F]
variable {X E : Type*} [Fintype X] [AddCommGroup E] [Module ℚ E]
section Main
variable {I C A Z R Y K : Type*} [Fintype I] [Fintype C] [Fintype A] [DecidableEq A]
  [MeasurableSpace Z] [AddCommGroup R] [Module ℝ R] [AddCommGroup Y]
  [AddCommGroup K] [Module ℚ K]
  {U W : ℕ → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]

/-- A conditional determinant in weight i+2. The discrete marginal error
is derived from the six local bounds on a finite family of polynomial
tests. The continuous, algebraic and reference regulator inputs remain. -/
theorem determinant (i : ℕ) (η : ℝ)
    (α : I → Type*) [∀ l, Fintype (α l)]
    [MeasurableSpace (∀ l, α l)] [MeasurableSingletonClass (∀ l, α l)]
    (i₀ : I) (t₀ : ∀ l, α l) (π : X → ∀ l, α l) (arg : X → F)
    (near : ∀ x, region F η (arg x)) (μ : Measure Z) [IsFiniteMeasure μ]
    {Elem Fix : Type*} [Fintype Elem] [Fintype Fix] [DecidableEq Fix]
    (model : KernelAssembly.Data (SymbolRows.small α (i+2)) π
      (tests F i arg) C A μ)
    (localData : CountRestriction.Input F model Elem Fix)
    (D : ∀ j, U (j+1) →ₗ[ℚ] U j)
    (S : ∀ j, E →ₗ[ℚ] U j)
    (P : ∀ j, (ℝ ⊗[ℚ] U (j+1)) →ₗ[ℝ] W j)
    (compat : ∀ j, j < i+1 → (D j).comp (S (j+1)) = S j)
    (sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0)
    (e : Basis X ℚ E) (b : Basis (Place F (i+2)) ℝ (W i))
    (c : R) (p : ∀ l, α l → R)
    (d : Lower F i → ℕ) (hd : ∀ j, d j ≤ i+2)
    (B : ∀ j : Lower F i, MultilinearMap ℝ (fun _ : Fin (d j) => R)
      ((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val)))
    (lower : ∀ x, rows S P i ((1:ℝ) ⊗ₜ[ℚ] e x) =
      ∑ j, coefficient F i j (arg x) • B j (fun _ => c + ∑ l, p l (π x l)))
    (upper : ∀ k x, b.coord k (P i ((1:ℝ) ⊗ₜ[ℚ] S (i+1) (e x))) =
      period F (i+2) k (arg x))
    (δ : (X → ℤ) →+ Y)
    (hδ : ∀ z, D i (S (i+1) (lattice e z)) = 0 → (1:ℚ) ⊗ₜ[ℤ] δ z = 0)
    (ψ : δ.ker →+ K) (k : Basis (Place F (i+2)) ℚ K)
    (r : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W i)
    (hreg : ∀ z : δ.ker, r ((1:ℝ) ⊗ₜ[ℚ] ψ z) = ((i+1).factorial:ℝ) •
      P i ((1:ℝ) ⊗ₜ[ℚ] S (i+1) (lattice e z.val)))
    (hborel : ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
      (a:ℝ) * scale F (i+2) * b.det (fun j => r ((1:ℝ) ⊗ₜ[ℚ] k j))) :
    ∃ z : Place F (i+2) → δ.ker,
      (∀ j x, (z j).val x ≠ 0 → region F η (arg x)) ∧
      (∀ j, D i (S (i+1) (lattice e (z j).val)) = 0) ∧
      (∃ basis : Basis (Place F (i+2)) ℚ K, ∀ j, basis j = ψ (z j)) ∧
      (matrix F (i+2) arg (fun j => (z j).val)).det ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (matrix F (i+2) arg (fun j => (z j).val)).det : ℝ) : ℂ) := by
  exact PeriodCriterion.determinant F i η α i₀ t₀ π arg near μ localData.comparison
    D S P compat sep e b c p d hd B lower upper δ hδ ψ k r hreg hborel

end Main
end CountRestriction
#print axioms CountRestriction.determinant
