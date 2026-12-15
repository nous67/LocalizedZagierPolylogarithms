import MarginalControl
import RestrictionRank

/-!
# From conditional marginal comparisons to qualitative restriction

Y is the full discrete product, X indexes its solutions in the prescribed
region, Z is the continuous product and μ its law. The cutoff can be
absorbed into w by squaring it. C indexes the allowed component supports.
The comparison is between normalized kernels on the common product.
-/
noncomputable section
open MeasureTheory Finset MarginalControl
namespace MarginalCriterion

variable {X Y Z J : Type*} [Fintype Y] [Fintype J]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]

structure Comparison (V : Submodule ℝ (Y → ℝ)) (π : X → Y) (f : X → J → ℝ)
    (C A : Type*) [Fintype C] [Fintype A] [DecidableEq A] (μ : Measure Z) where
  T : Z → Y
  measurable : Measurable T
  masses : ∀ y, 0 < (μ.map T).real {y}
  w : Y → ℝ
  F : Y → J → ℝ
  support : ∀ y, w y ≠ 0 → ∃ x, π x = y ∧ F y = f x
  p : (J × C) → (J × C) → Y → A
  H : (J × C) → (J × C) → A → ℝ
  K : Z → (J × C) → (J × C) → ℝ
  marg : ∀ i j a,
    (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (F y i.1 * F y j.1)) =
      H i j a * ∑ y ∈ univ.filter (fun y => p i j y = a), (μ.map T).real {y}
  c : ℝ
  δ : ℝ
  nonneg : 0 ≤ δ
  gap : Fintype.card (J × C) * δ < c
  discrepancy : ∀ᵐ z ∂μ, ∀ i j, |K z i j - H i j (p i j (T z))| ≤ δ
  decompose : ∀ G : J → V, ∃ g : Y → (J × C) → ℝ,
    (∀ y j, ∑ k, g y (j,k) = (G j).val y) ∧
    (∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y)) ∧
    Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
    c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A] {μ : Measure Z}
    [IsFiniteMeasure μ] {V : Submodule ℝ (Y → ℝ)} {π : X → Y} {f : X → J → ℝ}

theorem restrict (d : Comparison V π f C A μ) : RestrictionRank.Restriction V π f := by
  intro G hz
  obtain ⟨g,total,fac,hk,lower⟩ := d.decompose G
  let F := fun y (i : J × C) => d.F y i.1
  have hl := MarginalControl.transfer (μ := μ) d.T d.measurable d.p d.w F g d.H d.K fac
    d.marg hk d.nonneg d.discrepancy lower
  have zero : ∀ y, d.w y ≠ 0 → ∑ i, F y i * g y i = 0 := by
    intro y hy
    obtain ⟨x,rfl,hF⟩ := d.support y hy
    rw [Fintype.sum_prod_type]
    simp only [F, ← Finset.mul_sum, total, hF]
    exact hz x
  have hg := MarginalControl.trivial_kernel _ _ _ _ (sub_pos.mpr d.gap) d.masses hl zero
  funext j
  apply Subtype.ext
  funext y
  change (G j).val y = 0
  rw [← total]
  simp [hg]

end MarginalCriterion
#print axioms MarginalCriterion.restrict
