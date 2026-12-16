import LocalizationCriterion
import FiniteANOVATransfer

/-!
Matrix-valued extension of the main project's marginal transfer.
Summing the row kernels before applying the lower bound permits
individual rows to have large kernels. The error depends only on
the number of pieces, independently of the alphabet sizes.
-/
open MeasureTheory Finset MarginalControl FiniteANOVA
noncomputable section
namespace ArithmeticLocalization

variable {I B J R Y L U Z : Type} {n : ℕ}

theorem Low.small {f : (I → B) → ℝ} (h : Low n f) :
    f ∈ SymbolRows.small (fun _ : I => B) n := by
  induction h with
  | localTerm s hs g hg => exact Submodule.subset_span ⟨s,hs,hg⟩
  | add _ _ hf hg => exact Submodule.add_mem _ hf hg

section Kernel
variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype L] [Fintype R] [Fintype U] [DecidableEq U] [MeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ]

theorem matrix_kernel (T : Z → Y) (ht : Measurable T)
    (hm : ∀ y, 0 < (μ.map T).real {y})
    (p : L → L → Y → U) (w : Y → ℝ) (f : R → Y → L → ℝ) (g : Y → L → ℝ)
    (H : R → L → L → U → ℝ) (K : Z → L → L → ℝ)
    (fac : ∀ i j, ∃ h : U → ℝ, ∀ y, g y i * g y j = h (p i j y))
    (marg : ∀ r i j a, (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (f r y i * f r y j))
      = H r i j a * ∑ y ∈ univ.filter (fun y => p i j y = a), (μ.map T).real {y})
    (hk : Integrable (fun z => quadratic (K z) (g (T z))) μ)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hgap : Fintype.card L * δ < c)
    (hd : ∀ᵐ z ∂μ, ∀ i j, |K z i j - ∑ r, H r i j (p i j (T z))| ≤ δ)
    (lower : c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ)
    (zero : ∀ r y, w y ≠ 0 → ∑ i, f r y i * g y i = 0) :
    ∀ y i, g y i = 0 := by
  let m := fun y => (μ.map T).real {y}
  let D := fun y i j => ∑ r, H r i j (p i j y)
  have row (r : R) :
      ∑ y, m y * quadratic (fun i j => H r i j (p i j y)) (g y) = 0 := by
    rw [← disintegrate p w m (f r) g (H r) fac (marg r)]
    refine sum_eq_zero fun y _ => ?_
    by_cases h : w y = 0
    · simp [h]
    · simp [zero r y h]
  have split (y : Y) : quadratic (D y) (g y) =
      ∑ r, quadratic (fun i j => H r i j (p i j y)) (g y) := by
    simp only [D,quadratic,sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun r i =>
      ∑ j, H r i j (p i j y) * (g y i * g y j))]
    exact sum_congr rfl fun i _ => sum_comm
  have hz : (∫ z, quadratic (D (T z)) (g (T z)) ∂μ) = 0 := by
    rw [push T ht (fun y => quadratic (D y) (g y))]
    simp only [split,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun r _ => row r
  have h₂ (i : L) : MemLp (fun z => g (T z) i) 2 μ := by
    have hi := finite_pullback (μ := μ) T ht (fun y => g y i)
    exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
      (finite_pullback T ht (fun y => (g y i)^2))
  have hD := finite_pullback (μ := μ) T ht (fun y => quadratic (D y) (g y))
  have hb := discrepancy (fun z => g (T z)) K (fun z => D (T z)) h₂ hk hD hδ hd
  rw [hz,sub_zero] at hb
  have he : (c - Fintype.card L * δ) * (∑ y, m y * sizeSq (g y)) ≤ 0 := by
    have e : (∫ z, sizeSq (g (T z)) ∂μ) = ∑ y, m y * sizeSq (g y) :=
      push T ht (fun y => sizeSq (g y))
    rw [← e]
    linarith only [lower,(abs_le.mp hb).2]
  exact trivial_kernel m 0 0 g (sub_pos.mpr hgap) hm (by simpa using he) (by simp)
end Kernel

section GridConstruction
variable {ι A E : Type} [Fintype I] [DecidableEq I] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype J] [Fintype R]
    [Fintype U] [DecidableEq U] [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

/-- Build the restriction part of a grid from corrected marginal
comparisons and an L² lower bound on the centered pieces. The
support condition sees the matrix only at actual solutions. -/
def gridOfMarginals (D : Samples ι A J R) (n : ℕ) (pos : E → I → B) (sample : E → A)
    (weight : (I → B) → Point ι) (agree : ∀ e, weight (pos e) = D.z (sample e))
    (add : ∀ j, Low 1 (fun m => weight m j))
    (T : Z → I → B) (ht : Measurable T) (hm : ∀ y, 0 < (μ.map T).real {y})
    (v : I → B → ℝ) (hv : ∀ i, ∑ a, v i a = 1)
    (w : (I → B) → ℝ) (F : R → (I → B) → J → ℝ)
    (support : ∀ y, w y ≠ 0 → ∃ e, pos e = y ∧ ∀ r t,
        (∑ j, F r y j * t j) = D.obs (sample e) t r)
    (p : (J × Supports I n) → (J × Supports I n) → (I → B) → U)
    (hp : ∀ i j, KernelAssembly.Freezes (p i j) (i.2.val ∪ j.2.val))
    (H : R → (J × Supports I n) → (J × Supports I n) → U → ℝ)
    (K : Z → (J × Supports I n) → (J × Supports I n) → ℝ)
    (marg : ∀ r i j a, (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (F r y i.1 * F r y j.1))
      = H r i j a * ∑ y ∈ univ.filter (fun y => p i j y = a), (μ.map T).real {y})
    {δ c : ℝ} (hδ : 0 ≤ δ) (hgap : Fintype.card (J × Supports I n) * δ < c)
    (hd : ∀ᵐ z ∂μ, ∀ i j, |K z i j - ∑ r, H r i j (p i j (T z))| ≤ δ)
    (lower : ∀ g : (I → B) → (J × Supports I n) → ℝ, Pieces (α := fun _ => B) v g →
      Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
      c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ) :
    Grid D n where
  I := I
  B := B
  E := E
  pos := pos
  sample := sample
  weight := weight
  agree := agree
  additive := add
  restrict := by
    intro f hf hz
    let G : J → SymbolRows.small (fun _ : I => B) n := fun j => ⟨f j,(hf j).small⟩
    obtain ⟨g,total,fac,hk,hl⟩ :=
      FiniteANOVA.assemble (α := fun _ : I => B) v p μ T K c hv hp lower G
    have hg : ∀ y i, g y i = 0 := by
      apply matrix_kernel T ht hm p w (fun r y i => F r y i.1) g H K fac marg hk hδ hgap hd hl
      intro r y hy
      obtain ⟨e,rfl,h⟩ := support y hy
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,total]
      exact (h r _).trans (congrFun (hz e) r)
    intro j m
    change (G j).val m = 0
    rw [← total]
    simp [hg]
end GridConstruction

end ArithmeticLocalization
#print axioms ArithmeticLocalization.matrix_kernel
#print axioms ArithmeticLocalization.gridOfMarginals
