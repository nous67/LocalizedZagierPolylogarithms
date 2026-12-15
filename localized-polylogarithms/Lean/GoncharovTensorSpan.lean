import GoncharovTensorRows
import GoncharovInside

/-!
# Simultaneous spanning in the actual exterior and tensor blocks

Within the ambient powers, symmetric tails mean the spans of pure
powers. The exterior block uses the span of (q ∧ p) ⊗ p^r. We use
these spans directly, with a separate insertion for each weight,
place and degree. Unused slots in the ambient product are zero.
-/
noncomputable section
open NumberField PeriodCriterion GoncharovSample DirectSymbol
open scoped Classical TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 3800

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

/-- One coordinate at a time, in weight r for the bottom and
weight m+r for a period test of weight m. -/
def blocks : Set (Target F i) :=
  {v | (∃ (r : Deg i) (q p : RealLog F), 2 ≤ r.val ∧
    putBottom F i r (bottom (r.val-2) q p) = v) ∨
    (∃ (j : PeriodCriterion.Index F i) (r : Deg i) (p : RealLog F),
    j ≠ base F i ∧ weight F i j + r.val ≤ i+2 ∧ putTail F i j r (pure r.val p) = v)}

def space : Submodule ℝ (Target F i) := Submodule.span ℝ (blocks F i)

omit [NumberField F] in
theorem identify :
    Goncharov.diagonalSpace F i (rows F i) = space F i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,r,⟨q,p⟩,rfl⟩
    rw [rows_diag]
    by_cases hj : j = base F i
    · rw [if_pos hj]
      by_cases hr : 2 ≤ r.val
      · rw [if_pos hr]
        exact Submodule.subset_span (s := blocks F i) (Or.inl ⟨r,q,p,hr,rfl⟩)
      · rw [if_neg hr,map_zero]
        exact Submodule.zero_mem _
    · rw [if_neg hj]
      by_cases hr : weight F i j + r.val ≤ i+2
      · rw [if_pos hr]
        exact Submodule.subset_span (s := blocks F i) (Or.inr ⟨j,r,p,hj,hr,rfl⟩)
      · rw [if_neg hr]
        exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ (⟨r,q,p,hr,rfl⟩|⟨j,r,p,hj,hr,rfl⟩)
    · unfold Goncharov.diagonalSpace
      apply Submodule.subset_span
      refine ⟨base F i,r,(q,p),?_⟩
      rw [rows_diag,if_pos rfl,if_pos hr]
    · unfold Goncharov.diagonalSpace
      apply Submodule.subset_span
      refine ⟨j,r,(0,p),?_⟩
      rw [rows_diag,if_neg hj,if_pos hr]

def matrixColumn (x : F) := Goncharov.column F i (canonical F) (rows F i) x

include hη
theorem simultaneous :
    Submodule.span ℝ (Set.range fun x : Goncharov.Points F η => matrixColumn F i x.val) =
      space F i :=
  (Goncharov.simultaneous_real F i hη (rows F i) (affine F i)).trans (identify F i)

theorem rational {M : Type*} [AddCommGroup M] [Module ℚ M] (u : Goncharov.Points F η → M)
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = matrixColumn F i x.val) :
    LinearMap.range A = space F i ∧ Submodule.span ℚ (Set.range u) = ⊤ := by
  apply Goncharov.descend_inside u A hA _ hh
  rw [funext ha]
  exact simultaneous F i hη

end GoncharovTensor
#print axioms GoncharovTensor.identify
#print axioms GoncharovTensor.simultaneous
#print axioms GoncharovTensor.rational
