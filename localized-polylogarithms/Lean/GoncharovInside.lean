import GoncharovSimultaneous

/-!
# Rational descent with uncompressed target coordinates

The codomain may be a product of full tensor powers, while the expected
range is in the subspace spanned by pure powers and alternating blocks.
There is no surjectivity hypothesis. Containment in the expected space
and injectivity suffice. In fact we deduce equality of the range.
-/
noncomputable section
open NumberField PeriodCriterion GoncharovSample DepthLift DirectSymbol
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3400

variable {M V J : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup V] [Module ℝ V]

theorem descend_inside (u : J → M) (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (S : Submodule ℝ V) (hs : LinearMap.range A ≤ S)
    (he : Submodule.span ℝ (Set.range fun x => A ((1:ℝ) ⊗ₜ[ℚ] u x)) = S) :
    LinearMap.range A = S ∧ Submodule.span ℚ (Set.range u) = ⊤ := by
  have h : Submodule.map A (Submodule.span ℝ (Set.range fun x => (1:ℝ) ⊗ₜ[ℚ] u x)) = S := by
    rw [Submodule.map_span,← Set.range_comp]
    exact he
  have ha : LinearMap.range A = S := by
    refine le_antisymm hs ?_
    rw [← h,← Submodule.map_top]
    exact Submodule.map_mono le_top
  refine ⟨ha, rational_span (LinearMap.id : (ℝ ⊗[ℚ] M) →ₗ[ℝ] (ℝ ⊗[ℚ] M))
    Function.injective_id u ?_⟩
  apply Submodule.map_injective_of_injective hA
  rw [Submodule.map_top,ha]
  exact h

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (H : Rows (i+2) (PeriodCriterion.Index F i) (RealLog F × RealLog F) V)
    (haff : ∀ j r, AffineFirst (H j r))

def diagonalSpace : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ j r x, H j r (fun _ => x) = v}

include haff hη in
theorem range_and_span (u : Points F η → M)
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (hs : LinearMap.range A ≤ diagonalSpace F i H)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i (canonical F) H x.val) :
    LinearMap.range A = diagonalSpace F i H ∧ Submodule.span ℚ (Set.range u) = ⊤ := by
  apply descend_inside u A hA _ hs
  rw [funext ha]
  exact simultaneous_real F i hη H haff

end Goncharov
#print axioms Goncharov.descend_inside
#print axioms Goncharov.range_and_span
