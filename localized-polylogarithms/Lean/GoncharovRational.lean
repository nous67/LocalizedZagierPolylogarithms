import Mathlib

/-!
# Descent of real spanning to rational spanning

Pass first through the injective real coordinate map. A rational linear
functional that kills the generators then vanishes after base change,
so it must already vanish over the rationals.
-/

noncomputable section
open Module
open scoped TensorProduct
namespace Goncharov

variable {X K V : Type*} [AddCommGroup K] [Module ℚ K] [AddCommGroup V] [Module ℝ V]

theorem rational_span (A : (ℝ ⊗[ℚ] K) →ₗ[ℝ] V) (hA : Function.Injective A)
    (u : X → K)
    (h : Submodule.span ℝ (Set.range fun x => A ((1:ℝ) ⊗ₜ[ℚ] u x)) = ⊤) :
    Submodule.span ℚ (Set.range u) = ⊤ := by
  have hs : Submodule.span ℝ (Set.range fun x => (1:ℝ) ⊗ₜ[ℚ] u x) = ⊤ := by
    apply Submodule.map_injective_of_injective hA
    apply le_antisymm (Submodule.map_mono le_top)
    rw [Submodule.map_span,← Set.range_comp]
    exact le_trans le_top h.ge
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro L hL
  have ht : ⊤ ≤ LinearMap.ker (L.baseChange ℝ) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hz : L (u x) = 0 :=
      (Submodule.mem_dualAnnihilator L).mp hL (u x) (Submodule.subset_span ⟨x,rfl⟩)
    change (L.baseChange ℝ) ((1:ℝ) ⊗ₜ[ℚ] u x) = 0
    rw [LinearMap.baseChange_tmul,hz,TensorProduct.tmul_zero]
  change L = 0
  ext k
  have he := LinearMap.mem_ker.mp (ht (Submodule.mem_top (x := (1:ℝ) ⊗ₜ[ℚ] k)))
  rw [LinearMap.baseChange_tmul] at he
  have hz := congrArg (TensorProduct.rid ℚ ℝ) he
  simpa only [TensorProduct.rid_tmul,map_zero,← Rat.cast_smul_eq_qsmul ℝ,
    smul_eq_mul,mul_one,Rat.cast_eq_zero,LinearMap.zero_apply] using hz

end Goncharov
#print axioms Goncharov.rational_span
