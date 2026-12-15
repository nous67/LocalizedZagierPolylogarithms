import GoncharovInside

/-!
# Unipotent coordinate changes on a proper subspace

It suffices that the correction preserves the subspace and acts locally
nilpotently on its vectors. The rest of the ambient tensor product has
no effect on rational descent.
-/
noncomputable section
open scoped TensorProduct
namespace Goncharov
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
variable {V M J : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℝ V) (T : Module.End ℝ V)
    (hs : ∀ v ∈ S, T v ∈ S) (hn : ∀ v ∈ S, ∃ k : ℕ, (T^k) v = 0)

include hs hn
theorem unipotent : S.map (1 + T) = S := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact S.add_mem hv (hs v hv)
  · have step (k : ℕ) (v : V) (hv : v ∈ S) (hz : (T^k) v = 0) :
        v ∈ S.map (1 + T) := by
      induction k generalizing v with
      | zero =>
        rw [pow_zero,Module.End.one_apply] at hz
        rw [hz]
        exact Submodule.zero_mem _
      | succ k ih =>
        rw [pow_succ,Module.End.mul_apply] at hz
        have h₁ := ih (T v) (hs v hv) hz
        have h₂ : v + T v ∈ S.map (1 + T) := ⟨v,hv,rfl⟩
        exact (add_sub_cancel_right v (T v)) ▸ (S.map (1 + T)).sub_mem h₂ h₁
    intro v hv
    obtain ⟨k,hk⟩ := hn v hv
    exact step k v hv hk

theorem corrected_span (u : J → M) (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (hsub : LinearMap.range A ≤ S)
    (f : J → V) (he : Submodule.span ℝ (Set.range f) = S)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = (1+T) (f x)) :
    LinearMap.range A = S ∧ Submodule.span ℚ (Set.range u) = ⊤ := by
  apply descend_inside u A hA _ hsub
  rw [funext ha]
  have hm := unipotent S T hs hn
  rw [← he,Submodule.map_span,← Set.range_comp] at hm
  exact hm.trans he

end Goncharov
#print axioms Goncharov.unipotent
#print axioms Goncharov.corrected_span
