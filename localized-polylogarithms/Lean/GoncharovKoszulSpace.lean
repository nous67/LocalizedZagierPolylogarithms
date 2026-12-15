import GoncharovKoszulTail

/-! # The symmetric tail space and its permutation action -/
noncomputable section
open scoped TensorProduct
open DirectSymbol TensorProduct
namespace GoncharovKoszul
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem symmetric_pure (k : ℕ) (z : ⋀[ℝ]^2 V) (p : V) :
    (z ⊗ₜ[ℝ] DirectSymbol.pure k p) ∈ symmetric V k := by
  have hz : z ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2 (M := V))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => rw [zero_tmul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_tmul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [← smul_tmul']; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨v,rfl⟩ := ha
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
    exact Submodule.subset_span ⟨(v 0,v 1,p),rfl⟩

theorem symmetric_eq_span (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    symmetric V k = Submodule.span ℝ (Set.range fun t : (⋀[ℝ]^2 V) × V =>
      t.1 ⊗ₜ[ℝ] DirectSymbol.pure k t.2) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v,p⟩,rfl⟩
    exact Submodule.subset_span ⟨(pair u v,p),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,p⟩,rfl⟩
    exact symmetric_pure k a p

theorem symmetric_zero (V : Type*) [AddCommGroup V] [Module ℝ V] :
    symmetric V 0 = B V 0 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v,p⟩,rfl⟩
    have h : DirectSymbol.pure 0 p = DirectSymbol.pure 0 v := by
      unfold DirectSymbol.pure
      rw [show (fun _ : Fin 0 => p) = (fun _ : Fin 0 => v) from funext fun i => Fin.elim0 i]
    change pair u v ⊗ₜ[ℝ] DirectSymbol.pure 0 p ∈ B V 0
    rw [h]
    exact Submodule.subset_span ⟨(u,v),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact symmetric_pure 0 (pair u v) v

theorem B_zero (V : Type*) [AddCommGroup V] [Module ℝ V] :
    B V 0 = ⊤ := by
  rw [← symmetric_zero]
  apply Submodule.eq_top_iff'.mpr
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul a t =>
    induction t using PiTensorProduct.induction_on with
    | add t s ht hs => rw [tmul_add]; exact Submodule.add_mem _ ht hs
    | smul_tprod c f =>
      rw [tmul_smul, show f = (fun _ : Fin 0 => (0 : V)) from funext fun i => Fin.elim0 i]
      exact Submodule.smul_mem _ c (symmetric_pure 0 a 0)

variable {k : ℕ}
def perm (V : Type*) [AddCommGroup V] [Module ℝ V] (σ : Equiv.Perm (Fin k)) :
    Bottom V k →ₗ[ℝ] Bottom V k :=
  (PiTensorProduct.reindex ℝ (fun _ : Fin k => V) σ.symm).toLinearMap.lTensor (⋀[ℝ]^2 V)

theorem perm_apply (σ : Equiv.Perm (Fin k)) (a : ⋀[ℝ]^2 V) (v : Fin k → V) :
    perm V σ (a ⊗ₜ[ℝ] PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) v) =
      a ⊗ₜ[ℝ] PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) (v ∘ σ) := by
  rw [perm, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  rfl

theorem perm_fixed (σ : Equiv.Perm (Fin k)) {z : Bottom V k} (hz : z ∈ symmetric V k) :
    perm V σ z = z := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]
  | mem a ha =>
    obtain ⟨⟨u,v,p⟩,rfl⟩ := ha
    exact perm_apply σ (pair u v) (fun _ => p)

end GoncharovKoszul
#print axioms GoncharovKoszul.B_zero
#print axioms GoncharovKoszul.symmetric_eq_span
#print axioms GoncharovKoszul.perm_fixed
