import GoncharovKoszul
import GoncharovKoszulInsert
import GoncharovKoszulSplit
import GoncharovPolar

/-! # Exterior degree two with arbitrary symmetric tensor tails

The symmetric subspace is the span of pure powers. On it, testing a
single tail slot suffices. The reverse map sums over all insertions. -/
noncomputable section
open scoped TensorProduct
open TensorProduct DirectSymbol
namespace GoncharovKoszul
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def symmetric (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    Submodule ℝ (Bottom V k) :=
  Submodule.span ℝ (Set.range fun t : V × V × V =>
    pair t.1 t.2.1 ⊗ₜ[ℝ] DirectSymbol.pure k t.2.2)

/-- Extract the final slot and wedge it into the exterior pair. -/
def boundary (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    Bottom V (k+1) →ₗ[ℝ] (⋀[ℝ]^3 V) ⊗[ℝ] TensorPower ℝ k V :=
  ((wedge V).rTensor (TensorPower ℝ k V)).comp
    ((TensorProduct.assoc ℝ (⋀[ℝ]^2 V) V (TensorPower ℝ k V)).symm.toLinearMap.comp
      ((split (V := V) k).lTensor (⋀[ℝ]^2 V)))

theorem boundary_apply (k : ℕ) (u v p : V) :
    boundary V k (pair u v ⊗ₜ[ℝ] DirectSymbol.pure (k+1) p) =
      triple p u v ⊗ₜ[ℝ] DirectSymbol.pure k p := by
  rw [boundary, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    split_pure, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, wedge_apply]

def reverseMap (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    (⋀[ℝ]^3 V) ⊗[ℝ] TensorPower ℝ k V →ₗ[ℝ] Bottom V (k+1) :=
  TensorProduct.lift ((transferMap (V := V) (Z := TensorPower ℝ (k+1) V)).comp
    (insert (V := V) k)).flip

theorem reverse_apply (k : ℕ) (u v p : V) :
    reverseMap V k (triple p u v ⊗ₜ[ℝ] DirectSymbol.pure k p) =
      ((k : ℝ)+1) • (pair u v ⊗ₜ[ℝ] DirectSymbol.pure (k+1) p) -
      pair p v ⊗ₜ[ℝ] insert k (DirectSymbol.pure k p) u +
      pair p u ⊗ₜ[ℝ] insert k (DirectSymbol.pure k p) v := by
  change transfer (insert k (DirectSymbol.pure k p)) (triple p u v) = _
  rw [transfer_apply, insert_self, tmul_smul]

theorem swap_mod (k : ℕ) (u v : V) (z : TensorPower ℝ k V) :
    (B V k).mkQ (pair u v ⊗ₜ[ℝ] z) = -(B V k).mkQ (pair v u ⊗ₜ[ℝ] z) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, ← add_tmul, pair_swap u v, neg_add_cancel, zero_tmul, map_zero]

theorem polar_mod (k : ℕ) (u v p : V) :
    (B V (k+1)).mkQ (pair u p ⊗ₜ[ℝ] insert k (DirectSymbol.pure k p) v) =
      -(B V (k+1)).mkQ (pair u v ⊗ₜ[ℝ] DirectSymbol.pure (k+1) p) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, insert_pure]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (polarization k u v p)

theorem homotopy_tail (k : ℕ) (z : Bottom V (k+1)) (hz : z ∈ symmetric V (k+1)) :
    (B V (k+1)).mkQ (reverseMap V k (boundary V k z)) =
      ((k : ℝ)+3) • (B V (k+1)).mkQ z := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, map_smul, map_smul, map_smul, ha, smul_comm]
  | mem z hz =>
    obtain ⟨⟨u,v,p⟩,rfl⟩ := hz
    rw [boundary_apply, reverse_apply, map_add, map_sub, map_smul, swap_mod _ p v,
      swap_mod _ p u, polar_mod k v u p, polar_mod k u v p, swap_mod _ v u]
    module

/-- The Koszul kernel with a symmetric tail is precisely the diagonal bottom span. -/
theorem ker_boundary (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    symmetric V (k+1) ⊓ LinearMap.ker (boundary V k) = B V (k+1) := by
  apply le_antisymm
  · intro z hz
    have h := homotopy_tail k z hz.1
    rw [LinearMap.mem_ker.mp hz.2, map_zero, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((smul_eq_zero.mp h.symm).resolve_left (by positivity))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨q,p⟩,rfl⟩
    refine ⟨Submodule.subset_span ⟨(q,p,p),rfl⟩, LinearMap.mem_ker.mpr ?_⟩
    change boundary V k (pair q p ⊗ₜ[ℝ] DirectSymbol.pure (k+1) p) = 0
    rw [boundary_apply, triple_repeat, zero_tmul]

end GoncharovKoszul
#print axioms GoncharovKoszul.homotopy_tail
#print axioms GoncharovKoszul.ker_boundary
