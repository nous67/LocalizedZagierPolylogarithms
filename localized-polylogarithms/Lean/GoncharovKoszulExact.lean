import GoncharovKoszulSpace
import GoncharovKoszulPerm

/-! # Permutation invariance and the exterior-degree-two Koszul kernel

Extracting the terms in the multilinear expansion which use every input
exactly once gives the permutation sum. Averaging this identity is valid
over ℝ for every tensor length, with no dimension bound. -/

noncomputable section
open scoped TensorProduct
open DirectSymbol TensorProduct Finset
namespace GoncharovKoszul
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

theorem perm_sum_mem (z : Bottom V k) :
    (∑ σ : Equiv.Perm (Fin k), perm V σ z) ∈ symmetric V k := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, sum_add_distrib]
    exact Submodule.add_mem _ ha hb
  | tmul a t =>
    induction t using PiTensorProduct.induction_on with
    | add s t hs ht =>
      simp only [tmul_add, map_add, sum_add_distrib]
      exact Submodule.add_mem _ hs ht
    | smul_tprod c f =>
      simp only [tmul_smul, map_smul, ← Finset.smul_sum, perm_apply]
      apply Submodule.smul_mem
      let H := ((TensorProduct.mk ℝ (⋀[ℝ]^2 V) (TensorPower ℝ k V)) a).compMultilinearMap
        (PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V))
      have h := byImage_mem (V := V) (Z := Bottom V k) (k := k) H f (symmetric V k)
        (fun p => symmetric_pure k a p) univ
      rw [byImage_univ] at h
      exact h

theorem symmetric_iff (z : Bottom V k) :
    z ∈ symmetric V k ↔ ∀ σ : Equiv.Perm (Fin k), perm V σ z = z := by
  refine ⟨fun hz σ => perm_fixed σ hz, fun hz => ?_⟩
  have h := perm_sum_mem z
  simp only [hz, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact ((symmetric V k).smul_mem_iff (by positivity)).mp h

private theorem perm_ext (f g : Bottom V k →ₗ[ℝ] Bottom V k)
    (h : ∀ a : ⋀[ℝ]^2 V, ∀ v : Fin k → V,
        f (a ⊗ₜ[ℝ] PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) v) =
        g (a ⊗ₜ[ℝ] PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) v)) : f = g := by
  apply TensorProduct.ext'
  intro a t
  induction t using PiTensorProduct.induction_on with
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | smul_tprod c v => rw [tmul_smul, map_smul, map_smul, h]

theorem perm_mul (σ τ : Equiv.Perm (Fin k)) (z : Bottom V k) :
    perm V (σ * τ) z = perm V τ (perm V σ z) := by
  have h : perm V (σ * τ) = (perm V τ).comp (perm V σ) := by
    apply perm_ext
    intro a v
    rw [LinearMap.comp_apply, perm_apply, perm_apply, perm_apply]
    rfl
  exact LinearMap.congr_fun h z

theorem perm_one (z : Bottom V k) : perm V 1 z = z := by
  have h : perm V (1 : Equiv.Perm (Fin k)) = LinearMap.id := by
    apply perm_ext
    intro a v
    rw [perm_apply]
    rfl
  exact LinearMap.congr_fun h z

theorem symmetric_iff_adjacent (z : Bottom V (k+1)) :
    z ∈ symmetric V (k+1) ↔ ∀ i : Fin k, perm V (Equiv.swap i.castSucc i.succ) z = z := by
  refine ⟨fun hz _ => perm_fixed _ hz, fun hz => (symmetric_iff z).mpr ?_⟩
  intro σ
  have hs : σ ∈ Submonoid.closure
      (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hs using Submonoid.closure_induction with
  | mem π hπ => obtain ⟨i,rfl⟩ := hπ; exact hz i
  | one => exact perm_one _
  | mul π ρ _ _ hπ hρ => rw [perm_mul, hπ, hρ]

/-- Vanishing after wedging the exterior pair with a single tail slot
and invariance under adjacent transpositions characterize the bottom span. -/
theorem B_iff (z : Bottom V (k+1)) :
    z ∈ B V (k+1) ↔
      (∀ i : Fin k, perm V (Equiv.swap i.castSucc i.succ) z = z) ∧ boundary V k z = 0 := by
  rw [← ker_boundary, Submodule.mem_inf, symmetric_iff_adjacent, LinearMap.mem_ker]

end GoncharovKoszul
#print axioms GoncharovKoszul.symmetric_iff
#print axioms GoncharovKoszul.symmetric_iff_adjacent
#print axioms GoncharovKoszul.B_iff
