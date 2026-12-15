import GoncharovFullMixed
import GoncharovPeriodTestsExterior

/-!
# The three-logarithm part of the full co-Jacobi identity

Products of three covectors separate algebraic tensors even in
infinite dimension. Rotating the three logarithms leaves the triple
exterior product unchanged, so pairing Jacobi with three logarithmic
covectors kills the exterior product.
-/
noncomputable section
open scoped TensorProduct
open TensorProduct GoncharovPeriod
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 2900
set_option synthInstance.maxSize 720

section Three
variable {E : Type*} [AddCommGroup E] [Module ℚ E]

abbrev Three (E : Type*) [AddCommGroup E] [Module ℚ E] := (E ⊗[ℚ] E) ⊗[ℚ] E

def cycled (E : Type*) [AddCommGroup E] [Module ℚ E] : Three E →ₗ[ℚ] Three E :=
  (TensorProduct.assoc ℚ E E E).symm.toLinearMap.comp
    (TensorProduct.comm ℚ (E ⊗[ℚ] E) E).toLinearMap

theorem cycled_tmul (x y z : E) :
    cycled E ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) = (z ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y := by
  simp [cycled]

def covThree (a b c : Module.Dual ℚ E) : Module.Dual ℚ (Three E) :=
  (a.comp (sliceRight b)).comp (sliceRight c)

theorem extThree {D : Type*} [AddCommGroup D] [Module ℚ D] {f g : Three E →ₗ[ℚ] D}
    (h : ∀ x y z, f ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) = g ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z)) : f = g := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb,map_add]
  | tmul u z =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [add_tmul,map_add,ha,hb,map_add]
    | tmul x y => exact h x y z

theorem covThree_cycle (a b c : Module.Dual ℚ E) :
    (covThree a b c).comp (cycled E) = covThree b c a := by
  apply extThree
  intro x y z
  simp only [LinearMap.comp_apply,cycled_tmul,covThree,sliceRight_tmul,map_smul,smul_eq_mul]
  ring

theorem cycle_zero (u : Three E)
    (h : ∀ a b c, covThree a b c u + covThree b c a u + covThree c a b u = 0) :
    u + cycled E u + cycled E (cycled E u) = 0 := by
  apply sliceRight_ext
  intro c
  apply sliceRight_ext
  intro b
  rw [map_zero,map_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro a
  change covThree a b c (u + cycled E u + cycled E (cycled E u)) = 0
  rw [map_add,map_add,← LinearMap.comp_apply,covThree_cycle]
  rw [← LinearMap.comp_apply,covThree_cycle,← LinearMap.comp_apply,covThree_cycle]
  exact h a b c

theorem alt_cycle (x y z : E) :
    exteriorPower.ιMulti ℚ 3 ![y,z,x] = exteriorPower.ιMulti ℚ 3 ![z,x,y] := by
  let t := exteriorPower.ιMulti ℚ 3 (M:=E)
  have he : ![z,x,y] ∘ Equiv.swap 1 2 = ![z,y,x] := by funext i; fin_cases i <;> rfl
  have hf : ![z,y,x] ∘ Equiv.swap 0 1 = ![y,z,x] := by funext i; fin_cases i <;> rfl
  have h₁ := t.map_swap ![z,x,y] (show (1:Fin 3) ≠ 2 by decide)
  have h₂ := t.map_swap ![z,y,x] (show (0:Fin 3) ≠ 1 by decide)
  rw [he] at h₁
  rw [hf,h₁,neg_neg] at h₂
  exact h₂

def altThree (E : Type*) [AddCommGroup E] [Module ℚ E] : Three E →ₗ[ℚ] ⋀[ℚ]^3 E :=
  (wedgeQ E).comp ((pairQuotient E).rTensor E)

theorem altThree_cycle : (altThree E).comp (cycled E) = altThree E := by
  apply extThree
  intro x y z
  rw [LinearMap.comp_apply,cycled_tmul]
  change wedgeQ E (pairQ z x ⊗ₜ[ℚ] y) = wedgeQ E (pairQ x y ⊗ₜ[ℚ] z)
  rw [wedgeQ_tmul,wedgeQ_tmul,alt_cycle x y z]

theorem altThree_zero (u : Three E)
    (h : ∀ a b c, covThree a b c u + covThree b c a u + covThree c a b u = 0) :
    altThree E u = 0 := by
  have hu := congrArg (altThree E) (cycle_zero u h)
  have ht (v : Three E) : altThree E (cycled E v) = altThree E v :=
    LinearMap.congr_fun altThree_cycle v
  rw [map_add,map_add,ht,ht,ht,map_zero] at hu
  apply (smul_eq_zero.mp (show (3:ℚ) • altThree E u = 0 from ?_)).resolve_left (by norm_num)
  rw [show (3:ℚ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
  exact hu

end Three
end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.altThree_zero
