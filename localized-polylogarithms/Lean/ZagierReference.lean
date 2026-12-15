import ZagierSplit
import ZagierIntegral

/-!
# Rational primitive coordinates from a reference regulator

A comparison on the actual integral kernel gives rational coordinates
in the transported reference basis. It need not be injective or onto.
-/
noncomputable section
open Module
open scoped TensorProduct
namespace ZagierReference
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3400

variable {A D I K : Type} [AddCommGroup A] [AddCommGroup D]
    [AddCommGroup K] [Module ℚ K]

theorem reference_coord (k : Basis I ℚ K) (r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] (I → ℝ)) (x : K) (i : I) :
    ((k.baseChange ℝ).map r).coord i (r ((1:ℝ) ⊗ₜ[ℚ] x)) = (k.coord i x : ℝ) := by
  rw [Basis.coord_apply,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    Basis.baseChange_repr_tmul,Basis.coord_apply,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul,mul_one]

theorem rationalOn (d : A →+ D) (p : A →+ (I → ℝ)) (k : Basis I ℚ K)
    (r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] (I → ℝ)) (ψ : d.ker →+ K) (c : ℚ) (hc : c ≠ 0)
    (hreg : ∀ x : d.ker, r ((1:ℝ) ⊗ₜ[ℚ] ψ x) = (c:ℝ) • p x.val) :
    ZagierSplit.RationalOn d p ((k.baseChange ℝ).map r) := by
  intro a ha i
  let x : d.ker := ⟨a,ha⟩
  refine ⟨k.coord i (ψ x) / c,?_⟩
  have he := reference_coord k r (ψ x) i
  rw [hreg,map_smul,smul_eq_mul] at he
  rw [Rat.cast_div,eq_div_iff (by exact_mod_cast hc : (c:ℝ) ≠ 0),mul_comm]
  exact he

open ZagierIntegral
theorem integral (F : Type) [Field F] (v : Values F) (j : ℕ)
    (k : Basis (PeriodCriterion.Place F (j+2)) ℚ K)
    (r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] Reg F j)
    (ψ : (δ F v j).ker →+ K)
    (hreg : ∀ x : (δ F v j).ker,
      r ((1:ℝ) ⊗ₜ[ℚ] ψ x) = ((j+1).factorial : ℝ) • π F v j x.val) :
    ZagierSplit.RationalOn (δ F v j) (π F v j) ((k.baseChange ℝ).map r) := by
  refine rationalOn _ _ k r ψ ((j+1).factorial : ℚ) ?_ ?_
  · exact_mod_cast (Nat.factorial_pos (j+1)).ne'
  · simpa only [Rat.cast_natCast] using hreg

end ZagierReference
#print axioms ZagierReference.rationalOn
#print axioms ZagierReference.integral
