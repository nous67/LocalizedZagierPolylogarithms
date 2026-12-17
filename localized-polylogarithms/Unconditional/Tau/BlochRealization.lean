import Eisenstein
import TauCeti.RingTheory.BlochGroup.Exterior
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.FiveTerm

/-!
# Realizing the weight-two period on the pre-Bloch group

The integral class uses Tau Ceti's five-term quotient. Both the boundary
and the actual corrected period are evaluated on that same quotient.
-/
noncomputable section
namespace ZagierBridge.Bloch
open TauCeti TauCeti.Polylog NumberField Eisenstein
open scoped Classical
set_option maxHeartbeats 1800000

theorem corrected_two (z : ℂ) : corrected 2 z = blochWigner z := by
  norm_num [corrected,blochWigner,Finset.sum_range_succ,Complex.mul_im,Complex.log_im,
    bernoulli_one]
  ring

variable {F : Type} [Field F]

theorem realization (σ : F →+* ℂ) :
    ∃ φ : preBloch F →+ ℝ, ∀ x, φ (preBlochSymbol x) = corrected 2 (σ x) := by
  refine preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq (fun x => corrected 2 (σ x))
    Inv.inv (fun _ h => mul_inv_cancel₀ h) ?_ ?_ ?_
  · simp [corrected_two]
  · simp [corrected_two]
  · intro x y hx _ hy _ _
    simpa only [corrected_two,map_mul,map_inv₀,map_sub,map_one,div_eq_mul_inv] using
      blochWigner_fiveTerm ((map_ne_zero σ).mpr hx) ((map_ne_zero σ).mpr hy)

def classOf (F : Type) [Field F] : FormalZ F →ₗ[ℤ] preBloch F :=
  Finsupp.linearCombination ℤ (fun a : Arg F => preBlochSymbol a.val)

theorem classOf_apply (w : FormalZ F) :
    classOf F w = ∑ a ∈ w.support, w a • preBlochSymbol a.val := by
  rw [classOf,Finsupp.linearCombination_apply]
  rfl

def exteriorCycle (w : FormalZ F) : Prop :=
  (∑ a ∈ w.support, w a • (exteriorPower.ιMulti ℤ 2) ![first a,last a]) = 0

theorem boundary_eq (w : FormalZ F) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary F (classOf F w)) =
      -(∑ a ∈ w.support, w a • (exteriorPower.ιMulti ℤ 2) ![first a,last a]) := by
  rw [classOf_apply,map_sum,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul,map_zsmul,preBloch.boundary_preBlochSymbol_mk0 a.property.1
    (sub_ne_zero.mpr a.property.2.symm),antisymSquare.toExterior_mk]
  have h : ![first a,last a] ∘ Equiv.swap (0 : Fin 2) 1 = ![last a,first a] := by
    funext i
    fin_cases i <;> rfl
  have e := (exteriorPower.ιMulti ℤ 2).map_swap ![first a,last a] (by decide : (0 : Fin 2) ≠ 1)
  rw [h] at e
  change w a • (exteriorPower.ιMulti ℤ 2) ![last a,first a] = _
  rw [e]
  exact smul_neg _ _

theorem class_mem (w : FormalZ F) :
    classOf F w ∈ exteriorBlochGroup F ↔ exteriorCycle w := by
  change antisymSquare.toExterior ℤ _ (preBloch.boundary F (classOf F w)) = 0 ↔ _
  rw [boundary_eq,neg_eq_zero]
  rfl

theorem same_column [NumberField F] {w u : FormalZ F} (h : classOf F w = classOf F u) :
    column F 2 w = column F 2 u := by
  ext v
  obtain ⟨φ,hφ⟩ := realization v.val.embedding
  simpa only [classOf_apply,map_sum,map_zsmul,hφ,column] using congrArg φ h

end ZagierBridge.Bloch
#print axioms ZagierBridge.Bloch.realization
#print axioms ZagierBridge.Bloch.class_mem
#print axioms ZagierBridge.Bloch.same_column
