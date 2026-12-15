import GoncharovBlochRank
import GoncharovBlochTorsion
import GoncharovBlochWindow

/-!
# Every rational Bloch class admits localized integral representatives

For any archimedean window around 1/2, every rational Bloch class has a
positive integer multiple represented by a sum supported in the window
whose boundary already vanishes in the integral exterior square.
The same result holds for every formal full primitive in weight two.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]

theorem boundary_toPre (z : FormalZ F) :
    boundary F (toPre F z) =
      -rationalizeExterior F (sumBoundary F (globalValues F) 0 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,neg_add]
  | single a c =>
    rw [show Finsupp.single a c = c • Finsupp.single a (1:ℤ) by simp,
      map_zsmul,map_zsmul,map_zsmul,map_zsmul,toPre_single,boundary_symbol]
    have he : sumBoundary F (globalValues F) 0 (Finsupp.single a 1) = bot F a.val := by
      simp only [sumBoundary,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single,one_smul]
      rfl
    rw [he,rationalize_bot]
    change c • pairQ (Full.log a.val) (Full.log (1-a.val)) =
      -(c • pairQ (Full.log (1-a.val)) (Full.log a.val))
    rw [pairQ_swap (Full.log a.val)]
    simp

theorem proj_toPre (z : FormalZ F) :
    proj F (toPre F z) = toFormal F 0 z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single a c =>
    rw [show Finsupp.single a c = c • Finsupp.single a (1:ℤ) by simp,
      map_zsmul,map_zsmul,map_zsmul,toPre_single,toFormal_single]
    exact congrArg (fun w => c • w) (Subtype.ext (proj_symbol F a.val) :
      proj F (symbol F a.val) = integralSymbol F 0 a)

theorem period_toPre (z : FormalZ F) :
    period F (toPre F z) = sumPeriods F (globalValues F) 0 z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single a c =>
    rw [show Finsupp.single a c = c • Finsupp.single a (1:ℤ) by simp,
      map_zsmul,map_zsmul,map_zsmul,toPre_single]
    simp only [sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single,one_smul]
    exact congrArg (fun w => c • w) (funext (period_symbol F a.val))

theorem integral_class (z : FormalZ F) (hz : sumBoundary F (globalValues F) 0 z = 0) :
    toPre F z ∈ Bloch F := by
  rw [Bloch,LinearMap.mem_ker,boundary_toPre,hz,map_zero,neg_zero]

theorem local_representative (η : ℝ) (hη : 0 < η) (x : Bloch F) :
    ∃ (z : FormalZ F) (n : ℕ), 0 < n ∧ Supported F η z ∧
      sumBoundary F (globalValues F) 0 z = 0 ∧ toPre F z = (n:ℚ) • x.val := by
  obtain ⟨w,m,hm,hs,he⟩ := clear_window F η hη x.val
  have hw : rationalizeExterior F (sumBoundary F (globalValues F) 0 w) = 0 := by
    apply neg_eq_zero.mp
    rw [← boundary_toPre,he,map_smul,show boundary F x.val = 0 from x.property,smul_zero]
  obtain ⟨k,hk,hz⟩ := kill_torsion F _ hw
  refine ⟨k • w,k*m,mul_pos hk hm,(supportGroup F η).nsmul_mem hs k,?_,?_⟩
  · rw [map_nsmul]
    exact hz
  · rw [map_nsmul,he,← Nat.cast_smul_eq_nsmul ℚ,Nat.cast_mul,mul_smul]

theorem local_primitive_rep (η : ℝ) (hη : 0 < η) (y : LinearMap.ker (primitiveCut F 0)) :
    ∃ (z : FormalZ F) (n : ℕ), 0 < n ∧ Supported F η z ∧
      sumBoundary F (globalValues F) 0 z = 0 ∧ toFormal F 0 z = (n:ℚ) • y.val := by
  obtain ⟨x,rfl⟩ := primitives_onto F y
  obtain ⟨z,n,hn,hs,hz,he⟩ := local_representative F η hη x
  refine ⟨z,n,hn,hs,hz,?_⟩
  rw [← proj_toPre,he,map_smul]
  rfl

theorem local_period (η : ℝ) (hη : 0 < η) (x : Bloch F) :
    ∃ (z : FormalZ F) (n : ℕ), 0 < n ∧ Supported F η z ∧
      sumBoundary F (globalValues F) 0 z = 0 ∧
      classicalColumn F 0 z = (n:ℝ) • period F x.val := by
  obtain ⟨z,n,hn,hs,hz,he⟩ := local_representative F η hη x
  refine ⟨z,n,hn,hs,hz,?_⟩
  rw [← classical_eq F (globalValues F) 0 (global_agrees F 0 η) z hs,
    ← period_toPre,he,map_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

end GoncharovBloch
open GoncharovBloch
#print axioms boundary_toPre
#print axioms proj_toPre
#print axioms period_toPre
#print axioms integral_class
#print axioms local_representative
#print axioms local_primitive_rep
#print axioms GoncharovBloch.local_period
