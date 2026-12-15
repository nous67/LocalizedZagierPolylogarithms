import ZagierLocalizationSymbols
import ZagierSeparation

/-!
# Formal integral outputs with the original determinant

Repeated arguments are collected by addition in the free module.
Cancellations can delete points, and no point outside the input region
can enter the support. Both the exact boundary and every period are
preserved by this operation.
-/
noncomputable section
open Finset NumberField Module PeriodCriterion
open scoped Classical
namespace ZagierIntegral
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)
    {X : Type} [Fintype X] (a : X → F)
    (ha : ∀ x, a x ≠ 0 ∧ a x ≠ 1)
    (hv : ∀ x, v i (a x) = periods F (i+2) (a x))
    {η : ℝ} (hnear : ∀ x, region F η (a x))

def collect (z : X → ℤ) : FormalZ F :=
  ∑ x, z x • Finsupp.single (⟨a x,ha x⟩ : Args F) (1:ℤ)

omit [NumberField F] in
theorem collect_realize (z : X → ℤ) :
    realize F v i (collect F a ha z) = ∑ x, z x • s F v i (a x) := by
  simp only [collect,map_sum,map_zsmul,realize_single]

omit [NumberField F] in
theorem collect_cycle (z : X → ℤ) (hz : Cycle F v i a z) :
    sumBoundary F v i (collect F a ha z) = 0 := by
  rw [sumBoundary_eq,collect_realize,map_sum]
  simp_rw [map_zsmul,fun x => δ_symbol F v i (a x) (ha x)]
  exact hz

include hv in
omit [NumberField F] in
theorem collect_periods (z : X → ℤ) :
    sumPeriods F v i (collect F a ha z) = ∑ x, z x • periods F (i+2) (a x) := by
  rw [sumPeriods_eq,collect_realize,map_sum]
  simp_rw [map_zsmul,fun x => π_symbol F v i (a x) (ha x),hv]

include hnear in
omit [NumberField F] in
theorem collect_support (z : X → ℤ) (y : Args F)
    (hy : y ∈ (collect F a ha z).support) : region F η y.val := by
  by_contra h
  apply (Finsupp.mem_support_iff.mp hy)
  rw [collect,Finsupp.finset_sum_apply]
  refine sum_eq_zero fun x _ => ?_
  have hn : (⟨a x,ha x⟩ : Args F) ≠ y := fun he => h (he ▸ hnear x)
  rw [Finsupp.smul_apply,Finsupp.single_eq_of_ne hn.symm,smul_zero]

include ha hv hnear in
theorem formal_output (z : Place F (i+2) → X → ℤ) (hz : ∀ j, Cycle F v i a (z j)) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F v i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (Pi.basisFun ℝ (Place F (i+2))).det (fun j => sumPeriods F v i (w j)) =
        (matrix F (i+2) a z).det := by
  refine ⟨fun j => collect F a ha (z j),fun j => collect_cycle F v i a ha _ (hz j),
    fun j => collect_support F a ha hnear _,?_⟩
  simp_rw [collect_periods F v i a ha hv]
  exact ZagierBasis.cycle_det (fun x => periods F (i+2) (a x)) z

end ZagierIntegral
#print axioms ZagierIntegral.collect_cycle
#print axioms ZagierIntegral.collect_periods
#print axioms ZagierIntegral.collect_support
#print axioms ZagierIntegral.formal_output
