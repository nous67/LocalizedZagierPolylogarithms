import ZagierLocalizationSymbols
import ZagierReference

/-!
# Reference maps on formal cycles descend to primitive symbols

It suffices to compare the reference regulator with finite integral
combinations whose actual boundary vanishes. The induced additive map
on primitive symbols is uniquely determined and is injective.
-/
noncomputable section
open Module ZagierIntegral
open scoped TensorProduct Classical
namespace ZagierReference
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3600

variable (F : Type) [Field F] (v : Values F) (j : ℕ)

abbrev Cycles := (sumBoundary F v j).ker
abbrev Primitives := (δ F v j).ker

def onCycles : ↥(Cycles F v j) →+ ↥(Primitives F v j) where
  toFun z := ⟨realize F v j z.val, by
    change δ F v j (realize F v j z.val) = 0
    rw [← sumBoundary_eq]; exact z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem onCycles_surjective : Function.Surjective (onCycles F v j) := by
  intro x
  obtain ⟨z,hz⟩ := realize_surj F v j x.val
  have hm : z ∈ Cycles F v j := by
    rw [Cycles,AddMonoidHom.mem_ker,sumBoundary_eq,hz]
    exact x.property
  exact ⟨⟨z,hm⟩,Subtype.ext hz⟩

theorem onCycles_period (z : Cycles F v j) :
    π F v j (onCycles F v j z).val = sumPeriods F v j z.val :=
  (sumPeriods_eq F v j z.val).symm

variable {K : Type} [AddCommGroup K] [Module ℚ K]
    (k : Basis (PeriodCriterion.Place F (j+2)) ℚ K)
    (r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] Reg F j)
    (ψ : ↥(Cycles F v j) →+ K)
    (hreg : ∀ z : Cycles F v j,
      r ((1:ℝ) ⊗ₜ[ℚ] ψ z) = ((j+1).factorial : ℝ) • sumPeriods F v j z.val)

include hreg in
theorem formal_ker : ψ.ker = (onCycles F v j).ker := by
  apply SetLike.ext
  intro z
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  constructor
  · intro h
    have he := hreg z
    rw [h,TensorProduct.tmul_zero,map_zero,← onCycles_period] at he
    apply Subtype.ext
    exact inj F v j _ (onCycles F v j z).property
      ((smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (Nat.factorial_pos (j+1)).ne'))
  · intro h
    have he := hreg z
    rw [← onCycles_period,h,AddSubgroup.coe_zero,map_zero,smul_zero] at he
    have hz := r.injective (he.trans r.map_zero.symm)
    apply (Module.Free.chooseBasis ℚ K).repr.injective
    ext i
    have h₁ := congrArg (fun y => ((Module.Free.chooseBasis ℚ K).baseChange ℝ).repr y i) hz
    simpa only [Basis.baseChange_repr_tmul,← Rat.cast_smul_eq_qsmul ℝ,
      smul_eq_mul,mul_one,map_zero,Finsupp.zero_apply,Rat.cast_eq_zero] using h₁

include hreg in
theorem descend :
    ∃ L : ↥(Primitives F v j) →+ K, Function.Injective L ∧
      (∀ z, L (onCycles F v j z) = ψ z) ∧
      ∀ x : Primitives F v j,
        r ((1:ℝ) ⊗ₜ[ℚ] L x) = ((j+1).factorial : ℝ) • π F v j x.val := by
  let q := onCycles F v j
  obtain ⟨s,hs⟩ := (onCycles_surjective F v j).hasRightInverse
  have hk : ψ.ker = q.ker := formal_ker F v j r ψ hreg
  let L := q.liftOfRightInverse s hs ⟨ψ,hk.ge⟩
  have he (z) : L (q z) = ψ z := q.liftOfRightInverse_comp_apply s hs ⟨ψ,hk.ge⟩ z
  refine ⟨L,?_,he,?_⟩
  · intro x y hxy
    have hx : ψ (s x) = ψ (s y) := by
      rw [← he,← he]
      exact (congrArg L (hs x)).trans (hxy.trans (congrArg L (hs y)).symm)
    have hz : s x - s y ∈ ψ.ker := by rw [AddMonoidHom.mem_ker,map_sub,hx,sub_self]
    rw [hk,AddMonoidHom.mem_ker,map_sub] at hz
    exact (hs x).symm.trans ((sub_eq_zero.mp hz).trans (hs y))
  · intro x
    obtain ⟨z,rfl⟩ := onCycles_surjective F v j x
    rw [onCycles_period,he,hreg]

include k hreg in
theorem formal :
    ZagierSplit.RationalOn (δ F v j) (π F v j) ((k.baseChange ℝ).map r) := by
  obtain ⟨L,_,_,hL⟩ := descend F v j r ψ hreg
  exact integral F v j k r L hL

end ZagierReference
#print axioms ZagierReference.onCycles_surjective
#print axioms ZagierReference.descend
#print axioms ZagierReference.formal
