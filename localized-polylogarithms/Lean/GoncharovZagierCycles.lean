import GoncharovZagierBottom

/-!
# From integral Zagier symbols to the rational formal quotient

This uses the actual full cyclic cut as the target boundary. Once the
periods separate full primitives in a given weight, compatibility with
the integral boundary in that weight lets us descend from the free group
to its joint image. This descent feeds the induction in the next weight.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 830
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

def integralSymbol (a : Args F) : (formal F).K (i+2) :=
  (formal F).letter (i+2) (by omega) (Units.mk0 a.val a.property.1)

def toFormal : FormalZ F →+ ↥((formal F).K (i+2)) :=
  (Finsupp.linearCombination ℤ (integralSymbol F i)).toAddMonoidHom

theorem toFormal_single (a : Args F) : toFormal F i (Finsupp.single a 1) = integralSymbol F i a := by
  simp only [toFormal,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single,one_smul]

def PreservesCycles : Prop :=
  ∀ z : FormalZ F, sumBoundary F (globalValues F) i z = 0 →
    primitiveCut F i (toFormal F i z) = 0

theorem preserves_of_generators
    (b : D F (globalValues F) i →+ Full.Square (W F))
    (hb : ∀ a : Args F, primitiveCut F i (integralSymbol F i a) = b (raw F (globalValues F) i a.val)) :
    PreservesCycles F i := by
  intro z hz
  have he : primitiveCut F i (toFormal F i z) = b (sumBoundary F (globalValues F) i z) := by
    simp only [toFormal,sumBoundary,LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,hb]
  rw [he,hz,map_zero]

theorem preserves_zero : PreservesCycles F 0 := by
  obtain ⟨b,hb⟩ := integral_bottom F
  exact preserves_of_generators F 0 b hb

variable (p : Periods F)

theorem primitive_zero (hd : Det (primitiveCut F i) (p i)) (x : (formal F).K (i+2))
    (h : primitiveCut F i x = 0) (hx : p i x = 0) : x = 0 := by
  let y : LinearMap.ker (primitiveCut F i) := ⟨x,h⟩
  have hy : (1:ℝ) ⊗ₜ[ℚ] y = 0 := by
    apply (Det.bijective _ _ hd).1
    rw [LinearMap.liftBaseChange_tmul,one_smul,map_zero]
    exact hx
  rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hy
  exact congrArg Subtype.val hy

theorem descend_integral (hc : PreservesCycles F i) (hd : Det (primitiveCut F i) (p i))
    (hp : ∀ z : FormalZ F, sumBoundary F (globalValues F) i z = 0 →
      p i (toFormal F i z) = sumPeriods F (globalValues F) i z) :
    ∃ f : B F (globalValues F) i →+ ↥((formal F).K (i+2)),
      ∀ a : Args F, f (s F (globalValues F) i a.val) = integralSymbol F i a := by
  let q := (realize F (globalValues F) i).toAddMonoidHom
  have hk : q.ker ≤ (toFormal F i).ker := by
    intro z hz
    change realize F (globalValues F) i z = 0 at hz
    have hb : sumBoundary F (globalValues F) i z = 0 := by rw [sumBoundary_eq,hz,map_zero]
    apply primitive_zero F i p hd _ (hc z hb)
    rw [hp z hb,sumPeriods_eq,hz,map_zero]
  obtain ⟨u,hu⟩ := (show Function.Surjective q from realize_surj F (globalValues F) i).hasRightInverse
  let f := q.liftOfRightInverse u hu ⟨toFormal F i,hk⟩
  refine ⟨f,fun a => ?_⟩
  have he : f (q (Finsupp.single a 1)) = toFormal F i (Finsupp.single a 1) :=
    q.liftOfRightInverse_comp_apply u hu ⟨toFormal F i,hk⟩ _
  simpa only [q,LinearMap.toAddMonoidHom_coe,realize_single,toFormal_single] using he

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.preserves_zero
#print axioms GoncharovCut.Presentation.Spec.primitive_zero
#print axioms GoncharovCut.Presentation.Spec.descend_integral
