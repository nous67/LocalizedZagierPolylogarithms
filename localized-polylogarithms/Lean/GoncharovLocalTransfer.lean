import GoncharovZagierTransfer
import ZagierLocalData

/-!
# Integral cycles on a fixed region map to full primitives

A period comparison on supported cycles in lower weights suffices.
At each step the lower symbol map descends on the supported subgroup,
then extends to the whole integral symbol group by divisibility. Only
the values of this extension on the region are used in the next cut.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod ZagierIntegral PeriodCriterion
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 830
set_option maxRecDepth 3600

theorem factor_through_image {A B V : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup V] [Module ℚ V] (d : A →+ B) (g : A →+ V)
    (h : ∀ a, d a = 0 → g a = 0) :
    ∃ L : B →+ V, ∀ a, L (d a) = g a := by
  letI : DivisibleBy V ℤ := {
    div x n := (n : ℚ)⁻¹ • x
    div_zero x := by simp
    div_cancel {n} x hn := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul] }
  obtain ⟨s,hs⟩ := d.rangeRestrict_surjective.hasRightInverse
  have hk : d.rangeRestrict.ker ≤ g.ker := fun a ha =>
    h a (congrArg Subtype.val (show d.rangeRestrict a = 0 from ha))
  let q := d.rangeRestrict.liftOfRightInverse s hs ⟨g,hk⟩
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible V).extension_property_addMonoidHom
    d.range.subtype (fun _ _ he => Subtype.ext he) q
  refine ⟨L,fun a => ?_⟩
  have he : L (d a) = q (d.rangeRestrict a) :=
    DFunLike.congr_fun hL (d.rangeRestrict a)
  exact he.trans (d.rangeRestrict.liftOfRightInverse_comp_apply s hs ⟨g,hk⟩ a)

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (p : Periods F)

theorem descend_local
    (hc : ∀ z : FormalZ F, Supported F η z → sumBoundary F (globalValues F) i z = 0 →
      primitiveCut F i (toFormal F i z) = 0)
    (hd : Det (primitiveCut F i) (p i))
    (hv : ∀ z : FormalZ F, Supported F η z → sumBoundary F (globalValues F) i z = 0 →
      p i (toFormal F i z) = sumPeriods F (globalValues F) i z) :
    ∃ f : B F (globalValues F) i →+ ↥((formal F).K (i+2)),
      ∀ a : Args F, region F η a.val →
        f (s F (globalValues F) i a.val) = integralSymbol F i a := by
  let d := (realize F (globalValues F) i).toAddMonoidHom.comp (supportGroup F η).subtype
  let g := (toFormal F i).comp (supportGroup F η).subtype
  have hk : ∀ z, d z = 0 → g z = 0 := by
    intro z hz
    change realize F (globalValues F) i z.val = 0 at hz
    change toFormal F i z.val = 0
    have hb : sumBoundary F (globalValues F) i z.val = 0 := by
      rw [sumBoundary_eq,hz,map_zero]
    apply primitive_zero F i p hd _ (hc z.val z.property hb)
    rw [hv z.val z.property hb,sumPeriods_eq,hz,map_zero]
  obtain ⟨f,hf⟩ := factor_through_image d g hk
  refine ⟨f,fun a ha => ?_⟩
  have he : f (realize F (globalValues F) i (Finsupp.single a 1)) =
      toFormal F i (Finsupp.single a 1) := hf ⟨_,supported_single F η a ha⟩
  rwa [realize_single,toFormal_single] at he

theorem local_preserves_of_generators
    (b : D F (globalValues F) i →+ Full.Square (W F))
    (hb : ∀ a : Args F, region F η a.val →
      primitiveCut F i (integralSymbol F i a) = b (raw F (globalValues F) i a.val)) :
    ∀ z : FormalZ F, Supported F η z → sumBoundary F (globalValues F) i z = 0 →
      primitiveCut F i (toFormal F i z) = 0 := by
  intro z hs hz
  have he : primitiveCut F i (toFormal F i z) = b (sumBoundary F (globalValues F) i z) := by
    simp only [toFormal,sumBoundary,LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul]
    exact Finset.sum_congr rfl fun a ha => by rw [hb a (hs a ha)]
  rw [he,hz,map_zero]

theorem local_cycle_compatibility
    (hv : ∀ j, j < i → ∀ z : FormalZ F, Supported F η z →
      sumBoundary F (globalValues F) j z = 0 →
      p j (toFormal F j z) = sumPeriods F (globalValues F) j z)
    (hd : ∀ j, j < i → Det (primitiveCut F j) (p j)) :
    ∀ z : FormalZ F, Supported F η z → sumBoundary F (globalValues F) i z = 0 →
      primitiveCut F i (toFormal F i z) = 0 := by
  induction i with
  | zero => exact fun z _ hz => preserves_zero F z hz
  | succ i ih =>
    have hc := ih (fun j hj => hv j (by omega)) (fun j hj => hd j (by omega))
    obtain ⟨f,hf⟩ := descend_local F i η p hc (hd i (by omega)) (hv i (by omega))
    obtain ⟨g,hg⟩ := integral_next F i
    let b := g.comp (TensorProduct.map f.toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)).toAddMonoidHom
    apply local_preserves_of_generators F (i+1) η b
    intro a ha
    refine (hg a).trans ?_
    change g (integralSymbol F i a ⊗ₜ[ℤ] logZ F a.val) =
      g (TensorProduct.map f.toIntLinearMap (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)
        (s F (globalValues F) i a.val ⊗ₜ[ℤ] logZ F a.val))
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => g (y ⊗ₜ[ℤ] logZ F a.val)) (hf a ha).symm

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.factor_through_image
#print axioms GoncharovCut.Presentation.Spec.descend_local
#print axioms GoncharovCut.Presentation.Spec.local_preserves_of_generators
#print axioms GoncharovCut.Presentation.Spec.local_cycle_compatibility
