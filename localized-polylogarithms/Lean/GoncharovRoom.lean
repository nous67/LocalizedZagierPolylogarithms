import GoncharovBox
import GoncharovCenter
import GoncharovTargets
import GoncharovArithmetic

/-!
# A single log box with free neighborhoods on every frozen slice

The scale is chosen before the equation, the frozen labels and their values.
The center and the linear correction can then depend on those data. This
verifies geometric room on the slices, not positivity of the integral form.
-/
noncomputable section
open DirectBox DirectLabels NumberField SliceTop SupportGeometry
open scoped Classical
namespace GoncharovBox
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4500

variable (F : Type) [Field F] [NumberField F] {N : ℕ} {C : Type} [Fintype C]
    (G : Groups C (4*N+2))

def Room (R : ℝ) (hr : 0 < R) (d : MainData.Coeff F) : Prop :=
  ∀ (T : Finset C), T.card ≤ N → ∀ (x : C → Coord F), (∀ j ∈ T, ‖x j‖ ≤ 1) →
    ∃ (c : C → Coord F) (L : (Face → Coord F) →ₗ[ℝ] (C → Coord F)), Continuous L ∧
      (∀ j ∉ T, ‖c j‖ < 1/2) ∧
      (∀ h, ∀ j ∈ T, (c + L h) j = x j) ∧
      (∀ h : Face → Coord F, ‖h‖ < 1/2 → ∀ j ∉ T, ‖(c + L h) j‖ < 1) ∧
      ∀ (h : Face → Coord F) (f : Face),
        scale F R hr (H G (c + L h) f) = d.targets f + scale F R hr (h f)

theorem common_room (hN : 2 ≤ N) {I : Type*} [Finite I] (D : I → MainData.Coeff F) :
    ∃ (R : ℝ) (hr : 0 < R), Set.MapsTo (scale F R hr) (cube F) (localChart F).source ∧
      ∀ i, Room F G R hr (D i) := by
  obtain ⟨R,hr,hR⟩ := exists_scale F (fun z : I × Face => (D z.1).targets z.2)
    (fun z => (D z.1).targets_angle z.2)
  refine ⟨R,hr,scale_source F R hr,?_⟩
  intro i T hT x hx
  let b := fun f => (scale F R hr).symm ((D i).targets f)
  have hb : ‖b‖ < 2 := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 2)).mpr fun f => hR (i,f)
  obtain ⟨c,hc,hfree,hH⟩ := GoncharovCenter.center G T hN hT x hx b hb
  obtain ⟨L,hL,hn,ht,he⟩ := right_inverse (E:=Coord F) G T hT
  refine ⟨c,L,hL,hfree,?_,?_,?_⟩
  · intro h j hj
    rw [Pi.add_apply,hc j hj,ht h j hj,add_zero]
  · intro h hh j hj
    rw [Pi.add_apply]
    exact (norm_add_le _ _).trans_lt (by
      linarith [hfree j hj,(norm_le_pi_norm (L h) j).trans (hn h)])
  · intro h f
    rw [map_add,hH,he,Pi.add_apply,map_add]
    exact congrArg (· + scale F R hr (h f)) ((scale F R hr).apply_symm_apply _)

theorem powers_room (i : ℕ) (d : MainData.Coeff F) (hd : d.TotallyPositive) :
    ∃ (R : ℝ) (hr : 0 < R), Set.MapsTo (scale F R hr) (cube F) (localChart F).source ∧
      ∀ k, (GoncharovArithmetic.powers i d k).TotallyPositive ∧
        Room F (ZagierComparison.G i) R hr (GoncharovArithmetic.powers i d k) := by
  obtain ⟨R,hr,hs,h⟩ :=
    common_room F (ZagierComparison.G i) (by omega) (GoncharovArithmetic.powers i d)
  exact ⟨R,hr,hs,fun k => ⟨d.power_positive hd (k.val+1) (Nat.succ_pos _),h k⟩⟩

end GoncharovBox
#print axioms GoncharovBox.common_room
#print axioms GoncharovBox.powers_room
