import GoncharovBWFinal

/-!
# The classical Bloch boundary on formal weight two

We reverse the sign of the formal base differential to use the convention
x ∧ (1 − x). Reconstruction of the full cut shows that the kernel is unchanged.
The computation uses the raw weight-two cut for every field element, including
zero and one.
-/
noncomputable section
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 840
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F]

def d : ↥((formal F).K 2) →ₗ[ℚ] ⋀[ℚ]^2 (Full.G F) :=
  -Full.baseMap (W F) (Arel_le_W F) (compatible F) (fullCut F)

theorem ker_d : LinearMap.ker (d F) = LinearMap.ker (primitiveCut F 0) := by
  ext a
  rw [LinearMap.mem_ker,LinearMap.mem_ker,d,LinearMap.neg_apply,neg_eq_zero]
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  constructor
  · intro h
    have he := Full.reconstruct_base (W F) (Arel_le_W F) (compatible F) (fullCut F) hd a
    exact he.symm.trans ((congrArg (Full.restoreBase (W F)) h).trans (map_zero _))
  · intro h
    change Full.baseProject (W F) (primitiveCut F 0 a) = 0
    rw [h,map_zero]

theorem d_val (a : ↥((formal F).K 2)) (x : F) (h : a.val = (formal F).poly 2 x) :
    d F a = exteriorPower.ιMulti ℚ 2 ![Full.log x,Full.log (1-x)] := by
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  change -Full.baseProject (W F) (fullCut F a.val) = _
  rw [h]
  change -Full.baseProject (W F) (fullCut F (-cor (W F) [1,0,x])) = _
  rw [map_neg,hd,Full.cut_two _ (Arel_le_W F),Full.baseProject_neg_wedge]
  exact (GoncharovPeriod.pairQ_swap _ _).symm

end GoncharovBloch
#print axioms GoncharovBloch.ker_d
#print axioms GoncharovBloch.d_val
