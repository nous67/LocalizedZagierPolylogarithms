import GoncharovSymmetryFormal

/-!
# The alternating sum of the four triangles of a quadrangle

An affine change of coordinates puts the first two vertices at zero
and one. The five-term relation then leaves a single dilogarithm.
Inversion and reflection put its argument into cross-ratio form.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 3800

variable {F : Type*} [Field F] [Infinite F]

theorem tri_norm (a b c : F) (hab : a ≠ b) :
    cor (W F) [a,b,c] = -(formal F).poly 2 ((c-b)/(a-b)) := by
  have h := sub_ne_zero.mpr hab
  let u := Units.mk0 (a-b)⁻¹ (inv_ne_zero h)
  change cor (W F) [a,b,c] = - -cor (W F) [1,0,(c-b)/(a-b)]
  rw [neg_neg,← translate (W F) (Arel_le_W F) (-b) [a,b,c],
    ← scale (W F) ((basic_le_Arel F).trans (Arel_le_W F)) u _ (by simp)]
  simp only [List.map_cons,List.map_nil,show (u : F) = (a-b)⁻¹ from rfl,
    ← sub_eq_add_neg,sub_self,mul_zero,inv_mul_cancel₀ h,div_eq_inv_mul]

theorem tri_standard (a b c : F) (hab : a ≠ b) :
    cor (W F) [a,b,c] = (formal F).poly 2 ((c-a)/(b-a)) := by
  have h := sub_ne_zero.mpr hab
  have h' := sub_ne_zero.mpr hab.symm
  have he : (c-b)/(a-b) = 1-(c-a)/(b-a) := by field_simp; ring
  rw [tri_norm _ _ _ hab,he,formal_reflect,neg_neg]

private theorem quad_normal (u v : F) (hu : u ≠ 0) (hu' : u ≠ 1)
    (hv : v ≠ 0) (hv' : v ≠ 1) (huv : u ≠ v) :
    (formal F).poly 2 ((1-v)/(1-u)) - (formal F).poly 2 (v/u) +
      (formal F).poly 2 v - (formal F).poly 2 u =
        (formal F).poly 2 (v*(u-1)/(u-v)) := by
  let t := v/u * ((1-u)/(1-v))
  have hr : v*(u-1)/(u-v) = (1-t⁻¹)⁻¹ := by
    apply inv_injective
    rw [inv_div,inv_inv]
    dsimp only [t]
    rw [mul_inv_rev,inv_div,inv_div]
    have h₁ := sub_ne_zero.mpr hu'
    have h₂ := sub_ne_zero.mpr hu'.symm
    field_simp
    ring
  have he := five_term u v hu hu' hv hv' huv
  rw [hr,formal_inv,formal_reflect,formal_inv,neg_neg,← inv_div (1-u),formal_inv]
  dsimp only [t]
  rw [← sub_eq_zero]
  convert congrArg Neg.neg he using 1
  · abel
  · rw [neg_zero]

theorem quad_cross (a b c d : F) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    cor (W F) [b,c,d] - cor (W F) [a,c,d] +
      cor (W F) [a,b,d] - cor (W F) [a,b,c] =
        (formal F).poly 2 (((d-a)*(c-b))/((b-a)*(c-d))) := by
  let u := (c-a)/(b-a)
  let v := (d-a)/(b-a)
  have hba := sub_ne_zero.mpr hab.symm
  have hca := sub_ne_zero.mpr hac.symm
  have hda := sub_ne_zero.mpr had.symm
  have hcb := sub_ne_zero.mpr hbc.symm
  have hcd' := sub_ne_zero.mpr hcd
  have hu : u ≠ 0 := div_ne_zero hca hba
  have hv : v ≠ 0 := div_ne_zero hda hba
  have hu' : u ≠ 1 := fun he => hbc.symm (sub_left_injective ((div_eq_one_iff_eq hba).mp he))
  have hv' : v ≠ 1 := fun he => hbd.symm (sub_left_injective ((div_eq_one_iff_eq hba).mp he))
  have huv : u ≠ v := fun he => hcd (sub_left_injective ((div_left_inj' hba).mp he))
  have he₁ : (d-b)/(c-b) = (1-v)/(1-u) := by
    apply (eq_div_iff (sub_ne_zero.mpr hu'.symm)).mpr
    dsimp only [v,u]
    field_simp
    ring
  have he₂ : (d-a)/(c-a) = v/u := by
    dsimp only [v,u]
    field_simp
  have he₃ : v*(u-1)/(u-v) = ((d-a)*(c-b))/((b-a)*(c-d)) := by
    apply (div_eq_iff (sub_ne_zero.mpr huv)).mpr
    dsimp only [v,u]
    field_simp
    ring
  rw [tri_standard b c d hbc,tri_standard a c d hac,tri_standard a b d hab,
    tri_standard a b c hab,he₁,he₂,← he₃]
  exact quad_normal u v hu hu' hv hv' huv

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms tri_norm
#print axioms tri_standard
#print axioms quad_cross
