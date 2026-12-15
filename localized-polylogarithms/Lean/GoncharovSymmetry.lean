import Mathlib

/-!
# Dilogarithm symmetries from the five-term relation

Adding the relation at inverse arguments leaves the inversion defect.
Swapping the arguments shows this defect is killed by two. Reflection then
has constant defect, killed by three by going around the order-three orbit.
The values at zero and one are separate data throughout.
-/
namespace GoncharovDilogr
open scoped Classical
set_option maxHeartbeats 1700000

variable {F V : Type*} [Field F] [AddCommGroup V] [Module ℚ V]

def FiveRelation (f : F → V) : Prop :=
  ∀ x y : F, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y →
    f x - f y + f (y/x) - f (y/x * ((1-x)/(1-y))) + f ((1-x)/(1-y)) = 0

namespace FiveRelation
variable {f : F → V} (h : FiveRelation f)
include h

omit [Module ℚ V] in
private theorem defect (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hxy : x ≠ y) :
    (f x + f x⁻¹) - (f y + f y⁻¹) + (f (y/x) + f (x/y)) = 0 := by
  have ht := h x⁻¹ y⁻¹ (inv_ne_zero hx) (inv_ne_one.mpr hx')
    (inv_ne_zero hy) (inv_ne_one.mpr hy') (fun e => hxy (inv_injective e))
  have hr : (1-x⁻¹)/(1-y⁻¹) = y/x * ((1-x)/(1-y)) := by
    have hn := sub_ne_zero.mpr hy'.symm
    have hn' := sub_ne_zero.mpr (inv_ne_one.mpr hy').symm
    apply (div_eq_iff hn').mpr
    field_simp
    ring
  have he : x/y * (y/x * ((1-x)/(1-y))) = (1-x)/(1-y) := by
    rw [← mul_assoc,div_mul_div_cancel₀ hy,div_self hx,one_mul]
  rw [inv_div_inv,hr,he] at ht
  have hs := h x y hx hx' hy hy' hxy
  calc
    _ = (f x - f y + f (y/x) - f (y/x * ((1-x)/(1-y))) + f ((1-x)/(1-y))) +
        (f x⁻¹ - f y⁻¹ + f (x/y) - f ((1-x)/(1-y)) + f (y/x * ((1-x)/(1-y)))) := by abel
    _ = 0 := by rw [hs,ht,add_zero]

private theorem ratio (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hxy : x ≠ y) :
    f (y/x) + f (x/y) = 0 := by
  have ht : (2:ℚ) • (f (y/x) + f (x/y)) = 0 := by
    rw [two_smul]
    calc
      _ = ((f x + f x⁻¹) - (f y + f y⁻¹) + (f (y/x) + f (x/y))) +
          ((f y + f y⁻¹) - (f x + f x⁻¹) + (f (x/y) + f (y/x))) := by abel
      _ = 0 := by rw [h.defect x y hx hx' hy hy' hxy,h.defect y x hy hy' hx hx' hxy.symm,add_zero]
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

variable [Infinite F]

theorem inv (x : F) (hx : x ≠ 0) (hx' : x ≠ 1) : f x⁻¹ = -f x := by
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0,1,x⁻¹} : Finset F)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  have hy : x*u ≠ 1 := by
    intro he
    apply hu.2.2
    apply mul_left_cancel₀ hx
    rw [he,mul_inv_cancel₀ hx]
  have hxy : u ≠ x*u := by
    intro he
    exact hx' (mul_right_cancel₀ hu.1 (he.symm.trans (one_mul u).symm))
  have ht := h.ratio u (x*u) hu.1 hu.2.1 (mul_ne_zero hx hu.1) hy hxy
  rw [mul_div_cancel_right₀ _ hu.1,show u/(x*u) = x⁻¹ by field_simp [hu.1]] at ht
  exact eq_neg_of_add_eq_zero_right ht

private theorem reflection_constant (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) : f x + f (1-x) = f y + f (1-y) := by
  by_cases hxy : x = y
  · rw [hxy]
  have hX := sub_ne_zero.mpr hx'.symm
  have hY := sub_ne_zero.mpr hy'.symm
  have huv : 1-x ≠ 1-y := by exact fun e => hxy (sub_right_injective e)
  have ht := h (1-x) (1-y) hX (by simpa using hx) hY (by simpa using hy) huv
  have hu : y/x ≠ 0 := div_ne_zero hy hx
  have hu' : y/x ≠ 1 := mt (div_eq_one_iff_eq hx).mp (Ne.symm hxy)
  have hv : (1-x)/(1-y) ≠ 0 := div_ne_zero hX hY
  have hv' : (1-x)/(1-y) ≠ 1 := mt (div_eq_one_iff_eq hY).mp huv
  have hw : y/x * ((1-x)/(1-y)) ≠ 1 := by
    intro he
    field_simp at he
    exact hxy (by linear_combination -he)
  rw [sub_sub_cancel,sub_sub_cancel,← inv_div (1-x) (1-y),← inv_div y x,
    ← mul_inv_rev,h.inv _ hv hv',h.inv _ hu hu',h.inv _ (mul_ne_zero hu hv) hw] at ht
  have hs := h x y hx hx' hy hy' hxy
  apply sub_eq_zero.mp
  calc
    _ = (f x - f y + f (y/x) - f (y/x * ((1-x)/(1-y))) + f ((1-x)/(1-y))) +
        (f (1-x) - f (1-y) + -f ((1-x)/(1-y)) - -f (y/x * ((1-x)/(1-y))) + -f (y/x)) := by abel
    _ = 0 := by rw [hs,ht,add_zero]

theorem reflect (x : F) (hx : x ≠ 0) (hx' : x ≠ 1) : f (1-x) = -f x := by
  have hX := sub_ne_zero.mpr hx'.symm
  have hX' : 1-x ≠ 1 := by simpa using hx
  have ha := h.reflection_constant x x⁻¹ hx hx' (inv_ne_zero hx) (inv_ne_one.mpr hx')
  have hb := h.reflection_constant x (1-x)⁻¹ hx hx' (inv_ne_zero hX) (inv_ne_one.mpr hX')
  have he : 1-(1-x)⁻¹ = (1-x⁻¹)⁻¹ := by
    have hn := sub_ne_zero.mpr (inv_ne_one.mpr hx').symm
    rw [← one_div (1-x⁻¹)]
    apply (eq_div_iff hn).mpr
    field_simp
    ring
  rw [h.inv x hx hx'] at ha
  rw [h.inv (1-x) hX hX',he,h.inv _ (sub_ne_zero.mpr (inv_ne_one.mpr hx').symm)
    (by simpa using inv_ne_zero hx)] at hb
  have ht : (3:ℚ) • (f x + f (1-x)) = 0 := by
    rw [show (3:ℚ) = 1 + 1 + 1 by norm_num,add_smul,add_smul,one_smul]
    conv_lhs =>
      lhs
      lhs
      rw [ha]
    conv_lhs =>
      lhs
      rhs
      rw [hb]
    abel
  exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp ht).resolve_left (by norm_num))

theorem inv_all (h₀ : f 0 = 0) (h₁ : f 1 = 0) (x : F) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx,h₀]
  by_cases hx' : x = 1
  · simp [hx',h₁]
  exact h.inv x hx hx'

theorem reflect_all (h₀ : f 0 = 0) (h₁ : f 1 = 0) (x : F) : f (1-x) = -f x := by
  by_cases hx : x = 0
  · simp [hx,h₀,h₁]
  by_cases hx' : x = 1
  · simp [hx',h₀,h₁]
  exact h.reflect x hx hx'

section Rational
variable {g : ℚ → V}

omit h in
theorem reduce_Ioo (hg : FiveRelation g) (x : ℚ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    ∃ y ∈ Set.Ioo (0:ℚ) 1, g x = g y ∨ g x = -g y := by
  rcases lt_or_gt_of_ne hx with hn|hp
  · have ht : 1 < 1-x := by linarith
    refine ⟨(1-x)⁻¹,⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ ht⟩,.inl ?_⟩
    rw [hg.inv (1-x) (by linarith) (by linarith),hg.reflect x hx hx',neg_neg]
  · rcases lt_or_gt_of_ne hx' with hlt|hgt
    · exact ⟨x,⟨hp,hlt⟩,.inl rfl⟩
    · refine ⟨x⁻¹,⟨inv_pos.mpr hp,inv_lt_one_of_one_lt₀ hgt⟩,.inr ?_⟩
      rw [hg.inv x hx hx',neg_neg]

omit h in
theorem mem_of_Ioo (hg : FiveRelation g) (U : Submodule ℚ V)
    (hU : ∀ y ∈ Set.Ioo (0:ℚ) 1, g y ∈ U) (x : ℚ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    g x ∈ U := by
  obtain ⟨y,hy,hxy|hxy⟩ := hg.reduce_Ioo x hx hx'
  · rw [hxy]; exact hU y hy
  · rw [hxy]; exact U.neg_mem (hU y hy)

omit h in
theorem span_range (hg : FiveRelation g) (h₀ : g 0 = 0) (h₁ : g 1 = 0) :
    Submodule.span ℚ (Set.range g) = Submodule.span ℚ (g '' Set.Ioo (0:ℚ) 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
  rintro _ ⟨x,rfl⟩
  by_cases hx : x = 0
  · rw [hx,h₀]; exact Submodule.zero_mem _
  by_cases hx' : x = 1
  · rw [hx',h₁]; exact Submodule.zero_mem _
  exact hg.mem_of_Ioo (Submodule.span ℚ (g '' Set.Ioo (0:ℚ) 1))
    (fun y hy => Submodule.subset_span ⟨y,hy,rfl⟩) x hx hx'

end Rational
end FiveRelation
end GoncharovDilogr
open GoncharovDilogr
#print axioms FiveRelation.inv
#print axioms FiveRelation.reflect
#print axioms FiveRelation.inv_all
#print axioms FiveRelation.reflect_all
#print axioms FiveRelation.reduce_Ioo
#print axioms FiveRelation.mem_of_Ioo
#print axioms FiveRelation.span_range
