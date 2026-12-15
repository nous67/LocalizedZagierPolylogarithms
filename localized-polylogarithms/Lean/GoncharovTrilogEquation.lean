import GoncharovDoublePoly

/-!
# The three-term relation for formal trilogarithms

The two transformed arguments both negate the dilogarithm. The three
logarithms then cancel in the full cut. A line from zero to the given
argument supplies the constant term at its initial endpoint.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3900

variable (F : Type) [Field F]

private theorem w_neg_right (L : Full.G F) (T : Space (W F)) :
    w F L (-T) = -w F L T := by
  have hT : ((-T,0) : Full.V (W F)) = -(T,0) := Prod.ext rfl neg_zero.symm
  simp only [w,hT,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  abel

private theorem path_reduction (x a : F) (h : res (finiteResidue a) (dilogPath 0 x) ≠ 1) :
    let z := dilogPath 0 x
    let r := res (finiteResidue a)
    r (1-z) = 1-r z ∧ r (-z/(1-z)) = -r z / (1-r z) := by
  let z := dilogPath 0 x
  let r := res (finiteResidue a)
  have hm : z ∈ finiteRing a := dilogPath_mem _ _ _
  have hn : -z ∈ finiteRing a := (finiteRing a).toSubring.neg_mem hm
  have hu : 1-z ∈ finiteRing a := (finiteRing a).toSubring.sub_mem (finiteRing a).one_mem hm
  have he : r (1-z) = 1-r z := by
    apply eq_sub_iff_add_eq.mpr
    unfold r
    rw [← res_add _ hu hm,sub_add_cancel,res_one]
  have hi : r (-z) = -r z := by
    apply eq_neg_of_add_eq_zero_left
    unfold r
    rw [← res_add _ hn hm,neg_add_cancel,res_zero]
  have hd : r (1-z) ≠ 0 := by rw [he]; exact sub_ne_zero.mpr h.symm
  refine ⟨he,?_⟩
  change r (-z/(1-z)) = -r z / (1-r z)
  rw [← hi,← he]
  exact finiteResidue_div a hn hu hd

variable [Infinite F]

theorem formal_three_term_cut (x : F) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Full.descend (W F) (fullCompatible F)
      ((formal F).poly 3 x + (formal F).poly 3 (1-x) +
        (formal F).poly 3 (-x/(1-x))) = 0 := by
  have hy := sub_ne_zero.mpr hx'.symm
  have hr := div_ne_zero (neg_ne_zero.mpr hx) hy
  have hl : Full.log (-x/(1-x)) = Full.log x - Full.log (1-x) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Full.log_mul hr hy,div_mul_cancel₀ _ hy,Full.log_neg]
  have ht : (formal F).poly 2 (-x/(1-x)) = -(formal F).poly 2 x := by
    have hv : 1 - -x/(1-x) = (1-x)⁻¹ := by field_simp; ring
    have he := formal_reflect F (-x/(1-x))
    rw [hv,formal_inv,formal_reflect,neg_neg] at he
    rw [he,neg_neg]
  rw [map_add,map_add,fullCut_poly_three F x hx,fullCut_poly_three F _ hy,
    fullCut_poly_three F _ hr,formal_reflect,ht,hl,w_neg_right,w_neg_right,w_sub]
  abel

local instance trilogRatFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem formal_three_term (x : F) :
    (formal F).poly 3 x + (formal F).poly 3 (1-x) + (formal F).poly 3 (-x/(1-x)) =
      (formal F).poly 3 1 := by
  by_cases hx : x = 0
  · simp [hx,formal_three_zero]
  by_cases hx' : x = 1
  · simp [hx',formal_three_zero]
  let z := dilogPath 0 x
  have h0 : res (finiteResidue (0:F)) z = 0 := dilogPath_zero 0 x
  have h1 : res (finiteResidue (1:F)) z = x := dilogPath_one 0 x
  have hn : z ≠ 0 := by
    intro he
    rw [he,res_zero] at h1
    exact hx h1.symm
  have hn' : z ≠ 1 := by
    intro he
    rw [he,res_one] at h0
    exact one_ne_zero h0
  let y := (affine (RatFunc F)).poly 3 z + (affine (RatFunc F)).poly 3 (1-z) +
    (affine (RatFunc F)).poly 3 (-z/(1-z))
  have hy : y ∈ (affine (RatFunc F)).weights 3 := by
    have hm (u : RatFunc F) := (affine (RatFunc F)).poly_mem_weights 3 u (by decide)
    exact Submodule.add_mem _ (Submodule.add_mem _ (hm _) (hm _)) (hm _)
  have hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
      (bar (RatFunc F) y) = 0 := by
    unfold y
    rw [map_add (bar (RatFunc F)),map_add (bar (RatFunc F)),bar_poly_three,bar_poly_three,bar_poly_three]
    exact formal_three_term_cut _ z hn hn'
  have he := quad_diff F y hy hd
  have ha := path_reduction F x 0 (by rw [dilogPath_zero]; exact zero_ne_one)
  have hb := path_reduction F x 1 (by rw [dilogPath_one]; exact hx')
  simp only [y,map_add,atPoint_poly_three,bar_poly_three] at he
  rw [ha.1,ha.2,hb.1,hb.2,h0,h1,sub_zero,neg_zero,zero_div,formal_three_zero,zero_add,
    add_zero] at he
  exact he.symm

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.formal_three_term_cut
#print axioms GoncharovCut.Presentation.Spec.formal_three_term
