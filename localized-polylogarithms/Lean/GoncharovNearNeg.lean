import GoncharovTrilogEquation

/-!
# Pure trilogarithms in the span of localized pairs

Adding the two local columns for x and 1-x cancels the dilogarithm.
The three-term identity identifies the sum with the difference of the
trilogarithms at 1 and at -x/(1-x). At the midpoint this difference
and the duplication identity isolate the value at 1. As x varies the
remaining pure symbols cover a neighborhood of -1 at every place.
-/
noncomputable section
open NumberField PeriodCriterion Goncharov
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 850
set_option maxRecDepth 3900

variable (F : Type) [Field F] [NumberField F] (η : ℝ)

def pairSpan : Submodule ℚ ((formal F).Letters 1) :=
  Submodule.span ℚ (Set.range ((formal F).symbols 1 (η:=η)))

private theorem in_three (x : F) : (formal F).poly 3 x ∈ (formal F).K 3 := by
  by_cases hx : x = 0
  · rw [hx,formal_three_zero]
    exact Submodule.zero_mem _
  exact (formal F).poly_mem 3 (by decide) (Units.mk0 x hx)

def pureThree (x : F) : (formal F).Letters 1 :=
  Pi.single (1 : Fin 2) (⟨(formal F).poly 3 x,in_three F x⟩ : (formal F).K (degree 1 1))

theorem pureThree_left (x : F) : (pureThree F x 0).val = 0 := by
  rw [pureThree,Pi.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)]
  rfl

theorem pureThree_right (x : F) : (pureThree F x 1).val = (formal F).poly 3 x := by
  rw [pureThree,Pi.single_eq_same]

private theorem pair_ext {u v : (formal F).Letters 1}
    (h₀ : (u 0).val = (v 0).val) (h₁ : (u 1).val = (v 1).val) : u = v := by
  funext i
  fin_cases i
  · exact Subtype.ext h₀
  · exact Subtype.ext h₁

theorem pureThree_double (x : F) :
    pureThree F (x^2) = (4:ℚ) • (pureThree F x + pureThree F (-x)) := by
  apply pair_ext
  · change _ = (4:ℚ) • ((pureThree F x 0).val + (pureThree F (-x) 0).val)
    rw [pureThree_left,pureThree_left,pureThree_left,zero_add,smul_zero]
  · change _ = (4:ℚ) • ((pureThree F x 1).val + (pureThree F (-x) 1).val)
    rw [pureThree_right,pureThree_right,pureThree_right]
    simpa using formal_poly_double F 1 x

theorem pureThree_term (x : F) :
    pureThree F x + pureThree F (1-x) + pureThree F (-x/(1-x)) = pureThree F 1 := by
  apply pair_ext
  · change (pureThree F x 0).val + (pureThree F (1-x) 0).val +
      (pureThree F (-x/(1-x)) 0).val = _
    simp only [pureThree_left,zero_add]
  · change (pureThree F x 1).val + (pureThree F (1-x) 1).val +
      (pureThree F (-x/(1-x)) 1).val = _
    simp only [pureThree_right,formal_three_term]

theorem pair_reflection (x : F) (hx : region F η x) (hx' : region F η (1-x)) :
    (formal F).symbols 1 (⟨x,hx⟩ : Points F η) +
      (formal F).symbols 1 (⟨1-x,hx'⟩ : Points F η) =
      pureThree F x + pureThree F (1-x) := by
  apply pair_ext
  · change (formal F).poly 2 x + (formal F).poly 2 (1-x) =
      (pureThree F x 0).val + (pureThree F (1-x) 0).val
    rw [formal_reflect,add_neg_cancel,pureThree_left,pureThree_left,zero_add]
  · change (formal F).poly 3 x + (formal F).poly 3 (1-x) =
      (pureThree F x 1).val + (pureThree F (1-x) 1).val
    rw [pureThree_right,pureThree_right]

theorem pair_column_mem (x : Points F η) : (formal F).symbols 1 x ∈ pairSpan F η :=
  Submodule.subset_span (Set.mem_range_self x)

theorem pureThree_diff_mem (x : F) (hx : region F η x) :
    pureThree F 1 - pureThree F (-x/(1-x)) ∈ pairSpan F η := by
  have hx' : region F η (1-x) := by
    intro σ
    rw [map_sub,map_one,show 1 - σ.embedding x - 1/2 = -(σ.embedding x-1/2) by ring,
      norm_neg]
    exact hx σ
  rw [← eq_sub_iff_add_eq.mpr (pureThree_term F x),← pair_reflection F η x hx hx']
  exact (pairSpan F η).add_mem (pair_column_mem F η _) (pair_column_mem F η _)

variable (hη : 0 < η)
include hη

theorem pureThree_one_mem : pureThree F 1 ∈ pairSpan F η := by
  have hmid : region F η (1/2) := by
    intro σ
    rw [map_div₀,map_one,map_ofNat,sub_self,norm_zero]
    exact lt_min hη (by norm_num)
  have hm := pureThree_diff_mem F η _ hmid
  rw [show (-(1/2 : F))/(1-1/2) = -1 by norm_num] at hm
  let q := (pairSpan F η).mkQ
  have he : q (pureThree F 1) = q (pureThree F (-1)) := by
    rw [← sub_eq_zero,← map_sub]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hm
  have hd := congrArg q (pureThree_double F 1)
  rw [one_pow,map_smul,map_add,← he,← two_smul ℚ (q (pureThree F 1)),smul_smul] at hd
  have hz : ((1:ℚ) - 4*2) • q (pureThree F 1) = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    exact hd
  have h0 : q (pureThree F 1) = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

theorem pureThree_ratio_mem (x : F) (hx : region F η x) :
    pureThree F (-x/(1-x)) ∈ pairSpan F η := by
  have h := (pairSpan F η).sub_mem (pureThree_one_mem F η hη) (pureThree_diff_mem F η x hx)
  rwa [sub_sub_cancel] at h

theorem pureThree_half_mem : pureThree F (1/2) ∈ pairSpan F η := by
  have hx : region F η (1/2) := by
    intro σ
    rw [map_div₀,map_one,map_ofNat,sub_self,norm_zero]
    exact lt_min hη (by norm_num)
  have he := eq_sub_iff_add_eq.mpr (pureThree_term F (1/2))
  rw [show (1:F)-1/2 = 1/2 by ring] at he
  have hm := pureThree_diff_mem F η _ hx
  rw [show (1:F)-1/2 = 1/2 by ring,← he,← two_smul ℚ (pureThree F (1/2))] at hm
  have hh := (pairSpan F η).smul_mem ((2:ℚ)⁻¹) hm
  rwa [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)] at hh

omit hη in
private theorem near_neg_transform (z : ℂ) (hz : ‖z+1‖ < min η (1/4)) :
    1 < ‖1-z‖ ∧ ‖-z/(1-z)-1/2‖ < min η (1/4) := by
  have ha := norm_sub_norm_le (2:ℂ) (z+1)
  rw [show 2-(z+1) = 1-z by ring,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at ha
  have hn : 1 < ‖1-z‖ := by linarith [(lt_min_iff.mp hz).2]
  have hd : 1-z ≠ 0 := norm_pos_iff.mp (one_pos.trans hn)
  refine ⟨hn,?_⟩
  rw [show -z/(1-z)-1/2 = -(z+1)/(2*(1-z)) by field_simp; ring,
    norm_div,norm_neg,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  exact lt_of_le_of_lt (div_le_self (norm_nonneg _) (by linarith)) hz

theorem pureThree_near_neg (y : F)
    (hy : ∀ σ : InfinitePlace F, ‖σ.embedding y + 1‖ < min η (1/4)) :
    pureThree F y ∈ pairSpan F η := by
  have hne : 1-y ≠ 0 := by
    obtain ⟨σ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hl := (near_neg_transform η _ (hy σ)).1
    intro he
    have hz := congrArg σ.embedding he
    rw [map_sub,map_one,map_zero] at hz
    rw [hz,norm_zero] at hl
    exact (not_lt_of_ge zero_le_one) hl
  have hx : region F η (-y/(1-y)) := by
    intro σ
    rw [map_div₀,map_neg,map_sub,map_one]
    exact (near_neg_transform η _ (hy σ)).2
  have hm := pureThree_ratio_mem F η hη _ hx
  have hn : 1 - -y/(1-y) = (1-y)⁻¹ := by field_simp; ring
  rwa [hn,div_inv_eq_mul,neg_div,neg_neg,div_mul_cancel₀ _ hne] at hm

theorem pureThree_near_one_double (z : F)
    (hz : ∀ σ : InfinitePlace F, ‖σ.embedding z - 1‖ < min η (1/4)) :
    pureThree F (z^2) - (4:ℚ) • pureThree F z ∈ pairSpan F η := by
  have hn : pureThree F (-z) ∈ pairSpan F η := by
    apply pureThree_near_neg F η hη
    intro σ
    rw [map_neg,show -σ.embedding z + 1 = -(σ.embedding z-1) by ring,norm_neg]
    exact hz σ
  rw [pureThree_double,smul_add,add_sub_cancel_left]
  exact (pairSpan F η).smul_mem _ hn

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms pureThree_double
#print axioms pureThree_term
#print axioms pureThree_diff_mem
#print axioms pureThree_one_mem
#print axioms pureThree_ratio_mem
#print axioms pureThree_half_mem
#print axioms pureThree_near_neg
#print axioms pureThree_near_one_double
